import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s40509 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1720444884563509310) (lf 7969732114849716273178) (lf 90117)) (node (lf 18143888236557) (lf 1080958477897957420) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341815) (lf 117659958689846) (lf 4228341815) (lf 4228341815)) (node (lf 136903762043093) (lf 9150621005030519259220) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 684626317392527492) (lf 3260715) (lf 7010555472807673069606) (lf 684626317392527492)) (node (lf 2886000675) (lf 1144034161180262490) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 139654083887216) (lf 125907840311429) (lf 125907840311429)) (node (lf 9371954918371161194702) (lf 7453151213295266594824) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 10805715081) (lf 3244383) (lf 8781560015069509140550) (lf 10805715081)) (node (lf 26941055082509) (lf 9150503878454858579992) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 9150422829054728552500) (lf 114912724033677) (lf 114912724033677)) (node (lf 15503777959) (lf 7231916387398939181068) (lf 15503777959) (lf 15503777959))) (node (node (lf 118209782161559) (lf 702645113813434392) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550824099) (lf 9371756723147742019612) (lf 12550824099) (lf 12550824099)) (node (lf 8043744303020015894674) (lf 8265105215404137693238) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372022478413690945710) (lf 8191291198819703324692) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 1204359) (lf 3318163) (lf 7674737332057157451802) (lf 1204359)) (node (lf 4228128799) (lf 1116991672695062580) (lf 4228128799) (lf 4228128799)) (node (lf 860289795624386718) (lf 139650460008506) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 136904298930329) (lf 9371981935014948159574) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 112711552835717) (lf 3440955) (lf 8781541985277836836906) (lf 112711552835717)) (node (lf 125905692565667) (lf 6862891440528599253016) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 8633995055385167888428) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123710025179297) (lf 7674566185375712411656) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 10403111059) (lf 3539301) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 9371909843336049639448) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 8265105214304626065460) (lf 7449862223) (lf 7449862223)) (node (lf 2040037) (lf 7231799298206673846292) (lf 2040037) (lf 2040037))) (node (node (lf 48929945346057) (lf 1116976278524854279) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638307680295) (lf 8634031075386093895708) (lf 34638307680295) (lf 34638307680295)) (node (lf 118761551593620) (lf 9150620988537844842550) (lf 118761551593620) (lf 118761551593620)) (node (lf 974931) (lf 7969714098252183502870) (lf 974931) (lf 974931)))) (node (node (node (lf 2483134469) (lf 3260687) (lf 7305703374689027883040) (lf 2483134469)) (node (lf 14966579351) (lf 1144016568994218042) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 139652204838996) (lf 13356277955) (lf 13356277955)) (node (lf 120410617757850) (lf 9371981940512506298464) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 647215) (lf 3227975) (lf 7969885249331675054128) (lf 647215)) (node (lf 10847144912193109417990) (lf 125354526933016) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1777873) (lf 9150548925446248644652) (lf 1777873) (lf 1777873)) (node (lf 15369789603) (lf 7305577262904345001996) (lf 15369789603) (lf 15369789603))) (node (node (lf 83418980732527781374738436) (lf 3457393) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226795) (lf 9372062965723380514840) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502292496) (lf 8486529193584326639668) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 129207784521898) (lf 6125039689778361270292) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 119307280507017) (lf 12080701492) (lf 119307280507017) (lf 119307280507017)) (node (lf 450613) (lf 9371999917527620468764) (lf 450613) (lf 450613)) (node (lf 122610110881943) (lf 9150620990736868098106) (lf 122610110881943) (lf 122610110881943)) (node (lf 958517) (lf 7969786155846221561878) (lf 958517) (lf 958517)))) (node (node (node (lf 73735) (lf 3391773) (lf 7969885240535582031904) (lf 73735)) (node (lf 88521357631641) (lf 1144030862645379156) (lf 88521357631641) (lf 88521357631641)) (node (lf 11953940565910645915652) (lf 128657893703776) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 123710025195735) (lf 720652914045222924) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 7600842271574581133446) (lf 3391829) (lf 8781541996272953114686) (lf 7600842271574581133446)) (node (lf 96218878664867) (lf 8264952076524132401176) (lf 96218878664867) (lf 96218878664867)) (node (lf 129207314800843) (lf 9150638997438796218412) (lf 129207314800843) (lf 129207314800843)) (node (lf 125909249589412) (lf 6051252709085342334988) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 7822230218758660702340) (lf 3375485) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1080961229026328720) (lf 7527046286976412385308) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16174948497) (lf 7822338321638029361206) (lf 16174948497) (lf 16174948497)) (node (lf 132507192090799) (lf 7010555462912068419604) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 85231410240267290920763402) (lf 15435874315) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414162721943142426) (lf 100067638165556) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9076798001593970114710) (lf 8265105231896812109908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 8781587010278994346006) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 155659) (lf 140203773386943) (lf 7453250302382673575962) (lf 155659)) (node (lf 1279039888305635340) (lf 837768495797583924) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8523341879) (lf 126456051843126) (lf 8523341879) (lf 8523341879)) (node (lf 123709622509721) (lf 9372062998708729348180) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 614411) (lf 3457325) (lf 8191327237512327004198) (lf 614411)) (node (lf 15235063971) (lf 1117015862219309152) (lf 15235063971) (lf 15235063971)) (node (lf 56630687883331) (lf 8412526040109193527340) (lf 56630687883331) (lf 56630687883331)) (node (lf 9371954918370892693662) (lf 6124994647185017716744) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 14027071633) (lf 3375457) (lf 8191327255104513048646) (lf 14027071633)) (node (lf 1351106279510409228) (lf 8412670144302153367576) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 112713499443340) (lf 8486421107193269551156) (lf 112713499443340) (lf 112713499443340)) (node (lf 135805726941383) (lf 7305766414088694906892) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7895918115861830975622) (lf 10201686040) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3557072917) (lf 8486322014807327686684) (lf 3557072917) (lf 3557072917)) (node (lf 12544308436063486623812) (lf 8265123229802647207990) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 202317723713584) (lf 5903651740395191353366) (lf 202317723713584) (lf 202317723713584)))) (node (node (node (lf 1335435) (lf 3178761) (lf 7969903251635556663322) (lf 1335435)) (node (lf 6375596059) (lf 1144013270727770164) (lf 6375596059) (lf 6375596059)) (node (lf 1144019320927797406) (lf 126457528238156) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 52232909840411) (lf 9372062999808240975958) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 7527046280383705464964) (lf 3277119) (lf 8781623050071129653290) (lf 7527046280383705464964)) (node (lf 125906229436549) (lf 8633778871607937433624) (lf 125906229436549) (lf 125906229436549)) (node (lf 13356277897) (lf 7896161321232462676012) (lf 13356277897) (lf 13356277897)) (node (lf 1013431976446263456) (lf 7969849198544423469064) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 14161240211) (lf 3359083) (lf 14161240211) (lf 14161240211)) (node (lf 7449485359) (lf 9371927857734559154200) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 9150548929844295155764) (lf 16040730831) (lf 16040730831)) (node (lf 61030076604459) (lf 7969669061156398088212) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 48929945329673) (lf 10470121500) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642841239) (lf 9150548916650155622428) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106488855) (lf 9150503897146556252218) (lf 48934106488855) (lf 48934106488855)) (node (lf 679987) (lf 7231871356900223533078) (lf 679987) (lf 679987)))) (node (node (node (lf 4630814725) (lf 3162391) (lf 8191147090228696973344) (lf 4630814725)) (node (lf 18144022470681) (lf 963886877550231636) (lf 18144022470681) (lf 18144022470681)) (node (lf 13624729795) (lf 128657222615126) (lf 13624729795) (lf 13624729795)) (node (lf 69825498701915) (lf 9372063005305799114848) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1302673) (lf 3162443) (lf 8191264192615101841456) (lf 1302673)) (node (lf 127005875364007) (lf 136349643374616) (lf 127005875364007) (lf 127005875364007)) (node (lf 972891882010476680) (lf 9150566939844758159404) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15772442819) (lf 8191020978444014092300) (lf 15772442819) (lf 15772442819))) (node (node (lf 99516339626131) (lf 3391859) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 102265050841116) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573325) (lf 8634112153373526245428) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826572574827) (lf 7305631310497920057364) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 720660063086346376) (lf 12483387450) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 434201) (lf 100067101294636) (lf 434201) (lf 434201)) (node (lf 122609976631495) (lf 9150539935839179931724) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147479) (lf 7305766419586253045782) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1122439) (lf 3244321) (lf 8781587015776552484896) (lf 1122439)) (node (lf 123705863938201) (lf 1008923973604081750) (lf 123705863938201) (lf 123705863938201)) (node (lf 15369543875) (lf 126459138850916) (lf 15369543875) (lf 15369543875)) (node (lf 123710025162959) (lf 855780694075883568) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 3288473613) (lf 3359063) (lf 8191291221909447508030) (lf 3288473613)) (node (lf 102816082649251) (lf 9371756720948718764056) (lf 102816082649251) (lf 102816082649251)) (node (lf 8634058124478226456714) (lf 7527091336166825705524) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 61029808136231) (lf 7010483400919983849484) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 30238650343447) (lf 3473789) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691421747) (lf 8855211860285916020764) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 9150503894947532996662) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485287) (lf 7674701299961603538964) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 102814874558611) (lf 16107233392) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550824091) (lf 117659824472116) (lf 12550824091) (lf 12550824091)) (node (lf 48934106603545) (lf 9150548947436481200212) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577781943) (lf 6125039693076896153626) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 548883) (lf 140203706269886) (lf 7305703371390492999706) (lf 548883)) (node (lf 10805813403) (lf 963869285364187188) (lf 10805813403) (lf 10805813403)) (node (lf 96114251522628260181950494) (lf 139650191573046) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101272277) (lf 8855446079352376918102) (lf 15101272277) (lf 15101272277))) (node (node (lf 1663115) (lf 3244337) (lf 8191147095726255112234) (lf 1663115)) (node (lf 12013887651) (lf 1117021359509012586) (lf 12013887651) (lf 12013887651)) (node (lf 12027736550504854511622) (lf 7822239236948668891180) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 53332690018337) (lf 7305586267904576503816) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1543675923) (lf 3490145) (lf 8781587038866296668234) (lf 1543675923)) (node (lf 11611234469) (lf 9150539907251877609496) (lf 11611234469) (lf 11611234469)) (node (lf 5436465223) (lf 7896161325630509187124) (lf 5436465223) (lf 5436465223)) (node (lf 9076870067985174806694) (lf 7969903243938975268876) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1253401) (lf 819738704125280280) (lf 1253401) (lf 1253401)) (node (lf 99517816152213) (lf 9150422815860589019164) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530437) (lf 8634085132875273601078) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507191877809) (lf 7674539171474529533974) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1597603) (lf 3293449) (lf 7969732118148251156512) (lf 1597603)) (node (lf 10805829787) (lf 1035927976698888199) (lf 10805829787) (lf 10805829787)) (node (lf 4228259873) (lf 117661971955796) (lf 4228259873) (lf 4228259873)) (node (lf 1558297154224209946) (lf 9150621008329054142554) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 253969) (lf 3473729) (lf 7969849220534656024624) (lf 253969)) (node (lf 1026919682161262724) (lf 98966247473176) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1777863) (lf 8634031084182186917932) (lf 1777863) (lf 1777863)) (node (lf 123709555343520) (lf 5682263784414951669772) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 29139004465171) (lf 3162479) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228243495) (lf 8855446045267516456984) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 8634058110177997701172) (lf 14966972615) (lf 14966972615)) (node (lf 1630361895557480490) (lf 6272586620770541846548) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5972959257) (lf 954848892238331932) (lf 5972959257) (lf 5972959257)) (node (lf 135802505322647) (lf 8634085118581622439964) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232641372183) (lf 9371900854828492554298) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 8191102048734865047574) (lf 2023603) (lf 2023603)))) (node (node (node (lf 10000375941) (lf 3293463) (lf 7969849211738563002400) (lf 10000375941)) (node (lf 53328528777241) (lf 1008922874092453972) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235375299) (lf 123159932829786) (lf 15235375299) (lf 15235375299)) (node (lf 69825498701855) (lf 9372063007504822370404) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1433739) (lf 3342667) (lf 8781650074967428808752) (lf 1433739)) (node (lf 1035927981531652230) (lf 8264916047727113371672) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291179273090748661770) (lf 8486529189186280128556) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1603345245797105732) (lf 7969669056758351577100) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 117108525703317) (lf 3375481) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288702993) (lf 123155772080156) (lf 3288702993) (lf 3288702993)) (node (lf 15101206733) (lf 9371999930721760002100) (lf 15101206733) (lf 15101206733)) (node (lf 61030076833839) (lf 8781370836397368541204) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 972865490711134344) (lf 14228217940) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1531963) (lf 117659287601196) (lf 1531963) (lf 1531963)) (node (lf 122609976533143) (lf 9150593979034708475980) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800631) (lf 8781505945485701529622) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1122313) (lf 3211559) (lf 7010528450110397169700) (lf 1122313)) (node (lf 8264866511433774596240) (lf 1117010364661170262) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14295867589) (lf 139653278580836) (lf 14295867589) (lf 14295867589)) (node (lf 140202833862815) (lf 5682227753418909384712) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 5435957257) (lf 3277145) (lf 8781650082664010203198) (lf 5435957257)) (node (lf 8633859947400709554314) (lf 8633895965198249279512) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921925) (lf 8412535051706494795828) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911075) (lf 7010501415318493364236) (lf 16040911075) (lf 16040911075))) (node (node (lf 84023517438318590189256710) (lf 3383707) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959873587) (lf 7527082315773431414812) (lf 3959873587) (lf 3959873587)) (node (lf 14698586323) (lf 8265096208204882935862) (lf 14698586323) (lf 14698586323)) (node (lf 140203773485231) (lf 7969876226739257507860) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 120409073868947) (lf 16644104312) (lf 120409073868947) (lf 120409073868947)) (node (lf 1532085) (lf 126455917625396) (lf 1532085) (lf 1532085)) (node (lf 66526963769429) (lf 8412724220483030745172) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147481) (lf 7231844337501482516506) (lf 8121147481) (lf 8121147481))))) (node (node (node (node (lf 1138821) (lf 3227907) (lf 7305766421785276301338) (lf 1138821)) (node (lf 720662262378037388) (lf 1026919680147488820) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140200551866543) (lf 125356808634426) (lf 140200551866543) (lf 140200551866543)) (node (lf 14564368537) (lf 9150611998930776129622) (lf 14564368537) (lf 14564368537))) (node (node (lf 81000834017446539126980612) (lf 3178809) (lf 8781505956480817807402) (lf 81000834017446539126980612)) (node (lf 55528357404707) (lf 1144050654123114616) (lf 55528357404707) (lf 55528357404707)) (node (lf 14430101703) (lf 9150404810258172526636) (lf 14430101703) (lf 14430101703)) (node (lf 1585320401457315872) (lf 8781325793804024987656) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 10134659219) (lf 3391845) (lf 8781623070961850581072) (lf 10134659219)) (node (lf 97318390243469) (lf 8486466127796380549144) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 8486457135990288580660) (lf 6375989323) (lf 6375989323)) (node (lf 1974503) (lf 5682272796012252938260) (lf 1974503) (lf 1974503))) (node (node (lf 18143619768329) (lf 954846693215076376) (lf 18143619768329) (lf 18143619768329)) (node (lf 3691405351) (lf 9371864809538799108124) (lf 3691405351) (lf 3691405351)) (node (lf 118761551708356) (lf 9150611981338590085174) (lf 118761551708356) (lf 118761551708356)) (node (lf 958563) (lf 7010483406417541988374) (lf 958563) (lf 958563)))) (node (node (node (lf 1409359877) (lf 3244301) (lf 6494019613846566944800) (lf 1409359877)) (node (lf 10671579287) (lf 1053944576715079738) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 126458065109076) (lf 4765294659) (lf 4765294659)) (node (lf 122610245001371) (lf 9150612004428334268512) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 385035) (lf 3195205) (lf 7674728336952530599984) (lf 385035)) (node (lf 56628540203047) (lf 116558433779736) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712325) (lf 8265105209906579554348) (lf 1712325) (lf 1712325)) (node (lf 7181492323) (lf 6272559594774731063308) (lf 7181492323) (lf 7181492323))) (node (node (lf 46732801155093) (lf 3309935) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 9150620972045170425880) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192783) (lf 8486511179185817124916) (lf 62128917192783) (lf 62128917192783)) (node (lf 129207851638955) (lf 7305604288900155785236) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 84122774184073) (lf 1116978477548142599) (lf 84122774184073) (lf 84122774184073)) (node (lf 1107989974220161174) (lf 9150611967044938924060) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122610110882003) (lf 9150593969139103825978) (lf 122610110882003) (lf 122610110882003)) (node (lf 135255098540210) (lf 7010555464011580047382) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 13221666949) (lf 3244315) (lf 7969876233336327274528) (lf 13221666949)) (node (lf 2214797329) (lf 1080980468130512980) (lf 2214797329) (lf 2214797329)) (node (lf 55531042086981) (lf 136354072559706) (lf 55531042086981) (lf 55531042086981)) (node (lf 105785658228184424664186910) (lf 9150666053121420951658) (lf 105785658228184424664186910) (lf 105785658228184424664186910))) (node (node (lf 1695879) (lf 3211601) (lf 7453376422963449479230) (lf 1695879)) (node (lf 58827831877675) (lf 6715425574329711493144) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410282221763) (lf 8634112148975479734316) (lf 120410282221763) (lf 120410282221763)) (node (lf 15369789637) (lf 6493947545257412608012) (lf 15369789637) (lf 15369789637))) (node (node (lf 117110136283269) (lf 3473785) (lf 117110136283269) (lf 117110136283269)) (node (lf 132503030849709) (lf 136349911810076) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085556881) (lf 8264979114614571089974) (lf 123709085556881) (lf 123709085556881)) (node (lf 110621361574202983892762670) (lf 7969732111551181389844) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 32437539397651) (lf 15033491552) (lf 32437539397651) (lf 32437539397651)) (node (lf 32439015923739) (lf 126455380754476) (lf 32439015923739) (lf 32439015923739)) (node (lf 8191327264458147414166) (lf 9371972922318135263308) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114800375) (lf 7969885235038023893014) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1188963496369373188) (lf 3326247) (lf 8781442902787499622436) (lf 1188963496369373188)) (node (lf 1008894837687255184) (lf 1053962166686400523) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14295801989) (lf 131957099724906) (lf 14295801989) (lf 14295801989)) (node (lf 140202699612367) (lf 5682263782215928414216) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 9731940489) (lf 3473755) (lf 8781587035567761784900) (lf 9731940489)) (node (lf 1417261) (lf 7896044216647034552344) (lf 1417261) (lf 1417261)) (node (lf 1495239061920104460) (lf 9371765743541136310324) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16040911047) (lf 7453250294686092181516) (lf 16040911047) (lf 16040911047))) (node (node (lf 100615582834835) (lf 3506559) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170899) (lf 8412526031313100505116) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 8855392018564662329398) (lf 14430134467) (lf 14430134467)) (node (lf 9372026984762366017710) (lf 8781541973183208931348) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8043618171440365453450) (lf 954857684640038923) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1482909) (lf 139650057355316) (lf 1482909) (lf 1482909)) (node (lf 12691792317210438565912) (lf 9371954912317672259668) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2089087) (lf 8191075029336124031002) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 155653) (lf 1720444884026638398) (lf 7969741122048971030554) (lf 155653)) (node (lf 15944730714125) (lf 1116987274916986924) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341807) (lf 119858981978166) (lf 4228341807) (lf 4228341807)) (node (lf 119311441764505) (lf 9371981933915436531796) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 106507) (lf 3309867) (lf 7969849215037097885734) (lf 106507)) (node (lf 11208532131) (lf 1026943869671735392) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 139654620758136) (lf 125908377182341) (lf 125908377182341)) (node (lf 8265145767599913156766) (lf 7674512142180183867400) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 11879456905) (lf 3277151) (lf 7969930297422576746566) (lf 11879456905)) (node (lf 1351106279510458404) (lf 7896161310237346398232) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114362968260804) (lf 9371783757939645825076) (lf 114362968260804) (lf 114362968260804)) (node (lf 131407143526599) (lf 7305703363693911605260) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 118209782145171) (lf 702645114081869848) (lf 118209782145171) (lf 118209782145171)) (node (lf 1482805) (lf 7527091322972686172188) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 8486466144289054965814) (lf 48933972369477) (lf 48933972369477)) (node (lf 1974385) (lf 8781587009179482718228) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1335431) (lf 3350935) (lf 7969885237237047148570) (lf 1335431)) (node (lf 6375612447) (lf 1116991672963498036) (lf 6375612447) (lf 6375612447)) (node (lf 1144019321196298414) (lf 116561923440716) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 16711884953) (lf 9150639020528540401750) (lf 16711884953) (lf 16711884953))) (node (node (lf 112711552966797) (lf 3506491) (lf 7969903260431649685546) (lf 112711552966797)) (node (lf 125906229436579) (lf 8264843990133075312664) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027382981) (lf 8855355984270085161004) (lf 14027382981) (lf 14027382981)) (node (lf 123710025113761) (lf 7969714090555602108424) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 12013723795) (lf 3359079) (lf 12013723795) (lf 12013723795)) (node (lf 3288719403) (lf 8265123213309972791320) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 8412679166894570913844) (lf 14027448523) (lf 14027448523)) (node (lf 2040049) (lf 7305586274501646270484) (lf 2040049) (lf 2040049))) (node (node (lf 5972893719) (lf 1116976279532273688) (lf 5972893719) (lf 5972893719)) (node (lf 34638307581975) (lf 9150539909450900865052) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 9150639002936354357302) (lf 1761367) (lf 1761367)) (node (lf 974899) (lf 8191075027137100775446) (lf 974899) (lf 974899)))) (node (node (node (lf 4630618117) (lf 3293455) (lf 7453277327278972731424) (lf 4630618117)) (node (lf 14966841503) (lf 954875280517398604) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 123159664394326) (lf 13624713411) (lf 13624713411)) (node (lf 999919527894007962) (lf 9150639026026098540640) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 81605370723245044590002182) (lf 3260743) (lf 8191246178216592326704) (lf 81605370723245044590002182)) (node (lf 88859811120685952352403462) (lf 126454038577176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564335753) (lf 9371909854331165917228) (lf 14564335753) (lf 14564335753)) (node (lf 15772475619) (lf 7453151215494289850380) (lf 15772475619) (lf 15772475619))) (node (node (lf 86321931657363) (lf 3482023) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452267) (lf 94568469331996) (lf 16040452267) (lf 16040452267)) (node (lf 12396716465226540220432) (lf 8634103146174271488052) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1071985919098699946) (lf 6272613642368306118676) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 88520954912905) (lf 12080734260) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691421721) (lf 9150666010240467468316) (lf 3691421721) (lf 3691421721)) (node (lf 135804250415303) (lf 9150639005135377612858) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 8191147084731138834454) (lf 2023543) (lf 2023543)))) (node (node (node (lf 188423) (lf 3440925) (lf 8781541979780278698016) (lf 188423)) (node (lf 123705863954589) (lf 981902375571374166) (lf 123705863954589) (lf 123705863954589)) (node (lf 11953940565911115702276) (lf 131956428636256) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 123710025195727) (lf 792710508083281932) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1187857) (lf 3424597) (lf 7674755366246876266558) (lf 1187857)) (node (lf 129204361732267) (lf 8412526029114077249560) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314768067) (lf 9150666019036560490540) (lf 129207314768067) (lf 129207314768067)) (node (lf 1892455) (lf 6125039685380314759180) (lf 1892455) (lf 1892455))) (node (node (lf 7822230220957683957892) (lf 3391869) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 131953275027600) (lf 7822194192156302082076) (lf 131953275027600) (lf 131953275027600)) (node (lf 132506252353681) (lf 8043699250522946633782) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203907735783) (lf 7305703368091958116372) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 85232590831888008332066826) (lf 15436177510) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325107) (lf 102266661453876) (lf 12819325107) (lf 12819325107)) (node (lf 1777753) (lf 8412679184486756958292) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 8191327228716233981974) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 286731) (lf 140204243271902) (lf 7969759136447480545306) (lf 286731)) (node (lf 1279038238836817932) (lf 837768496066019380) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8523341871) (lf 128655075131446) (lf 8523341871) (lf 8523341871)) (node (lf 16711885015) (lf 8486484176279750525014) (lf 16711885015) (lf 16711885015))) (node (node (lf 1155211) (lf 3522861) (lf 7010555475006696325162) (lf 1155211)) (node (lf 11476983971) (lf 1144037459715145824) (lf 11476983971) (lf 11476983971)) (node (lf 12027664488512300269574) (lf 8633886968994110799916) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9371950412022486253726) (lf 6493929528659879837704) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 14027202705) (lf 3408225) (lf 8781623065464292442182) (lf 14027202705)) (node (lf 97318390292645) (lf 8486457120597125791768) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362968211596) (lf 8633995059783214399540) (lf 114362968211596) (lf 114362968211596)) (node (lf 135805726941351) (lf 7969849200743446724620) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7896026202252887867526) (lf 774702708119928856) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11363716796102272647188) (lf 8633895967397272535068) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12544308436063486623764) (lf 8486484158687564480566) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 202317723467824) (lf 7010456384819777716246) (lf 202317723467824) (lf 202317723467824)))) (node (node (node (lf 1597579) (lf 3211529) (lf 7969930273233320935450) (lf 1597579)) (node (lf 4228112407) (lf 837769595577647158) (lf 4228112407) (lf 4228112407)) (node (lf 9371806279240076607646) (lf 131955086458956) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 50033349713947) (lf 9150593986731289870426) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 7527046286980976582794) (lf 3350935) (lf 7231979457584931782704) (lf 7527046286980976582794)) (node (lf 810742502000967812) (lf 9150287705672744402968) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14564335815) (lf 8265096202707324796972) (lf 14564335815) (lf 14564335815)) (node (lf 123709958062240) (lf 8191246156226359771144) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 7748434236364146507923) (lf 3391851) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3154468903) (lf 8412724187497681911832) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 9371909858729212428340) (lf 13893198023) (lf 13893198023)) (node (lf 58830516477995) (lf 8191029990041315360788) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 5972893717) (lf 810733703893778460) (lf 5972893717) (lf 5972893717)) (node (lf 100617327796375) (lf 8634058096983858167836) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641470535) (lf 7896161328929044070458) (lf 52232641470535) (lf 52232641470535)) (node (lf 13651122103079349665842) (lf 7305658333195195957270) (lf 13651122103079349665842) (lf 13651122103079349665842)))) (node (node (node (lf 9463472261) (lf 3211543) (lf 8781442900588476366880) (lf 9463472261)) (node (lf 2214846493) (lf 963886877818667092) (lf 2214846493) (lf 2214846493)) (node (lf 14161600707) (lf 131955757547606) (lf 14161600707) (lf 14161600707)) (node (lf 53332690034719) (lf 9150621013826612281444) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 1433745) (lf 3195211) (lf 7969930285327948841008) (lf 1433745)) (node (lf 819750800901554310) (lf 139648178307096) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 8634085127377715462188) (lf 1663051) (lf 1663051)) (node (lf 15772442787) (lf 8781316788803793485836) (lf 15772442787) (lf 15772442787))) (node (node (lf 117110136283283) (lf 3473779) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959783715651750) (lf 112160655638556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178595533) (lf 9150620987438333214772) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826572574823) (lf 7674566191972782178324) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7969714099905612644488) (lf 13691314252) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 991285) (lf 102266124582956) (lf 991285) (lf 991285)) (node (lf 122609976631447) (lf 9150548943038434689100) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147447) (lf 7674701301061115166742) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1237127) (lf 3195173) (lf 8191327234213792120864) (lf 1237127)) (node (lf 123705863938193) (lf 1080981565829988363) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289283) (lf 128658162139236) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202833862871) (lf 999895882152001584) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 5435957261) (lf 3408215) (lf 8781587032269226901566) (lf 5435957261)) (node (lf 129204361715875) (lf 6863008534118911098904) (lf 129204361715875) (lf 129204361715875)) (node (lf 8634058123378647646346) (lf 7822239241346715402292) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 65427854647335) (lf 7305631306099873546252) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 47832447000599) (lf 3506557) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959857203) (lf 9150359765465805717532) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 9371864823832450269238) (lf 6107603027) (lf 6107603027)) (node (lf 131407411994831) (lf 7969849205141493235732) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 120407060603027) (lf 16107044875) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276699) (lf 119858847760436) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769431) (lf 9371909876321398472788) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 6272613645666841002010) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 548899) (lf 1148553160883421374) (lf 7969786158045244817434) (lf 548899)) (node (lf 10537361557) (lf 981883683873701940) (lf 10537361557) (lf 10537361557)) (node (lf 105015911309487) (lf 116560715481146) (lf 105015911309487) (lf 105015911309487)) (node (lf 136904298930389) (lf 9150593984532266614870) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 1155085) (lf 3309873) (lf 8781442906086034505770) (lf 1155085)) (node (lf 15235113123) (lf 1117021359777448042) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 8264961094718503436332) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332689952801) (lf 7674521149379438624776) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1812111379) (lf 3514795) (lf 8191327257303536304202) (lf 1812111379)) (node (lf 95119232770189) (lf 9371900836136794882072) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 8043735278220454035508) (lf 6376005711) (lf 6376005711)) (node (lf 16175128805) (lf 8781587004781436207116) (lf 16175128805) (lf 16175128805))) (node (node (lf 18143619768341) (lf 837753102903230488) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148056213) (lf 8486421093999130017820) (lf 12148056213) (lf 12148056213)) (node (lf 119311307530389) (lf 9150593966940080570422) (lf 119311307530389) (lf 119311307530389)) (node (lf 16174948529) (lf 7969687076654419230742) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 7010510433512864399392) (lf 7158066364012550996100)) (node (lf 10805829783) (lf 1116992772206690358) (lf 10805829783) (lf 10805829783)) (node (lf 401441) (lf 119860995244116) (lf 401441) (lf 401441)) (node (lf 1558295504352788506) (lf 9150639022727563657306) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 385041) (lf 3522881) (lf 8191210149419573297200) (lf 385041)) (node (lf 8412526040113556504708) (lf 100065759117336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564253833) (lf 8855392013067104190508) (lf 14564253833) (lf 14564253833)) (node (lf 1859683) (lf 5903624713299868942348) (lf 1859683) (lf 1859683))) (node (node (lf 46731190509587) (lf 3244399) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449468967) (lf 9150593950447406153752) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 9150566944242804670516) (lf 16040714439) (lf 16040714439)) (node (lf 131407411962059) (lf 6493947549655459119124) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5972893705) (lf 963856091224653852) (lf 5972893705) (lf 5972893705)) (node (lf 135801968320663) (lf 9150593952646429409308) (lf 135801968320663) (lf 135801968320663)) (node (lf 65427317907479) (lf 8855401027962940342330) (lf 65427317907479) (lf 65427317907479)) (node (lf 1859795) (lf 7674611229068567592982) (lf 1859795) (lf 1859795)))) (node (node (node (lf 11074117765) (lf 3326231) (lf 8191210140623480274976) (lf 11074117765)) (node (lf 2214830097) (lf 1026937269984591883) (lf 2214830097) (lf 2214830097)) (node (lf 8338874188302428700867) (lf 125358956118106) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825364451415) (lf 9150639029324633423974) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1695883) (lf 3440973) (lf 7305793463174249873470) (lf 1695883)) (node (lf 8486322024707295297670) (lf 8855211858086892765208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 8634103141776224976940) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1603345245797105700) (lf 6051225687487578062860) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 99516071190661) (lf 3408249) (lf 99516071190661) (lf 99516071190661)) (node (lf 7583703085) (lf 125354795368476) (lf 7583703085) (lf 7583703085)) (node (lf 16174948557) (lf 9372062981116543303732) (lf 16174948557) (lf 16174948557)) (node (lf 69826438324303) (lf 7231862348601457147924) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 972865490711117960) (lf 14362402902) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638576115755) (lf 119858310889516) (lf 34638576115755) (lf 34638576115755)) (node (lf 135804653068439) (lf 8486529206778466173004) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798679) (lf 7305793441184017317910) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 9739988966106397196292) (lf 3227943) (lf 7969759141945038684196) (lf 9739988966106397196292)) (node (lf 1008894837821505688) (lf 1144031962157006934) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 15369609413) (lf 128658296356966) (lf 15369609413) (lf 15369609413)) (node (lf 122610245099727) (lf 5903588682303826657288) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 3288604689) (lf 3342681) (lf 7674737355146901635140) (lf 3288604689)) (node (lf 8633913991695816810634) (lf 9150404799263056248856) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388921869) (lf 8486322028001467220020) (lf 44535388921869) (lf 44535388921869)) (node (lf 15504007367) (lf 7969732107153134878732) (lf 15504007367) (lf 15504007367))) (node (node (lf 84023517546404981246148614) (lf 3408255) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12282405043) (lf 7822230220953321111580) (lf 12282405043) (lf 12282405043)) (node (lf 14295916739) (lf 8412670160794827784246) (lf 14295916739) (lf 14295916739)) (node (lf 140203773452495) (lf 7674737328758622568468) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6862900449933387776138) (lf 16643981323) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1532077) (lf 128654940913716) (lf 1532077) (lf 1532077)) (node (lf 53332287332377) (lf 8486511196778003169364) (lf 53332287332377) (lf 53332287332377)) (node (lf 1693419988264583256) (lf 7305631313796454940698) (lf 1693419988264583256) (lf 1693419988264583256))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 7969849208440028119066) (lf 1204357)) (node (lf 1302559) (lf 1035926879402246196) (lf 1302559) (lf 1302559)) (node (lf 140200551866527) (lf 126456320278586) (lf 140200551866527) (lf 140200551866527)) (node (lf 136903762026649) (lf 9371972927815693402198) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 112709673787525) (lf 3277113) (lf 7305793452179133595690) (lf 112709673787525)) (node (lf 55528894341157) (lf 85772107743256) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503843527) (lf 8855274919476792344620) (lf 15503843527) (lf 15503843527)) (node (lf 1585320401457250336) (lf 5903651732698609958920) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 10403094675) (lf 3424613) (lf 8781650092559614853200) (lf 10403094675)) (node (lf 11879686285) (lf 8634040080386325397528) (lf 11879686285) (lf 11879686285)) (node (lf 7449731147) (lf 8634031088580233429044) (lf 7449731147) (lf 7449731147)) (node (lf 2040039) (lf 5903633724897170210836) (lf 2040039) (lf 2040039))) (node (node (lf 2214797335) (lf 963853892201398296) (lf 2214797335) (lf 2214797335)) (node (lf 4228309031) (lf 8043735265026314502172) (lf 4228309031) (lf 4228309031)) (node (lf 118761551708308) (lf 9371972910223507357750) (lf 118761551708308) (lf 118761551708308)) (node (lf 958547) (lf 7231844335302459260950) (lf 958547) (lf 958547)))) (node (node (node (lf 2483101701) (lf 3162383) (lf 7969759139746015428640) (lf 2483101701)) (node (lf 12819095707) (lf 1080966174479351866) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 128657088397396) (lf 5033730115) (lf 5033730115)) (node (lf 122060489244874) (lf 9371972933313251541088) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 385031) (lf 3227973) (lf 7969876242132420296752) (lf 385031)) (node (lf 10846928735012479320070) (lf 117657945423896) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027366537) (lf 8412679162496524402732) (lf 14027366537) (lf 14027366537)) (node (lf 15504023779) (lf 6493920523659648335884) (lf 15504023779) (lf 15504023779))) (node (node (lf 46731190509573) (lf 3342703) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819243183) (lf 9150638986443679940632) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192781) (lf 8634085131775761973300) (lf 62128917192781) (lf 62128917192781)) (node (lf 130857656139978) (lf 7674539170375017906196) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 119307280507029) (lf 1116978478555529244) (lf 119307280507029) (lf 119307280507029)) (node (lf 1107986125593821334) (lf 9371972895929856196636) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 119311441748167) (lf 9150611983537613340730) (lf 119311441748167) (lf 119311441748167)) (node (lf 991349) (lf 7231916392896497319958) (lf 991349) (lf 991349)))) (node (node (node (lf 13221798021) (lf 3277083) (lf 8191237162221244547104) (lf 13221798021)) (node (lf 6509830169) (lf 1117009263874179079) (lf 6509830169) (lf 6509830169)) (node (lf 55531042021381) (lf 139652607492186) (lf 55531042021381) (lf 55531042021381)) (node (lf 105785658228184424664121374) (lf 9372063010803357253738) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 1433759) (lf 3244369) (lf 7674737351848366751806) (lf 1433759)) (node (lf 90067113590792198824411146) (lf 6862999526919656341528) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206375243971) (lf 8855473077860397006892) (lf 129206375243971) (lf 129206375243971)) (node (lf 15369789605) (lf 7010456379322219577356) (lf 15369789605) (lf 15369789605))) (node (node (lf 6641530511650192507012) (lf 3506553) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030833297) (lf 139648446742556) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579089) (lf 8412553067204515938358) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192090855) (lf 8191093040436098662420) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 50031738724379) (lf 15301927012) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629418) (lf 131952938975276) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9076798002144061571222) (lf 9371981929517390020684) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130791) (lf 7969903249436533407766) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1188963496839159814) (lf 3162411) (lf 7969849213937586257956) (lf 1188963496839159814)) (node (lf 1335331) (lf 1053962168901124186) (lf 1335331) (lf 1335331)) (node (lf 15369543813) (lf 136355146301546) (lf 15369543813) (lf 15369543813)) (node (lf 140202699612319) (lf 5903624711100845686792) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 10805715085) (lf 3490139) (lf 8191327254005001420868) (lf 10805715085)) (node (lf 26941055131685) (lf 8633913979596758794264) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495237412451287052) (lf 7822257255745224917044) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040911015) (lf 7969759128750899150860) (lf 16040911015) (lf 16040911015))) (node (node (lf 118207768879251) (lf 3539327) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550856883) (lf 8486313007608072929308) (lf 12550856883) (lf 12550856883)) (node (lf 14430134419) (lf 9150539923744552026166) (lf 14430134419) (lf 14430134419)) (node (lf 8855513644349823500462) (lf 7674755343157132083220) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 8043618172539877081226) (lf 954857688331354156) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1417373) (lf 102266795671606) (lf 1417373) (lf 1417373)) (node (lf 12691900407449987498008) (lf 8486529211176512684116) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 69826438225983) (lf 8781370839695903424538) (lf 69826438225983) (lf 69826438225983)))))) (node (node (node (node (node (lf 286725) (lf 140204310388959) (lf 6494019610548032061466) (lf 286725)) (node (lf 18143888187405) (lf 819754097288069172) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228341791) (lf 123157516910646) (lf 4228341791) (lf 4228341791)) (node (lf 15101272279) (lf 9150639019429028773972) (lf 15101272279) (lf 15101272279))) (node (node (lf 221195) (lf 3326251) (lf 8191210143922015158310) (lf 221195)) (node (lf 11476967587) (lf 1053965467436007520) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 7527082324569524437036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9371954918371161194654) (lf 7969660047360073564168) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 14026940553) (lf 3318163) (lf 8191291226307494019142) (lf 14026940553)) (node (lf 1351106279510458380) (lf 8043735262827291246616) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 936861435992506508) (lf 8265060178308352278580) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407143526567) (lf 7969786150348663422988) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 118209782210711) (lf 10201653272) (lf 118209782210711) (lf 118209782210711)) (node (lf 3557187621) (lf 8264961085922410414108) (lf 3557187621) (lf 3557187621)) (node (lf 46734814781461) (lf 8634040096878999814198) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856716849) (lf 8191327227616722354196) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1597575) (lf 3482023) (lf 8191246166121964421146) (lf 1597575)) (node (lf 2080595991) (lf 1144013270459334708) (lf 2080595991) (lf 2080595991)) (node (lf 1144019321196298398) (lf 117661435084876) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9150593986187843240088) (lf 9150666042126304673878) (lf 9150593986187843240088) (lf 9150593986187843240088))) (node (node (lf 6346382602072256233604) (lf 3522875) (lf 7969930282029413957674) (lf 6346382602072256233604)) (node (lf 125906229502117) (lf 8412417942723020161048) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564253893) (lf 9150503889449974857772) (lf 14564253893) (lf 14564253893)) (node (lf 123709622460577) (lf 7231862342004387381256) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 14161207443) (lf 3408231) (lf 14161207443) (lf 14161207443)) (node (lf 3288719399) (lf 8634058094784834912280) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 8486466143189543338036) (lf 14027448519) (lf 14027448519)) (node (lf 136355549855972) (lf 7453160227091591118868) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 2214797333) (lf 1116976279800709144) (lf 2214797333) (lf 2214797333)) (node (lf 65425170161703) (lf 9371900838335818137628) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232775721031) (lf 9150666024534118629430) (lf 52232775721031) (lf 52232775721031)) (node (lf 811091) (lf 7969732112650693017622) (lf 811091) (lf 811091)))) (node (node (node (lf 2483200005) (lf 3326223) (lf 7674638256163890004000) (lf 2483200005)) (node (lf 8191210140627843104918) (lf 1008918476045942860) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161584323) (lf 125358687682646) (lf 14161584323) (lf 14161584323)) (node (lf 1826911) (lf 9150666047623862812768) (lf 1826911) (lf 1826911))) (node (node (lf 1187979) (lf 3293511) (lf 8781541988576371720240) (lf 1187979)) (node (lf 100617059360931) (lf 128653061865496) (lf 100617059360931) (lf 100617059360931)) (node (lf 1712265) (lf 8634058105779951190060) (lf 1712265) (lf 1712265)) (node (lf 15504007363) (lf 7674512144379207122956) (lf 15504007363) (lf 15504007363))) (node (node (lf 99516071190675) (lf 3506545) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226791) (lf 98966515908636) (lf 12819226791) (lf 12819226791)) (node (lf 12396716473473078771728) (lf 9150611980239078457396) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1957999) (lf 6493974571253223391252) (lf 1957999) (lf 1957999))) (node (node (lf 119307817394325) (lf 12214919222) (lf 119307817394325) (lf 119307817394325)) (node (lf 450585) (lf 9372062967922403770396) (lf 450585) (lf 450585)) (node (lf 119311441649815) (lf 9150666026733141884986) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523817079) (lf 8781442895090918227990) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 319495) (lf 3490077) (lf 7969903254934091546656) (lf 319495)) (node (lf 123705863954585) (lf 1008923973335646294) (lf 123705863954585) (lf 123705863954585)) (node (lf 13758931139) (lf 136354475212896) (lf 13758931139) (lf 13758931139)) (node (lf 140202833862875) (lf 855768599447978010) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1140957193) (lf 3473749) (lf 7969903271426765963326) (lf 1140957193)) (node (lf 129204227498147) (lf 8633886957998994522136) (lf 129204227498147) (lf 129204227498147)) (node (lf 8043708269824413548682) (lf 9372062976718496792620) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61029808365639) (lf 6272613637970259607564) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7822230220957885309060) (lf 3416479) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 131953275011216) (lf 8412490002516081475612) (lf 131953275011216) (lf 131953275011216)) (node (lf 8855446076609906966672) (lf 8265060179407863906358) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140203907735759) (lf 7969786154746709934100) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 85232590957989897410068490) (lf 15704342539) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325099) (lf 112162266251316) (lf 12819325099) (lf 12819325099)) (node (lf 53332287348821) (lf 8486466160781729382484) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783927) (lf 8781623039076013375510) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 548875) (lf 140204243271870) (lf 8191120065332397817882) (lf 548875)) (node (lf 1279039888305586188) (lf 954862086109429812) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8523341855) (lf 131953610063926) (lf 8523341855) (lf 8523341855)) (node (lf 14564384921) (lf 9150566962934502342742) (lf 14564384921) (lf 14564384921))) (node (node (lf 1269899) (lf 3178801) (lf 7305703380186586021930) (lf 1269899)) (node (lf 12013854883) (lf 1117019160485757030) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106338197510) (lf 9150395803058917769260) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1843297) (lf 7010438362724686807048) (lf 1843297) (lf 1843297))) (node (node (lf 7674638256168252833928) (lf 3440993) (lf 8781650087062056714310) (lf 7674638256168252833928)) (node (lf 11879686315) (lf 8634031073187070640152) (lf 11879686315) (lf 11879686315)) (node (lf 1695823) (lf 9150503893848021368884) (lf 1695823) (lf 1695823)) (node (lf 131407143297191) (lf 7453367388276404027404) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7896026205551489900678) (lf 810731504870522904) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12148170917) (lf 9150404801462079504412) (lf 12148170917) (lf 12148170917)) (node (lf 12544308434414017740820) (lf 9150566945342316298294) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16175194321) (lf 7231817313704694988822) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 1335443) (lf 3227913) (lf 8191327230915257237530) (lf 1335443)) (node (lf 6375596055) (lf 954863185621057590) (lf 6375596055) (lf 6375596055)) (node (lf 516145) (lf 136353133035596) (lf 516145) (lf 516145)) (node (lf 1558297154224275530) (lf 9150612001129799385178) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 7527046286980775231620) (lf 3375425) (lf 7305766433879904206896) (lf 7527046286980775231620)) (node (lf 1026919682631049378) (lf 9371648634557661675544) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1712327) (lf 8412670155297269645356) (lf 1712327) (lf 1712327)) (node (lf 123709957996704) (lf 8191327221019652587528) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1220629) (lf 3441003) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 8486511163792654336024) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 8265123228703135580212) (lf 14966972619) (lf 14966972619)) (node (lf 1630363545429098570) (lf 5903651739295679725588) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 2214797321) (lf 810733704162213916) (lf 2214797321) (lf 2214797321)) (node (lf 105015642742935) (lf 9150566931048665137180) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 8486457139288823463994) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023651) (lf 7674593214670058078230) (lf 2023651) (lf 2023651)))) (node (node (node (lf 10000343173) (lf 3227927) (lf 7305766425083811184672) (lf 10000343173)) (node (lf 6509830175) (lf 981901276328181844) (lf 6509830175) (lf 6509830175)) (node (lf 15235342531) (lf 136353804124246) (lf 15235342531) (lf 15235342531)) (node (lf 69825498701911) (lf 9150639028225121796196) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 1695889) (lf 3244363) (lf 8191327243009885143088) (lf 1695889)) (node (lf 1035923583015338118) (lf 7822194189957278826520) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 8855446056262632734764) (lf 58829979623499) (lf 58829979623499)) (node (lf 8634112179769926238370) (lf 5682272791614206427148) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 86321931657349) (lf 3539315) (lf 86321931657349) (lf 86321931657349)) (node (lf 1450033) (lf 116558702215196) (lf 1450033) (lf 1450033)) (node (lf 15101206735) (lf 9371981916323250487348) (lf 15101206735) (lf 15101206735)) (node (lf 69826572574767) (lf 7969714097152671875092) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 972865490711134356) (lf 13690830859) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 991257) (lf 112161729380396) (lf 991257) (lf 991257)) (node (lf 118211661586583) (lf 9150566957436944203852) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 7969849206241004863510) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1368199) (lf 3309861) (lf 8781623044573571514400) (lf 1368199)) (node (lf 123705863905425) (lf 1080981567642140758) (lf 123705863905425) (lf 123705863905425)) (node (lf 125907840311491) (lf 131956697071716) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025162911) (lf 999903578733396030) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 2214731785) (lf 3424599) (lf 8191327250706466537534) (lf 2214731785)) (node (lf 129205167022243) (lf 7896026202248525037592) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634058124478159274122) (lf 8043600170231632674868) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13208400242012121219142) (lf 7969714092754625363980) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 47830836371475) (lf 3539325) (lf 47830836371475) (lf 47830836371475)) (node (lf 3557187619) (lf 6715425576528734748700) (lf 3557187619) (lf 3557187619)) (node (lf 6107619411) (lf 7896161326730020814902) (lf 6107619411) (lf 6107619411)) (node (lf 131407411994799) (lf 8781505944386189901844) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120409073885339) (lf 16107266160) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911211163) (lf 123157382692916) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287348761) (lf 8486484175180238897236) (lf 53332287348761) (lf 53332287348761)) (node (lf 9372063017957162926262) (lf 6493974574551758274586) (lf 9372063017957162926262) (lf 9372063017957162926262))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 8191147086930162090010) (lf 77978150488493595035746308)) (node (lf 88521223348365) (lf 981883684142137396) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911309471) (lf 117660227125306) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709622493337) (lf 9371954913417183887446) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 42334217805837) (lf 3424565) (lf 7305766430581369323562) (lf 42334217805837)) (node (lf 8338730055520019054755) (lf 1117024658312331376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430036163) (lf 8486322023603420708908) (lf 14430036163) (lf 14430036163)) (node (lf 53332287299617) (lf 7969669054559328321544) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1812127763) (lf 3539297) (lf 8781623067663315697738) (lf 1812127763)) (node (lf 11611234445) (lf 8265105198911463276568) (lf 11611234445) (lf 11611234445)) (node (lf 7449747535) (lf 8265096207105371308084) (lf 7449747535) (lf 7449747535)) (node (lf 1892581) (lf 8191327223218675843084) (lf 1892581) (lf 1892581))) (node (node (lf 13745439023113) (lf 918817896196046872) (lf 13745439023113) (lf 13745439023113)) (node (lf 99517749035156) (lf 8633995046589074866204) (lf 99517749035156) (lf 99517749035156)) (node (lf 117112149942421) (lf 8486529194683838267446) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507124760752) (lf 8191048005539336503318) (lf 132507124760752) (lf 132507124760752)))) (node (node (node (lf 1089541) (lf 3178765) (lf 7969741125347505913888) (lf 1089541)) (node (lf 12819112095) (lf 1116992772475125814) (lf 12819112095) (lf 12819112095)) (node (lf 175926021586976) (lf 123159530176596) (lf 175926021586976) (lf 175926021586976)) (node (lf 122610245066955) (lf 9150666044325327929434) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 647185) (lf 3547567) (lf 8781505959779352690736) (lf 647185)) (node (lf 1026919682631049348) (lf 102264782405656) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1630345) (lf 9150539918246993887276) (lf 1630345) (lf 1630345)) (node (lf 6913040483) (lf 6051198665889813790732) (lf 6913040483) (lf 6913040483))) (node (node (lf 29139004497941) (lf 3260783) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 8486529178191163850776) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 9371927873127721943092) (lf 16040845519) (lf 16040845519)) (node (lf 131407411962027) (lf 7010456383720266088468) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 84628054144109948558278664) (lf 1053928081825431563) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 855784546461073558) (lf 8486529180390187106332) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 103367511432038939215151174) (lf 9150548933142830039098) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859763) (lf 7969759134248457289750) (lf 1859763) (lf 1859763)))) (node (node (node (lf 13221601413) (lf 3522841) (lf 8781505950983259668512) (lf 13221601413)) (node (lf 53328528777233) (lf 1053958868151468043) (lf 53328528777233) (lf 53328528777233)) (node (lf 1613893) (lf 126458467762266) (lf 1613893) (lf 1613893)) (node (lf 105785658228184424664186958) (lf 9150666050922397696102) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 1302663) (lf 3490125) (lf 7969876249829001691198) (lf 1302663)) (node (lf 1400875) (lf 9150359763266782461976) (lf 1400875) (lf 1400875)) (node (lf 113813212455107) (lf 9150611975841031946284) (lf 113813212455107) (lf 113813212455107)) (node (lf 13134604253569890156580) (lf 6125012663782550487052) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 117108257235077) (lf 3424633) (lf 117108257235077) (lf 117108257235077)) (node (lf 7583703057) (lf 128653330300956) (lf 7583703057) (lf 7583703057)) (node (lf 14027432081) (lf 7527109351664846848054) (lf 14027432081) (lf 14027432081)) (node (lf 110620845065368920025317422) (lf 7305649324896429572116) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1269787) (lf 14362435670) (lf 1269787) (lf 1269787)) (node (lf 34638576115739) (lf 123156845821996) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804116066455) (lf 8634103159368411021388) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 7674728322658879438870) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 9739988966106397196292) (lf 3260711) (lf 7010555471708161441828) (lf 9739988966106397196292)) (node (lf 1008894837821505680) (lf 1144031961552699403) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13758931077) (lf 131956831289446) (lf 13758931077) (lf 13758931077)) (node (lf 140202699612375) (lf 6493884492663606050824) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 5436088337) (lf 3359067) (lf 8781541999571487998020) (lf 5436088337)) (node (lf 8633913990596238000266) (lf 9371765728147973521432) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 42336231399437) (lf 8633895980591412068404) (lf 42336231399437) (lf 42336231399437)) (node (lf 15504007335) (lf 6494019602851450667020) (lf 15504007335) (lf 15504007335))) (node (node (lf 84023517546408279848181766) (lf 3441023) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550840499) (lf 8043591149838238384156) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 8486457137089800208438) (lf 14295916691) (lf 14295916691)) (node (lf 140203773452463) (lf 7969885233938512265236) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8043492070650799079562) (lf 16644137080) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1532061) (lf 131953475846196) (lf 1532061) (lf 1532061)) (node (lf 66526426865689) (lf 8855446078252865290324) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712122584) (lf 7674566195271317061658) (lf 16712122584) (lf 16712122584))))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 8191210137324945391642) (lf 1335429)) (node (lf 2214846491) (lf 1053941277911760948) (lf 2214846491) (lf 2214846491)) (node (lf 140200551833775) (lf 131953878499386) (lf 140200551833775) (lf 140200551833775)) (node (lf 16711950553) (lf 8855473100950141190230) (lf 16711950553) (lf 16711950553))) (node (node (lf 112711552868493) (lf 3359035) (lf 8781532978078582079530) (lf 112711552868493)) (node (lf 10773132750418740527108) (lf 6641530511643681980440) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503909063) (lf 9150422824656682041388) (lf 15503909063) (lf 15503909063)) (node (lf 1585320401054597152) (lf 7969687068957837836296) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 12013707411) (lf 3457381) (lf 8781650096957661364312) (lf 12013707411)) (node (lf 11611185293) (lf 8855401009271242670104) (lf 11611185293) (lf 11611185293)) (node (lf 6375989319) (lf 9150539922645040398388) (lf 6375989319) (lf 6375989319)) (node (lf 16712081637) (lf 6493929535256949604372) (lf 16712081637) (lf 16712081637))) (node (node (lf 48930482233367) (lf 981868290979348504) (lf 48930482233367) (lf 48930482233367)) (node (lf 4228309015) (lf 8412670146501176623132) (lf 4228309015) (lf 4228309015)) (node (lf 972894631594852500) (lf 8634112154473037873206) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 958515) (lf 7305631311597431685142) (lf 958515) (lf 958515)))) (node (node (node (lf 4630585349) (lf 3211535) (lf 8781415878990712094752) (lf 4630585349)) (node (lf 14966579355) (lf 1116994971229945914) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 131955623329876) (lf 5033746499) (lf 5033746499)) (node (lf 122060489244826) (lf 8855473106447699329120) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 385055) (lf 3162439) (lf 8191237171017337569328) (lf 385055)) (node (lf 10847144907794593103878) (lf 119856968712216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1777861) (lf 8486466138791496826924) (lf 1777861) (lf 1777861)) (node (lf 15772459235) (lf 7010429357724455305228) (lf 15772459235) (lf 15772459235))) (node (node (lf 46732801187861) (lf 3375473) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 9371999915328597213208) (lf 16040468655) (lf 16040468655)) (node (lf 62127843418129) (lf 9150593965840568942644) (lf 62127843418129) (lf 62127843418129)) (node (lf 130857656139946) (lf 7969687075554907602964) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 88520954929289) (lf 1116978478823964700) (lf 88520954929289) (lf 88520954929289)) (node (lf 1107989974220062870) (lf 9150620974244193681436) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441748119) (lf 9371972912422530613306) (lf 119311441748119) (lf 119311441748119)) (node (lf 958565) (lf 7305703369191469744150) (lf 958565) (lf 958565)))) (node (node (node (lf 7231862348606289805445) (lf 3326235) (lf 8781532972581023940640) (lf 7231862348606289805445)) (node (lf 6509830161) (lf 1117009264881107028) (lf 6509830161) (lf 6509830161)) (node (lf 11953868503918561476612) (lf 125359358771296) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 105785658228184424395685918) (lf 9372063014101892137072) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 1695903) (lf 3342673) (lf 7969885257028256448574) (lf 1695903)) (node (lf 90068884478223274941366282) (lf 7822230218754297856024) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314784459) (lf 9150620983040286703660) (lf 129207314784459) (lf 129207314784459)) (node (lf 125909316706469) (lf 7305604284502109274124) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7822122132367603810436) (lf 3187075) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 97318457409680) (lf 6641602571436743295004) (lf 97318457409680) (lf 97318457409680)) (node (lf 16175079633) (lf 8633913996089433210934) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735787) (lf 7969741118750436147220) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 50029859659795) (lf 15301959780) (lf 50029859659795) (lf 50029859659795)) (node (lf 1414164371814629402) (lf 136350985551916) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9076770979996205891734) (lf 9150639015030982262860) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130775) (lf 7969930271034297679894) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 10268778629) (lf 3195179) (lf 7969903257133114802212) (lf 10268778629)) (node (lf 2617548835) (lf 1117012563415990362) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 139653681234026) (lf 125908377247941) (lf 125908377247941)) (node (lf 140202699579599) (lf 6124985639985762959368) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 11879456909) (lf 3539291) (lf 8781623064364780814404) (lf 11879456909)) (node (lf 26941055131661) (lf 9150422813661565763608) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 8043618184630142189620) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781959) (lf 8781415867995595816972) (lf 16577781959) (lf 16577781959))) (node (node (lf 100615985504407) (lf 1105931) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388643) (lf 8633886960198017777692) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 9371900852629469298742) (lf 14698569923) (lf 14698569923)) (node (lf 9372026984762365821102) (lf 7969903248337021779988) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1286173) (lf 1035922481624170540) (lf 1286173) (lf 1286173)) (node (lf 102266662387868) (lf 112162400469046) (lf 102266662387868) (lf 102266662387868)) (node (lf 123709622509781) (lf 9150611997831264501844) (lf 123709622509781) (lf 123709622509781)) (node (lf 1720444884563640414) (lf 6272631660065350516762) (lf 1720444884563640414) (lf 1720444884563640414)))))) (node (node (node (node (node (lf 548869) (lf 140204310388927) (lf 7305676349792728727578) (lf 548869)) (node (lf 1279039888305635348) (lf 819754097556504628) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8523341883) (lf 125356540198966) (lf 8523341883) (lf 8523341883)) (node (lf 136904298930391) (lf 9150666041026793046100) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 352267) (lf 3375405) (lf 8781505954281794551846) (lf 352267)) (node (lf 12013838499) (lf 1117015861950873696) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 8264952087519248678956) (lf 1630279) (lf 1630279)) (node (lf 9371954918371161129118) (lf 5903633718300100444168) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 11879587985) (lf 3342687) (lf 8781587036667273412678) (lf 11879587985)) (node (lf 1351104630041640972) (lf 8265096191712208519192) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114362968260748) (lf 8412634130898297126964) (lf 114362968260748) (lf 114362968260748)) (node (lf 127008828350631) (lf 8781442889593360089100) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 6715326495144419672198) (lf 10200743947) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3557187605) (lf 8412535038512355262492) (lf 3557187605) (lf 3557187605)) (node (lf 48933972254741) (lf 9150548930943806783542) (lf 48933972254741) (lf 48933972254741)) (node (lf 202317723713616) (lf 8781623037976501747732) (lf 202317723713616) (lf 202317723713616)))) (node (node (node (lf 1204363) (lf 3383707) (lf 8781541976481743814682) (lf 1204363)) (node (lf 4228112411) (lf 1144013269854748683) (lf 4228112411) (lf 4228112411)) (node (lf 1144019321196232862) (lf 123158993305676) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1794139) (lf 9372026971011221946454) (lf 1794139) (lf 1794139))) (node (node (lf 7526974222789667537028) (lf 3162431) (lf 8191327239711350259754) (lf 7526974222789667537028)) (node (lf 125905692565637) (lf 8486204919017992585240) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630405) (lf 9371864818334892130348) (lf 1630405) (lf 1630405)) (node (lf 123709958062288) (lf 7969786148149640167432) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 12013756563) (lf 3457383) (lf 12013756563) (lf 12013756563)) (node (lf 4228259887) (lf 9150566928849641881624) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 8634040095779488186420) (lf 14966989007) (lf 14966989007)) (node (lf 1925227) (lf 7674521155976508391444) (lf 1925227) (lf 1925227))) (node (node (lf 1677893641) (lf 1143997877296545816) (lf 1677893641) (lf 1677893641)) (node (lf 105015642841255) (lf 8265105201110486532124) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232775720983) (lf 9372062982216054931510) (lf 52232775720983) (lf 52232775720983)) (node (lf 811059) (lf 7010510428015306260502) (lf 811059) (lf 811059)))) (node (node (node (lf 4630683653) (lf 3195157) (lf 7969786161343779700768) (lf 4630683653)) (node (lf 1318945) (lf 1117004867103031372) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 126458199326806) (lf 15235326147) (lf 15235326147)) (node (lf 53332690034775) (lf 9372026976508780085344) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1187975) (lf 3342663) (lf 7969903263730184568880) (lf 1187975)) (node (lf 127005875298467) (lf 131951596797976) (lf 127005875298467) (lf 127005875298467)) (node (lf 1777801) (lf 8855419034664868462636) (lf 1777801) (lf 1777801)) (node (lf 15504007331) (lf 7969660049559096819724) (lf 15504007331) (lf 15504007331))) (node (node (lf 117108257235091) (lf 3359091) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452263) (lf 100066027552796) (lf 16040452263) (lf 16040452263)) (node (lf 14027448525) (lf 9371972909123995729972) (lf 14027448525) (lf 14027448525)) (node (lf 62129856929895) (lf 7010483405318030360596) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 119307817394313) (lf 12214951990) (lf 119307817394313) (lf 119307817394313)) (node (lf 991287) (lf 98967589650476) (lf 991287) (lf 991287)) (node (lf 135804250415255) (lf 9372062984415078187066) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147495) (lf 7231979443291280621590) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 581639) (lf 3522845) (lf 7969930276531855818784) (lf 581639)) (node (lf 88521223381137) (lf 1008923970718318603) (lf 88521223381137) (lf 88521223381137)) (node (lf 14295802051) (lf 139653010145376) (lf 14295802051) (lf 14295802051)) (node (lf 123710025195679) (lf 792721503199559712) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 2214731789) (lf 3490133) (lf 7969930293024530235454) (lf 2214731789)) (node (lf 129205167038635) (lf 9150395792063801491480) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634004080183119200394) (lf 6863008549512073887796) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 56631493189671) (lf 6493974566855176880140) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1237015) (lf 3441021) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 8633850931400998748188) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 8633995060882726027318) (lf 1728595) (lf 1728595)) (node (lf 140203907735727) (lf 7305766418486741418004) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 120407194837147) (lf 15704612970) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325083) (lf 116560312827956) (lf 12819325083) (lf 12819325083)) (node (lf 66526426882133) (lf 8855401042256591503444) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 8781650060673777647638) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 286739) (lf 140204243140798) (lf 8781415875692177211418) (lf 286739)) (node (lf 88521223397525) (lf 954862086377865268) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823216705591) (lf 136351656640566) (lf 69823216705591) (lf 69823216705591)) (node (lf 136903762043033) (lf 8412724221582542372950) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 1400971) (lf 3211569) (lf 7969786166841337839658) (lf 1400971)) (node (lf 15235080355) (lf 1080992562758418538) (lf 15235080355) (lf 15235080355)) (node (lf 12027736550504384708614) (lf 7527091331768779194412) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 53332690018385) (lf 7231799291609604079624) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1204243) (lf 3473761) (lf 8191291228506517274698) (lf 1204243)) (node (lf 97318390292621) (lf 8855392002071987912728) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 9371864822732938641460) (lf 5436465227) (lf 5436465227)) (node (lf 135805189808295) (lf 8781541968785162420236) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7896026205551422750854) (lf 810731505138958360) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12148170901) (lf 7822257242551085383708) (lf 12148170901) (lf 12148170901)) (node (lf 12544308436063486509076) (lf 8486511180285328752694) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16175194289) (lf 7305604289999667413014) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 1597587) (lf 3260681) (lf 8781623041275036631066) (lf 1597587)) (node (lf 6375858207) (lf 963870384875814966) (lf 6375858207) (lf 6375858207)) (node (lf 516129) (lf 139651667968076) (lf 516129) (lf 516129)) (node (lf 1558297154224275482) (lf 9371972930014716657754) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 139275) (lf 3408193) (lf 7674701315354766327856) (lf 139275)) (node (lf 1026915284114751620) (lf 94568200896536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027382921) (lf 8486457131592242069548) (lf 14027382921) (lf 14027382921)) (node (lf 1013431976446263456) (lf 5534689831825006821388) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 15944596496403) (lf 3457387) (lf 15944596496403) (lf 15944596496403)) (node (lf 7449468971) (lf 8634085116382599184408) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 8412697181293080428596) (lf 16040714443) (lf 16040714443)) (node (lf 1630363545429098538) (lf 6125012668180596998164) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 48930482233353) (lf 954848891969896476) (lf 48930482233353) (lf 48930482233353)) (node (lf 135802505322663) (lf 8486511165991677591580) (lf 135802505322663) (lf 135802505322663)) (node (lf 65427317907527) (lf 9150539925943575281722) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023635) (lf 7969741119849947774998) (lf 2023635) (lf 2023635)))) (node (node (node (lf 11074084997) (lf 3277079) (lf 7674701306558673305632) (lf 11074084997)) (node (lf 2214830105) (lf 1008922873824018516) (lf 2214830105) (lf 2214830105)) (node (lf 14161633475) (lf 139652339056726) (lf 14161633475) (lf 14161633475)) (node (lf 53332690001951) (lf 9150666049822886068324) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1302667) (lf 3260747) (lf 8781623053369664536624) (lf 1302667)) (node (lf 1035927981061849222) (lf 7895981166252251250712) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 9150593961442522431532) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1876069) (lf 7231799293808627335180) (lf 1876069) (lf 1876069))) (node (node (lf 99516339658901) (lf 3252619) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719405) (lf 117658213859356) (lf 3288719405) (lf 3288719405)) (node (lf 16174948559) (lf 9150639001836842729524) (lf 16174948559) (lf 16174948559)) (node (lf 69826438324327) (lf 8191075026037589147668) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 972861642219094152) (lf 14228185172) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1405189058061565976) (lf 116559775957036) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 135804653068487) (lf 8634085144969901506636) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800663) (lf 8191210135125922136086) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1630343) (lf 3162407) (lf 8781650066171335786528) (lf 1630343)) (node (lf 725166411895472272) (lf 1117010364392734806) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 125908377182403) (lf 136354743648356) (lf 125908377182403) (lf 125908377182403)) (node (lf 140202833862863) (lf 5460866824533992112136) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 3288473609) (lf 3490135) (lf 8781623061066245931070) (lf 3288473609)) (node (lf 6862972516324592599178) (lf 8264961083723387158552) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 8264961099116549947444) (lf 1679437) (lf 1679437)) (node (lf 13208400242012121219110) (lf 8781370831999322030092) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 84022336846697872777953286) (lf 3359103) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187603) (lf 6862999529118679597084) (lf 3557187603) (lf 3557187603)) (node (lf 14430150867) (lf 8043735279319965663286) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485263) (lf 7305793440084505690132) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 120409073901723) (lf 16643981319) (lf 120409073901723) (lf 120409073901723)) (node (lf 855786745484361882) (lf 125356405981236) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526426882073) (lf 9150566961834990714964) (lf 66526426882073) (lf 66526426882073)) (node (lf 2039929) (lf 7010483408616565243930) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 7231979445490303877146) (lf 1106053)) (node (lf 10805813389) (lf 1008905281906409524) (lf 10805813389) (lf 10805813389)) (node (lf 140200551866551) (lf 123157785346106) (lf 140200551866551) (lf 140200551866551)) (node (lf 16711885013) (lf 8855464093750886432854) (lf 16711885013) (lf 16711885013))) (node (node (lf 80999653353768227677749252) (lf 3506485) (lf 7969849217236121141290) (lf 80999653353768227677749252)) (node (lf 1351717) (lf 1144050653854679160) (lf 1351717) (lf 1351717)) (node (lf 15503777987) (lf 8633895976193365557292) (lf 15503777987) (lf 15503777987)) (node (lf 1585320401457315920) (lf 8191029983444245594120) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 5570224147) (lf 3375461) (lf 8191327260602071187536) (lf 5570224147)) (node (lf 11879686309) (lf 8412679151501408124952) (lf 11879686309) (lf 11879686309)) (node (lf 5302214727) (lf 8412670159695316156468) (lf 5302214727) (lf 5302214727)) (node (lf 16712081639) (lf 8781623033578455236620) (lf 16712081639) (lf 16712081639))) (node (node (lf 1677910037) (lf 954846692946640920) (lf 1677910037) (lf 1677910037)) (node (lf 1499191) (lf 9150503880653881835548) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 8634103147273783115830) (lf 119311307415701) (lf 119311307415701)) (node (lf 974965) (lf 6493974572352735019030) (lf 974965) (lf 974965)))) (node (node (node (lf 872488965) (lf 3195149) (lf 8191102054232423186464) (lf 872488965)) (node (lf 14966595743) (lf 1144014369970962486) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 125358553464916) (lf 1597507) (lf 1597507)) (node (lf 122610245066907) (lf 9372063002007264231514) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 253963) (lf 3178821) (lf 7305793455477668479024) (lf 253963)) (node (lf 1368103) (lf 112160387203096) (lf 1368103) (lf 1368103)) (node (lf 14564335813) (lf 9371900847131911159852) (lf 14564335813) (lf 14564335813)) (node (lf 7181475939) (lf 6124985642184786214924) (lf 7181475939) (lf 7181475939))) (node (node (lf 46731190542357) (lf 3285391) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702699) (lf 9150611964845915668504) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 8412724202890844700724) (lf 1712209) (lf 1712209)) (node (lf 131407411765419) (lf 7231817312605183361044) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 88520954929301) (lf 1080949681804935196) (lf 88520954929301) (lf 88520954929301)) (node (lf 1107989974220161190) (lf 8634103132980131954716) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 103367511432038939215151126) (lf 9371927876426256826426) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1728691) (lf 8781415873493153955862) (lf 1728691) (lf 1728691)))) (node (node (node (lf 11074183301) (lf 3195163) (lf 7674728328156437577760) (lf 11074183301)) (node (lf 6509830173) (lf 1053958870366240852) (lf 6509830173) (lf 6509830173)) (node (lf 55531042021443) (lf 131956025983066) (lf 55531042021443) (lf 55531042021443)) (node (lf 105784551419033653416149022) (lf 9372063008604333998182) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1433735) (lf 3178833) (lf 8781532989073698357310) (lf 1433735)) (node (lf 58827026571307) (lf 9371720692151699734552) (lf 58827026571307) (lf 58827026571307)) (node (lf 129206509478091) (lf 9371972904725949218860) (lf 129206509478091) (lf 129206509478091)) (node (lf 1603345245796859940) (lf 6272586616372495335436) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 117110136316053) (lf 3449251) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124826914795126800) (lf 131951865233436) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353741) (lf 7822257256844736544822) (lf 132506252353741) (lf 132506252353741)) (node (lf 110621361578709332299202606) (lf 7674584206371291693076) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 32437673631771) (lf 14630469643) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576050203) (lf 125355869110316) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798002144061571270) (lf 9150611993433217990732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 7674737329858134196246) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1188959098322862084) (lf 3309863) (lf 7969786163542802956324) (lf 1188959098322862084)) (node (lf 1008894837821472912) (lf 1008926172627337306) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15369674949) (lf 136354877866086) (lf 15369674949) (lf 15369674949)) (node (lf 122610245099679) (lf 5534689829625983565832) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 5436219409) (lf 3391835) (lf 8191291225207982391364) (lf 5436219409)) (node (lf 8633913991695749628042) (lf 7822257240352062128152) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388872717) (lf 9150404814656219037748) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577847527) (lf 7010528436916257636364) (lf 16577847527) (lf 16577847527))) (node (node (lf 84023517546408279781031942) (lf 3473791) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170915) (lf 8264952078723155656732) (lf 12148170915) (lf 12148170915)) (node (lf 14698602707) (lf 8634031089679745056822) (lf 14698602707) (lf 14698602707)) (node (lf 9372026984762366017742) (lf 8191246162823429537812) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 8043618172539944263818) (lf 17046757502) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1482925) (lf 136351522422836) (lf 1482925) (lf 1482925)) (node (lf 66526963769369) (lf 9150593983432754987092) (lf 66526963769369) (lf 66526963769369)) (node (lf 3113076) (lf 7969714100451206758426) (lf 3113076) (lf 3113076))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 7674728324857902694426) (lf 1597573)) (node (lf 2214846487) (lf 1053941275965161483) (lf 2214846487) (lf 2214846487)) (node (lf 140200551833759) (lf 136351925076026) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101272217) (lf 9150621006130030886998) (lf 15101272217) (lf 15101272217))) (node (node (lf 112710479093893) (lf 3391803) (lf 7674737340853250474026) (lf 112710479093893)) (node (lf 10773348927598900822020) (lf 6715317487938654404632) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023044291) (lf 8486421102795223040044) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025179345) (lf 7010483398720960593928) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 14161191059) (lf 3506533) (lf 14161191059) (lf 14161191059)) (node (lf 792728653582860428) (lf 9150548914451132366872) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731143) (lf 9371900851529957670964) (lf 7449731143) (lf 7449731143)) (node (lf 1974501) (lf 7010438369321756573716) (lf 1974501) (lf 1974501))) (node (node (lf 1677910025) (lf 1053925885017407512) (lf 1677910025) (lf 1677910025)) (node (lf 3691307031) (lf 8486457122796149047324) (lf 3691307031) (lf 3691307031)) (node (lf 117112082825364) (lf 8855473083357955145782) (lf 117112082825364) (lf 117112082825364)) (node (lf 974947) (lf 7674566193072293806102) (lf 974947) (lf 974947)))) (node (node (node (lf 1409392645) (lf 3244303) (lf 7231916398394055458848) (lf 1409392645)) (node (lf 12819095703) (lf 1116994971498381370) (lf 12819095703) (lf 12819095703)) (node (lf 5570617411) (lf 136353669906516) (lf 5570617411) (lf 5570617411)) (node (lf 122060489179290) (lf 9150621011627589025888) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 647199) (lf 3211591) (lf 8781532981377116962864) (lf 647199)) (node (lf 10847144912192639614982) (lf 123155503644696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1613961) (lf 8634040091381441675308) (lf 1613961) (lf 1613961)) (node (lf 15369789635) (lf 7231790286609372577804) (lf 15369789635) (lf 15369789635))) (node (node (lf 46732801122309) (lf 3408241) (lf 46732801122309) (lf 46732801122309)) (node (lf 11745452199) (lf 9150666008041444212760) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192721) (lf 9371954894725486215220) (lf 62128917192721) (lf 62128917192721)) (node (lf 130857655943338) (lf 8781343814799604269076) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 119307817394327) (lf 11543863340) (lf 119307817394327) (lf 119307817394327)) (node (lf 9076653868811560468630) (lf 9150638988642703196188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881991) (lf 8855473085556978401338) (lf 122610110881991) (lf 122610110881991)) (node (lf 958549) (lf 7674638250666331865110) (lf 958549) (lf 958549)))) (node (node (node (lf 1105927) (lf 3375389) (lf 7674737335355692335136) (lf 1105927)) (node (lf 87046200935750735069642768) (lf 1117009265149542484) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11953940561512599404548) (lf 126458870415456) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 105785658223678075989245982) (lf 666609718516678668) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 1695919) (lf 3375445) (lf 8191246185913173721150) (lf 1695919)) (node (lf 90068884532267569981440010) (lf 8043591147639215128600) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129206509461699) (lf 8855491092258906521644) (lf 129206509461699) (lf 129206509461699)) (node (lf 15369543845) (lf 7969687071156861091852) (lf 15369543845) (lf 15369543845))) (node (node (lf 7822230220957885309074) (lf 3219847) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 131953275027628) (lf 6715389547731715719196) (lf 131953275027628) (lf 131953275027628)) (node (lf 15101206673) (lf 9150422830154240180278) (lf 15101206673) (lf 15101206673)) (node (lf 132507192090831) (lf 7969759133148945661972) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 50031738740763) (lf 15436144742) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814563866) (lf 139649520484396) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9076798002144061472918) (lf 9150666036628746534988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130743) (lf 8191291199919214952470) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 10268844169) (lf 3244331) (lf 8191327236412815376420) (lf 10268844169)) (node (lf 2885984291) (lf 1117012563684425818) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 136355548954736) (lf 117111747289221) (lf 117111747289221)) (node (lf 140202699579551) (lf 7010429355525432049672) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 14026940557) (lf 3162463) (lf 7674755370644922777670) (lf 14026940557)) (node (lf 24741897609229) (lf 9371783742546483036184) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 8264979113515059462196) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781927) (lf 7010555458514021908492) (lf 16577781927) (lf 16577781927))) (node (node (lf 118208171548823) (lf 136348502523915) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282388627) (lf 9150395794262824747036) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 8043744286519220420662) (lf 14698569875) (lf 14698569875)) (node (lf 9372026984762097385646) (lf 7969930269934786052116) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 18143888236565) (lf 1053936880133685292) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 116560447045686) (lf 1564735) (lf 1564735)) (node (lf 14564384981) (lf 9371972926716181774420) (lf 14564384981) (lf 14564384981)) (node (lf 1720444884563640382) (lf 6493992588950267789338) (lf 1720444884563640382) (lf 1720444884563640382)))))))
set_option maxRecDepth 524288 in
private def p40509 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x484a941c06109194a06061883b12ba235c2a151dda3ba030a93fc061000e01d2422c845018549f6030819902e149ee38c8362a4f31ca426951598d26456293bc82d11b5206e030881aa4eb208424852739076030a03dc06100f549c6061883b12ba20a403b526f8962176a8ead1d5057949b60cf91e2929325944a487aaa4d7101c5fd52698f260d8a039c061007601ca933c82d1121499666f807aa4c70664076832523c549860308074a4bf018401e8074a4bb1a4c2a2525b8192036c3fd875724b31e0c1b151e380c2482448288770576003c00291e2a41301844188851241147e68fc82c0915324dc45452578f260d8292ac2f906b9494e9008858a3d3005406191e9102d220e4828882a4a301ac12085c1031122ee4a788ba918f22ac463524f8f1e0d8a41ac835018520f641e80c2a2b3030c2a291591075493607e835ca497015c14182aaa49303241ae5247905a20e216dc3d705b549162b686470c5d472603691c8a487021c16d524184760efa90ac973113f259444f4319811603f418c9214961b2c3409a813917412c36586813d1551207e482881ea47f0ce4165523d8fee254c4b28962a40b032406a9204a3930ce48e4495592e623de4b288f691df255c4aa48439086030a470c8ef122625e2456c96511c12276456889ca4771f3c3268800a4730d24213523786e2103c1ee51cd81f647324b7c97112de23a291ac101037a0202919c52901c148c629a868690df03e4437487d818647a443e487b92ba21ea917c69f0bb948b614086e9058521ce4a7887290d321a4416c94f105948ae03180c323fe05da914c97111391a9608486a504ed223e43e888f06ad20de4af8836911b22341ab51478f561fdc8a38946a44f488c40052258f7623a4911c7f7228e25ba910d133122d485602980a4a3fb257c43e51f9a3fa21ca66dc065242920d641d895d106921be045804b0149208e3a48cda9043231c0618823108920564378877102a208441488c523f1487e41f80c29037030c41d883f102a206c41488c123f347e403b521d8872030c246883f2437253c460521990ee241446252178a5a1a2a90ac2810579484e21e848ca42310f42d88492a41f067c8e7520d822a47ea905c06301de067c426c0c3107620fc40a881b10522134904c073000605ba447c95f111d481e11a8426a40b013404052038122148c07051fba3f6030a900c94f109947fe42691fd929e20fa8fdc84122ea05ba449c821112547e6003848ca39b022c10a91cc9093257442451f780c600ec0768199239f01cc66fc0c3239e20a242dc93710b5336666f874b19b147d611d8426a3e70d0421351dfa3be21ba8f8c22502dd47be4ae886ea3db01a4040485792be215a8e2c0c9238922f64ae88bca3d7030c42b91e992be20f28f3c33b084d47768ee884283ef02340fb51e58232061a427c84f126e21d28f1c16f00e6478642491df92ba20a2423c95f108d474e04791d2a2d702448b551dd8576476e4108876a3b30d141dd51d792e624ae4b2892aa3ab21dc06188211085474e1a082f2856b0f345ee42ad855a007415a41fb811a07ea8e8c281057507ee09081fa911b030c44691cf92ba20ea8e6c0510149472e036834523930a0c16551c780da0d1414182cc92831e24412c825128147160658426a3871f143ff9135a26a1fca8e0c01f00620aaa8dfc5370a0546f604681faa37714c434544258a621a9a211c42501b6108a8dcc763101946de2388598a36b18043fa51b3851a0a3c3dc51b183020eea8d7c1db040d23a63e28800904f23a441389510fe546b612184272357037c34451a58fee1a6c8d28962a3531f7c3fa48ad904e22b28d3c7d1100146964b2890aa34715bc301916d82a2166a44ac7f722da22528d0c55b0f29467e43188e392ae238a47ac8f512e2217a8cec7d91019466e47d89131145237e46f919992e223d28cbc8f512e225428cac10706b9464e4b888e8a323255c44a518f805a00bc366518d8fae17b40b585b6a3170d041775189867e0bc28c3c4dd0a0546163fe8787127b25bc4b8893ca3070a1418882eea30317442e4812aa2ff01a408180808bbf11242ef517d812214ac22484eca2f706dc08c815aa2f321bc4ae888c914f25744534271819a03741385177918645d649b884ea2e71bcc37e87b8a2e3034c06c80328daf1ef436b916f8fee246c8b6c95712cd0a1e14382890f7145ae29684eca2d3040411981bd04dd459e29a80e0a2cb047c2c04f778f5a1ecc2ed4f2b9f0a3cac2d48f76a2c708dc34148ff92ba23fa8b0c1b70232057213cc0c701aa09d2139c279019209ca8afc7d90fe9457606d8274a2b722f48acc95d11ad455e19e877e8bbf024429584e48bb3177c3d785d8a2a7128c2ec46858122110c8a946818d0a03743405155846e1a8c2938686a2a713f429184e4a2a30aa41518032a29f172c2dc81cca29b13348a5c62d22931fdc47a914792e225828a2c34305e5450e14582eea283254c48cc965123144fe181913d8fee22244a18968a277133431951398e1a44a289bc54d0abe038289ac951226725c44b75131825207d2708d1311bea179c70851318bd617c46f3512f8ae615d4019512d86a61e2a895c37108020f6a894c28b067e0b4a893c647224b15b43165123878e30142f58c00a2430f1c606511f86a60c0a3f9c7bb0fe5) (ReplayFast.packedGroup 6 0x6847be53578fca202a9aac60526a719ac353444d889a112c3dc5351918e122a9a7c3f902b921f6043832d07ae21f29a6d1fd05bd4d2e8ef82bca6930e8c08891d1109e05ba261c4c303994d1e0259234a68b1d94405534384fa01cc8ef82baa4d3042c93452dd86564b729a0c53109414cfe44a838aa67b01ac11f80e0a6771f8c335880ea67320cc46e8544a66f09040c353358ede202a999c01b23d94cc63ae873ea65f131c0e6532d8736474295ec06b25794cae31381e4a6531a8c13a532784861082992c3d7044e0782991c33b04864aba8b3c24322cd4c863618740a63f17fc2b791b6a63b1a542a0531b8872122a98cc75f01c14c5e4558878a62b04640c752d9847e01ac96c531380261232985c53526154c461d883a90f71459e1a49166a61f1af43a05219a4321242986c39f23e2213c1604869a4ee150212fc86904bd4c2e40492fca6130e7c8f85307a2ea0052982d22912c14c0648988451052231c9805303850e0aba980c077000e122a97fc5b102ed4bf61a4877e8283161c0a052fb872e1082978d2f108414be622084a0a5bb0a048f7887b05764b7416f52f78b461b8c25052f5a3b620c403d52f3884610843f192f18692202a977c43909194bb63f1880aa5d704640c352e991661fda447c323111e0b72973c87311b54b9602980fb063a085e10b80a4a5c720241a48428a5c345bc36a52df873e474442791f0a5bb0e5c96ac3d108414b160d39260a56303442104447888e11143dc529f8452244a946d26123c247c2942c7e30cd6202a941c101038601348f6527d92ce244434b527991aa259a939c19923e1498e15d91db106201da92ec21525a9496e0c8807a877b06243f583b6876b0ed43d883bca45b48642465211905a01da8fcc52124b502660418098a3ab01948ea51f780ca47e24b8c517253d2056033881492db087c8fb42db810e0b6a4b5c0f10a8125a6289925c92cb022493c48c18a4223024b1c3312519257e033922c92bb14649084957843e4b124a7c06f2561250e10f927c9277087c93149398a224a0a49bc083250901de030807680f3018403c46d58f7a1b520f0c08503c10aee03282ba85bb021c16e41e3810a078a0f2c08503c9123e033848e891b019c24640978106025a268c08909a1122e033848a8927019c249449180ce124215fc065057d0b0e03282c2857b019415e42c180ca0b020bbc06302ed05c6031817082e7018c0b9417580c605d20b7c06302dd133e04484ce87171f041c5458f8f7e163a2c6c7bf0b19162e3df858a85bf021c16f44d38112134a2c4c7bf0b111b463de86d08da71ef4369408180d60202476c95711d9246e4ab891a926325944b1486192ca218240cc94f1031244e4ae92729193257449848b592ba2322459c8b51165229645a88a4911722d44454867916a219a42ac8b510a92446489891091f7244c47d48e79226239a46ac91311a921964898864925f250c49749279286249a48ec943123920764b8881c925325c4494492392e2248a455c8ab1275241e455890691e722ac47948dd91562372482c905127121b6482886c920724dc48148f1926e23c244dc9371135205e4af88169173257c45c486b92be21aa3fbc96d0fed259e4b587f692c7258c3fb496192c21fda4a6c9690fed252e4b387f68f5725343d5494792961eaa40ec9470f55005640e80149033206400a4817902e00528e8c06523a147c608a806323e14b6e07c804b23d948fe036923ea46b01a491a51b58fba46d28c4c08f2311462e047918aa307023c8c144e581221392056c08b015902a604580a8a27301b489c42cb80da0b2a273c09109cd13ae04884ea85a701b416942cf80da0b3a166c06d05990b4603682d085ef023c17b42ef811e0bba178c08f05e10bce04782f2a287023c8a142f5811e0bd20c3c06b030d0636035818c831f01ac0c740a78116029a052c08b014902ae04580aa831701ac0c5418980d60622898c08d226107d604681f483e702340f941f9811a07e2894c06d22514b661a49232a3cb08cc03581b723c94b5e36480329113250c44452d581f609ba969c06b046606f40c352d18d4209ca250c06f09414b3e11b868aa59b15dc32052cb8eba2042936c0ef24d94b2611292c7873e478a468c8ab11a145fe027917e8103013404048778aa6140a40fc015103e21da962c111032605ba961c08d047a4aba960c11b00654afe03683470df60b4295ec23301c14aee14182aea57312742ee52b782064ad619c836290fb21f416f5145811e451294bd29104ed18ae31591469083019494b40c39082030a959c61f0d614ac6085852501c14abe08588358a4e038204cc83501314ab62ae86b0810306e404052ab867a493a954c7850a854a9e35085dca54b021c91552a38b56451a950c8bd10514a7e03080891042484a93cc43d24f147e68fc80c2a3a30cac8e8529d82164a6294dc8bf1197257c4655299811e0cdc07044e9812213a294bc39b058520ee03080c3107625744148077000a47528ffc35b01c123063fd865e907f030c8ff817080eb030c41d883f12ba253c41488c100ea001c24544ed812213b28add15b0a894a5663a8c790e9e3202949c06d06720382946c227010a4a32948c68d0a894a3e1d191e2a51b0454945c3a324554a262aa80e0a50f03341b15285806e0262909c50f00c2)) (q (ReplayFast.packedGroup 6 0xf5c732548b8bfa4f1a83ac7f710ce082a732c08b011a3994a3d4eff85fe0bec77f4ef19de20bf483a54798122022c2ab8506a0131adc3694f3185b23b62772c091011a199431f4ed9811e3cc476c820104063d0a76ccf310116023c75c81ff1dc93b4e045808f011a076c04a8ed31db20bec76b4ecd83b63b32507c4cd0c5926c62b5858a935b02440469008931f26b44d8898f027a26624d8c137026a283a4d6c983135a04e44d84fff8ad217a42c54ffd8d6e0b6426687309da7022c047808d1da63ff417e8ffea01315c43204ecd85b213348044e65a91a0e8c78c8f89040a3b32515c03724c1288ea459479144628ac01380cf030e063c06884211cca523aa48c6f10f713996a3789bd06e202440468e65114a0f740ed92cd14fd39964bd949114fe076c7325491812202342bb947f0c862a6432291a69ccb023473287f6a91f009c0678187031e51bc51a548ba8f228ac01380cf030e063ca37948aa91b022c0468fe91e5e081476a548b880228d2a44c537290f2534a42c8250f0d520e4a0894c9fd7253448e86d09e63022c047808d1dae3fac1028f30a903488c3ff547f812202342bb86750c8551f6048808f266151ee045808d1db73ba476d54719ed6080c7854ee9a8e23d1c1018ee8a8f30f1c4e34edb9db63fbaa3bc66b0d554ac6324862e94ef406c82882011e15288ea3b8a22948b033c9584a43948a17c45214a4d949a17c453b547787f20f1c1e58a069447009c067818728ee063c1fc93e7146a0f045115477811602340dd81bf043151d62b593b4a8e74ecc2c4523d8f7648f276dcf35040a3b6aa38c1ff04023af2776c2031dd928ae01380cf030e063c5158a3f28df1f7430787f494570f1c515546d867e0a2c166546ba3c205baa34c33928b1519e0c0856f0b32129c2ee54658e9e24c44b99442a8c70b644b0922907b50a4614882930f71518689385eb0c8e517e47b945d92161a62a2dc0870646210aa2cc28305994fa69f483fb014d4a6e28b843d09264a6c26954578d421a22a2ac51b087a1ba424954538dd21242a28c115107d513e9fd84eca89b022428c8912a8970cc4117921e81d303a40798e72a89309f414e5447834205d287dc68f0cb9416e87d868f0d2a416a87dd0fb0d264162a22c23b07da07caa21c7cd0ffd5106083943f846a0382a1ec107287708dc0705439866e0c2ca1bc28505dd50d60179417225e0572a19c101009e47b24b7c96f12a150ae035942aa8631adc36a542f89e613c475f4959904a25629b9d373091550b676381a11d5d25564aa862ea85701bc2ec54298a66202aa13c10901f63b12a12c8ab1109491e38682d2812f491c04b54239222259a0a0c04702815086047834101c1507e39e917ca83b044408a8eb0907f018c41f541b80b600caa0cc27f05fe490aa0bc6c5282b1fa43dc5413819a032c404877ca8230c8c13f82fb05b9503e11c8121031d0d9611d83ed068210821afc36501960d7a84cc2d90e924262a06c61f0d5546163a591849f5f0e747d7540b8d6a1b4aa04c5690bca162aa03c74b0ffd25d62b48974a80b1934a01d23b28031a649ffc91112f125d62f2923b0b16238c4ba53fd8812469a9fdc5770c79059608d81f282bf059400d815ea7f31d243ff53f788e216829fac571236d4fce2b88598a7e30d0c8c146018c024f929f7c7af0fe94fb636893eb923624b23c5c94d104a1e2a9f4c0ff01514f9e3ee87f4a7cb15c42cd536189ba4d829f1c45924f349e427d53e18c9a48ec2178698a7bf1eec49853dd88e2167a9edc8ad12321b443d28588a7b318442cd53d78ae2167a9eac7eb0bc14f4e1b993baa7a31fac1dc53cf88ee4f362b7859ca79711dc2d053c9929a24bc39853c78ade166a9e2c37307294f0e4948886a783254c3f946a984d21aa29dfc6110b314ef623e86e0a7771fac0c083b8a773191431e53b78bc61a9a9dac58b2767239c4b353b18b16239c4ad87f287bf101c1ef53af89ba18ea9d6c86512cd4eae3f581810c1a176a9d4c4550b314e9e3f581810c06176a9d2c1ed0c794e8e3e287f2a7431154368539f8d821afc019539d8ae218ea9cdc7af0c7547fe1ac91fe84c7098c356426b8ece0382131c26b04c603829ccc3490ef54e5e09e820aa72b1ebc11d880ea727184435344a3894616629c8d22910bd48f691e87f2a7170224043938aa71f095c104538d8a4e158c070538b8d6e1cc29c4c52f0ef54e1e2b58632a70b0194462921b23b6487c00582bca707022c07d80e0a703006c155537f8dde249c4a3537d80aa029a9bdc3d70821407627484ed0886142a7cacf95044a4dea7cacf951f1608b480e4f958456089c1178f94a6530424994537b8452089c7e752a1891a4a8403b51318a6208c42e491310c6e09ac341495d80c616c44ae917702ed4de61028096a6ef1b0c39d5375807a12349b9d2a124c14dc602580a6a6df0cf43c885290ef54db609092d2a6d708e409081f2a26318dc8985369873a05ba9b3c61f0d5d0dd6093837503e54d9611583a302dd4d8e36f8485097a166a9b0c5770cc218ea9afc187031e17040e9535d823608c410781f2a6b707cc0fb81290c75223e17d827f111d477604280650662089c8ee5219a43247429acc23304ed4b5e30286a69e4b1b2c96b47098e061c243dc41a98d9a1ee20cacf25032a06a47ed4f259e4a) (q (ReplayFast.packedGroup 6 0x56d63d28632ab6707b431f40a9ab6602a405680cd278613a2ad9c01f00a24f5c27555b18a761a5aad7c7f710ce08229e1c1ed2af54e2e18393c3271556b61bd83b6ab5704e47ff55a98bfe1662ad3c60d0bb1569619c82d080eb01d4000800d26e5550e19c80fd2a85085e07d8216ab470a0c16755a1833e2612950d2a1057d56560778814a58b10e401e839f2b2a20a445e91ef091a030416051df873e067c0888039258a05bc05e80b10582477c93052c5807221448ba91db105e0b0405992c4ab3f4784930559d8f6e0eeaacdc18d262a074aaccc0ff0155565e29783430e6e1dea40ad2a1102956560cf8078ab2709f415d55918a6a090c4048686a9bf0a04a6f558f8cea4feaac6c05702c5562e1e683cb15b5552e22c9430a8e351c480d4eedaa963bb47fb55899e363a540cb8e84ab0f1f4c3e487cf1cad06ae0d58e76ab0b040c1b14097806e025a8ddc5c9237518de0948636ab071a542a2537184fa0cc415d40f981f24dc2ac0c04d023206e40ae4b6196c22d9422c8b62aaff0c2c36f957d850a0abaabdc5710c7955e611e8164aaef03ac28a8098aaeb1ee422395738d8e00ca89ac7c5226a1ff2267c43b09e2133a8c4c28b231155c6198839b23ed025e072809724c155be0d680ed24c14d5e2139357084155b629686390d0d55ae36484db0e7555a65a18b5305362d12ab3c10704de0fec1ae5565812201ac1d983ab23661ee42288032aac708fc214477985060b4a3bbc77701be1de2ab0c7ad0f6646ccaafc3390599494e92981e4aabb01540524a659d0a067c7944a4f8bd217b42f78df69043021403385a50452208498d4a4994ca293c2f58a4894cb17c42f38a64aab70da48a355038dd2540aaacc8ad12161a72a84c27d2a11508ea11869caaaf1a7c3138682aaab18e40fa555387ca460aaa8c21f01e620faa2dd2431106516aaa7c39706c955362c087b8aa9708140ff8ede9ce701ac03785d901b203549f28e730d0d552630a826eaa8f08b4aa2c5b102e1550e18d835caa831fac1df421181aa008410883e703e554fe3d9859eaa7b0e8c49d553b8cae54e64838852aa6f0b64895553587ea07d2a99c28123a9336e1958cdaa8cf1faca3355318022124aa89c7e52a25097e12f8072aa5f230c90d9175243e00240b8552d8f661eb42ee552b8d761b82a94c8cb10e1549e198928e9dd700342494edd9dba3fcc1018eea9dbb08140ff8edcaa4b1f143fe551989ba1cea051c0a30a15514620388e89cf70894a284e738fc63ab2738ce711cf639bc1008e789ce339c473982031d3539c610281ff1ce1276e06a80c7032209dc4ed45ad8b5a5464a91c6231309547e311950eaa3316b406a80c70042005c0c8827713b65464a90861702c154661e289c4a8bb22b4a2e52a1802600149504ea1825a091c0e449db80d601a4a8c49cf905222f424545ad8b5a547ca1545adaa3e16b24e5c5690b1116b6a918ea100de01ac7f191090a6e01bc03489d913a616b426487230e421c6c22a89e913b6277c29d86b513961b44238891f292a273aa91cea10a6e01bc035806913b2547c2ec89d30bca273c264872308e227a429d89caaa431f7ca88537588724dd2933d26706ad461606c80d500de01ac34495210d0d3ab6037806b0ade1772755c06f00d601a47568e970b523aaa842c40921093a8675087f50fb21f6c3e1872313ee27a48c289deaa4315dc2ee551f81b203543fa93e70fb21a22a8ec1a31d0d546678d9519034a546e0cd8e76aa3301ac78d80692a2f3a1c0cb8e7a9e3706b40d3819f1e355456161884f02ed26be1dd837b084d26064d78980aa2701b4035841706f60efa750c6230982035406382771d422612a88c06d00d60dcc1dd550f930a0f244e04ea180d601a4a878e9303363a82a87c1ad033e3e7aa86c3f7055d542e09c9408a4ff20bc461927f0915542619291d4a58f067c9634815902a0af2a83c2f707e60bc2a82c27d2a070ccc15e55018a8253fe90888daa9fb007c012802b006244bc2ce54fb8d861d0aa7cc70128b153de55583cb153953d622184e4a9e71f9440646378c6e46f2a78d1b3059553be1fa80a4a9db18a40f254eb844a04540bb54e9845604440cb9368a9cf15e4a72c4510f71538e0db8188a9c318e42ef54df86560b0aa6ec1250b9a063aa6dc22b02ed53661e48bf6a9af14bc399845109cd128e33585fd0d4e15bc25185d6a9ab2534497872ca9a7228c47d862e91f324bc47c4ae3a03a141a506ca0d15c62a9409c8b9c95c704d409e8b08941b2b8c5bc81371a2d26064c08997027a26324d7ca0d135604e44d74a0d826e04d450654d180da0b3401480e08ec71d8ca67c7e1101553363e387f2a99715bca64c7eb0f71531e30b91b6a98b1adc36854c3846a50829f8c6bd261e4fc439d54c189ba1422a5fc8d5123d52f63f585d6a7db4fb439654bb8c9218b2a5cc747296f1ae439654b5835a06cc34e54b388d211ec01954b1841a467c2c654af8c2a4f92a56c05501594c86048808f26414d2e9a58076a9571f5435c9146a3731f848dc54a98d6a1ef48a354a78c461fd2a52cfcf073e4212a51c43d23d1528629d927ca93f508c34c549d8c164f9aa4dc61d0fe9526630393e6a60f4c1c4ab54978122022ca3d549591ce1622a49c6452449523e30c859aa91b1d143ff547b8aa2141a732ced928f6) (ReplayFast.packedGroup 6 0x15a4b1b8cbe9ba7132c38f96ae89f31c7c27c4cd799ca594466e4c9f929a24bcb2844f989f20fcc64f4ca783aa18f264fc3cb193e329c04a8f4f03aa18f42278cd1ad76139a653c7bf129a24bc2658ca72ca25af46eb87171ba5329eb5e8dd8993f1efc4a6892f0996327cb5c8cd719aa594438b8cd0993f253449784cb194e3294b288717193d5afe2f385f11c1d5af614d8a7889f31c7c27c56a98062007cb5456bb81be5ad606696b4aca31ae43a7872cabef1adc7f544f989f2132cb2886b70f7e252c48d95f72d3b116436855f79a1e343438b969c89f30fcc27c95f72d73116435b87bf1fd55ade48d86d0abef132c3df8d0f0e325a7227cc7bf0996351c6838c89012a1fdc4b3886711aa13e429b96b703aa4fecafb8d22ad6f4e3c1048d37048e1ab299fc3f516e50da66508d6705360da499f56b586ba5a4ab59c7f7012a219c10656b1a27a0c1ab57c7bf1916350c68596ad88b25aae04a9278ad53114422182ab0dc156be6458d0b012a56bab22d6452cee3472b22c3cb2c895a9e4da874f0e323462b3ac3cb2ce95a961e08d92ad47533467956a18a461a9ab4fcbed07963192b4ecd071a121d3c4da569b8a6e1a9ab4cc3cb2b915a5e1e08d689ea30f1c6744f3f9e7e3d441008ecaad2b07549fd56938a4614bc3ca56918e263422b47c57f03e218f2b46c52309cd5a2e14b86d6ad13105c3f2880ead0f1c8c702545d8c9a5174a0456858aba1a9ab41d3b30b1d5a0609e93b499eb33d46a8567f8c9a527ab3ed5d51aa159ee224852b09cd59e66a295d31a9d59de1e08d7aaceb0f045c6567387823632b38c745136959be3e79226a9ab2dfc69982570c92527a53cc6b714ab45bc3694a1f86921e524dac6b729a923d6042808314f2287c4da8a5511ea4e1a27ec4fd0a4616642b9857109d959b66e18bbf03b638cab35c7e30f7159a612b906a8147130405156678c321662b32c647293d598e3e78653244d598627685230a1556e6048803302b656e2b2fc3c9166d597606e8428acb71e844004aa984ae2aa2960c0910b32166c22192c0acb30f2c72641f583ea037427656578f761ef46a2519ba6ba1aaa548d19b02364f7250eca911439466e238919aacab1eec3e08a20a33746dc2cf861902b50f868cd83e0aca753346a656518e463512b27c01f056159361e48b40ac7f0094b1f564b84d20f2459d56498302569ab23c7d108121ffab22c3c719d5590e1e38cec84c309840705641ac665722b1fc0d909d958f622884ecac67105cb19563b84d20f345725639a3fe1e52b1bc7dd0bad58ce3f28812ab6b16349e4c8e7123d1e6e29783432c651cc69e487990f361cc447c8632a79325849e491992b6958d63f08710ac670bdc01884ecac6315ec01951c38e96470ab17c239024207d267ac40919e9237e89388df2811465e2a886a69783178c2eb4bab97562f048cb8bbeac5b396c8a48e32ac57539c27656298d6a556ab13d3ad0419589635a8feaac474ecc2c65149a292584ab10c7cd0e961ff2b0fc10b06c5587620a83b8ac370f04606561987823042b0bc331258d38f63a4874f1c79585609e81391559584e2b594baa32f15aca5d85f1232d58468b287b8ac1f15ec3dc560d8fb24d12b05c4bd0d4d518608c83ba9a5734d45c08d2b28c2354a8cbc7c5232d35de1e08d76ac1303dc9405607879631ea8cbd1970fe524268cc8908a8c3095ca3056058aae407247ac8f5272d566eacd81d0aaff55fc1e59603878228ca974d2e90869580620383da9b67101c6d954038c9a179420382572805256e473895b274555662f2813d04ae5564a0455ff8aa2187435355fda67a0732afdc4bd0a1557e62a8850aabef179caea55f5879657ce1e08d98abe30f2c1e08da2abdf0f2c72d55ed925e25dc3ff4cf1878e33c2af5c4812bd30a9c3704a9187962a42af3c3cb152d57963dd87bf1a39578e3a59442abc308c413755df84620382aeec4730dc1576e12b9422abb30f2c6fe55d787963812aeac93112a64e8aae9c7bd20e95746145833f05ed573e25687110e4957363ec880eab97353cae4c3c719e92c0e2f58b02ab8f095c10355c58aaa570e23a850aab830f2c5d155bf925e52e287bcae7078e2b6283ac6b72791416e1e58bbe9e9f1efc09e90749e97178c7a5868f0d2a416c2c38f4e9e973d2c87b869120ad56f62f885e51a5155fe510956d878e2812a80c3c719f13e0611882749e97161c7c086911e954d8e0789500a6bf016c9b1527f84824d7a43ec22710f9208628e88209dff03c493f4ef19dfe3bc29d5c5772755512e032944aa1f7144c87d54ed8c06519a4aec22d12b94dee196937aa69308ac9a4526d864a49b24b8c0f112e14d660839358a9b308a4a765457879a5362a24c03b2891514e28f9452a8830ceca205379846e515a92bc10b24ad00fe01f9378a6d308ac9b442db865a0b6a4b4c0f512d1259628b8964918308bc460495f865e257aab0c05b2afd133e28784ceaaab08f4ab65553847a5552739d48b1ce5538e11994e289471f8c25140e981de03a2923c347248d4b8e12192e2a7d303fc9f45329846e4ca24abc06312ad24de07289368c6f08f431b538b8dea55828a1c3412aa5294e19f914293f356f4041808714aa27e49c58a52ab7b27e414d8a52ab7713a427385712b73110c2cf4271837e09c2adbc6e91029)))) (q (q (ReplayFast.packedGroup 6 0x25844719199173a28342658bb49743007c10b4b9989d22e4e1f996ba86d3132c5c98b990d9e1efc26583f32d7226d4642871906d12e4e3df82d709962e4c4a5896111c6466438f8a0d83fa34bc6a3856b2c2618b469b86530aae348c35385e30c1228342c54b9dad525aec2764b9389d6113c3df917d099625844948b930e3e1efc4b089291a5e351c2b5914d2ca2194c6a08d230fce2f04aea4b939a1e341cb2896909717246ca0549f98fb25734b06880b09ce535c227863d07d61ee2496c55d26cd13e64a6894b123a46441c587a70da50da61b4874f1a1213e46a043699a1e13e46a342d78e3e0b5c49683692d120fcc6bb8b5d0e8a5a241e084cb192227e46b94b8783de106c31e8b5f8f5e203a4fcc6b705361cb49f59008925b2f9c1b4c71f06d1225e1e58b8c87cf249c376436985ae0fd4b4483f306d20f9c5c58b7c87cf2d743a283f52d12132c1f388970d6e1cb4496891b16f60f045af489787822e1a1f3cb790f7e132c4da436985ae0da41f989f909962e4cb448b9d2be257341f3958f0fb204f43b193b705360f046c28d9d0d6a37ec44b88e7281257fc6c84b9dad122eea5c9cb5d0e8a5a243df89b516cb0f046034b63936a57d25aec81110161ebc1f3863c93f35a246a487bf0ec6132c4fc87ef0fb2202c3a28a5b936a2eda4fcd6890ec622542ab86a70bc65a243b187bf1262254c5fb83c72d4522563df893112a62fdc1e38cef19e617c4a6642d7912a0b5c4fc83f516e61c74ae049f985ae22541f984cb267e27e41fa8ba516c62e845ce829b0d6e1c5c3698c8b173d27e644a82d7267e0f2c1fa8ba285af1c7c44a836905ae57fc1a8cbe7079630fa16bc89507e6132c9f182d706a230ec3e089f9129a2474497965116f62e4a4fcccad136a1d3c5b243519a362d7468b42d789960fcc1b4889527c63444aeb87c105ae0d441e596bd1bf90d462f18cad196232d465589b50bd61d3c6549473195d0b5e27787832bae34643e089f912ce24441e58dfd14b637dc83a89b504ae1a6416b8753284619443fd928106a24ba268cc3cb1969344668d8d171a2a3474af289b50e9e3464aea85e30bd63444a39c57719a54f8e68f83cb0e46382244ac71f1129416e12d94229ea31fa41dd4dd981b609ba6e9c7bf28e5365e3df8dd912cd22566cb88951ba60fd43918bbe9917245c494965098fb0444aa84b7b85364022578c71916f522561b483f31916374c1e58c7d17764edc14d88950aae1a9c1e483c115e2188482d4895827a1efc7a8889507160f043d38d911bf6252c3ee88e32812361244ac7bf11294ede1e08c9698fb31f42ab86a70792416c3108ac4a0b7187c59d4c7d827a1efc7a887df07921fd45628c6118fa178c3078257293e19346244f518f7e390c12b894b0fee238c4339409040e5a547114f4f8aee37fe3f581810bb537ee1c587a90fea178c2c593c90da5376647395aa9ba70fcc1b48c8b1b2e374a6eac5570d59374e2658dd30f7e253449796bd19af1c8c38c8cd69ba71efc265894d125e31c4b288c6f0e2e31a26cbc3690796322a6b3c557276d322e6458bf29a93572469cc7231a9d342e2ab86a699a71f9c24e85d69917132c5f78b99176b1efc4da871917f21d3c3918d4a97331efc4da87190f7e252c4778b99176a155c35385e32baa594a5dacd3f0e9e34e25ccc7bf129623bc2f896530f7e2dc62f895d496cf178caea409b81365712469c257271e0bf421a458f8fb2202a1b4c3f306d22d842c7968911a635dc3e0968909960f2c5b387c1136a1d1440587d92ced2d9e3b184cb1bf62e646fe48d387e60da45b0858f2d12132c68d8d1719d61ef41e38b671a39163e1b483f52d12163c4698b7117170f045c54b7189965a241fa83cb0ec62dc4b5c83c117052dc63df8bb517322ee2469c7bf07ea2dc45be8b7908b257da2c7c3692d120fcc2c788d3191532de27d94bf0da9322e2658bbb19160f0464b8c9f812a334a645c3c11acd2eee1e08d9691a70fcc1b4858f2d12132c1e588d2972b2474a6248d38f7e234cb5c89b50e8a202c3ec969691a70f043918d988b1f1d8c265858f1a16322c6a18d4908b2025435a84fb2d6e234a2c7d6890996163c3df8763172a5ae45dbcd411a8a2e6635c894d0fb224bc40587450e592e566868d0716cf1f64b38880a8b1f3d44b5c8cf086d30da42c78d1b07965a1a2c7c3f30b1e2d86b548cd08b1f0da41f9858e8e27014c056458f8996163c5b087c10e261f04265894d125e59445b396bd1bfa2e4e38b8dfa96cf32d45b2c717195d2d8668f8d171a3a2d763de89b50e9e1c5c68c458f8796163a389ccb72d7a37fa2c7c7bb1a3e5a9c68b436987ea0fcc1b4858f0e262e545b38b5d176e1c7482d4b5d8536116436b471387e60fd41b4858f0f7e132c5ae87130e3a0f2c5e28c9f17792d761f983f506d2163c1e58b5d0f7e253449784cb16c213e45dd8bb92ca21c5c5da4b61929a24bc2658b971732594438b8b9296bb1efc5b28b612bed163e3df84cb17022d745be858f0e26327c5bd458f96fa132c5b88b7909f311643df8967129641d446a891b09f60bfcaa543698e3e0fcc27c8dd3079604f43df967b0996163c1b4809519a61c8c7264cd38f7e4f8a1b4cdd51bba0da41bd87df2d76139c650c44f29c9163e3df8ca119a6338422c896711ce163c2c685e30ace) (q (ReplayFast.packedGroup 6 0x24bc26585370a4613b42289417299631acaed8bad224e2ea2548c3f315212d0632986491c252a463e081f5015245f42658b9d1c5a394471c8bb90c92095c4988961293e25cc8cc85e327fa52ec8938d990ace52f470c41f5815207d42758443089e007c01780312c7e0acc1fa8a9083eb0f2c3dd80a90566132c1b481f507e62e744b0919916ba34bc69b9127263e348a0fac3f307ea0acc1e580a906d245f42658b9d16ce574c16a8b4116f215cc0fa84ed1743037cb2e4b7985662de42f191b696f31eecaea95009683132c15983cb01520da48be8b9d16ce574c16a86b7168215cc0fa84ed08265ad25a0c7bb1296246c2658b410bc64e842cc4b418f76252c47794cd168234fc6a683cd1a561fa457486030bad2d9e3dd8961233234bc6a38b791a6e1924a5d912719e2095c2b38d230fd62f04a4f4b6185362f4a1b4c3f507e60da25aec9b50e8a5aec20c4b4188e21eec5b3859883eb1edc2b9857503ea0fba548d6672b710f8e276880f07c6539a1b4c3690d5a2e8446ac0dd190d02a615980a90ae24f0c548863c89f71f143e38dda815302a4104c3f316c102a615993c30ae218f454882b327860fcc2b8968f0c7a07bc27d82090f8202a45db48d384b62aaa054c2b30ae24f0cb47863d03de009446a86b707e613ec10484cb11a6333c6e8829b012a32dc22a80a90b32167c30c82731666056c12782d71dc1234e3e085710c7a07545a08967126226d4ae9968910ca22bc3a2881107fe234c1e08c9891ab0acc9e183f30ae25a3c31e81ef09f608243e084cb19aa23545ae85570d4e1854b2f4b5da7862ee43e085710c7a075471c896712c2095c43289292b8e04b409a859b190a178ca4f864d1ca21d8c5ae8e4b0e8a52da46acbb903aa00946eb8cad1c7108260ea84cb2cae32346a28caf04121adc2ab86ad11aa1a9a104cb7f1a8a595c69e894b12ce59e412b891b10ca081c104812d05fe167c22a9430995f2dfc0ea80251a1a34f4656c09512ce21949c74af18fce1ee246ac61504de041c07d87950a161d1422a93ec89f70f2c27d420b92ce025443288d5041513ee27d82b32786132c57887bb12c224a4b2883c717025a245b644fb87e60acc9e185710c7a07bcb4783d109f62a462388a910aa6167c644c0510a1513ee3dd81d50f06132c012894b12ce23bc48d886511aa13ec9c795c7191204b44da95d30b36167cadd832f0bc6115428694cd2baa50c43ab94252831009664384e70062009400f95b90c2a4b02643c0cd0a461ab4aa486a689f7321c6828095041713ec1058455025a167a644cd07012a322264fc5e308352d063e08967122221944a5891b04ae571c09681350b36167c2f184550d322d043268c85071250c2642cb370c0638625a0c619168131ae72496511c7d106e09693e485af15c402d80570b3d0ace159841b1a360b5c63583f32d7613b42278451190931ae159841b18d63812642cb7b1aed2e663a7965123ae510a20dc72308352dee1bd87df0f71106e16b8c851732106c63587c1056625341f9891d16f632d2635c3cb08352eae1bd83ee97330accaec841b97ce0ace38f872305ae0acc3b196890836572c3df96591732394c6d18e330d6a1f542b5955a97330acc20d96892d312d8e7218e23224e38ca20dc2d718d6106a48fd495123d296e2b588958ad2383220dc71f05665a243b184cb08361f644058745112a1efc4da87bf12c224a439683c10d72365244ac7d910161d143f787630f7e132c52d441b912a0b5c1598b9907e65aecb4487bf099610643a28b62883313b4221963f0122204420c841b01c2156c3ca80fd0a15225615996890ec622521b7c29b0dad0ace39182b306de2eac16b8369193e353c5df964b0d59327e16b836907962df4b1d86ac97570dbc15982d709960fd45d58bb0992f581c5f94c8b88b2374a1b7c72306dd32161f98b9c86df0b5c1b78c6b86d20fcc64243698a460da25dbcb6b2d7a2ee25d0c4ed174240725cac3cd15d10dbe38f836e96e31d3c3e687fc941b15ac6e948f588b24f6a46fc459172a23942c4436f87e60acc16b84cb11be0dbc47a87bf079625848cc961307ea2eca47ac4cb0f7e0f2c66496bd19150dbe47a836f07ea2dda47ac7bf1a5a2dc469948df91be0f2c1fa8bc491bf0fd45c0436f8f7e4522159c71f05650da62ab84e8856707f41b484cb05ae23d41f98a0d176e5aec27684e9006200bc00f82b302c6154cb5d84ed0886113c21b813d22fa132c6428c6b11be1efc14d894b1eae3d547a98f5b2322238c289806708b60e2c3d4836f06da162c40b85a5117e4c6a46fc13d198a332c46f83c1197e325c30594bc990b5aec65784e8976f04f43df84cb079633847268e33193e15ac4a5962d1bba238c7218d670b1528363df84cb1a623544b57856b12c24664b09862d1a76194c2ab92d71a4d0da61f982d7173a2edc5cc83f306d20b5c6428a0d195932be35696bb09da2e84b024cad8f7e32b44b089292d7a132c66b4cad89961c8c645c7bf1c7245247164c85976e2e641f98369027a0b5c6458c85141b5aec5064c8b8f7e29e414d872319c932163df917d099639447178e3b2d7615ac46f84ed1296386c22788e30fba2f042c54bbb81f602925dbc3cb06d12e6616b8b98976b04dc5744a0d8aae13b4b028ba10d590da616b836917320fcc3df84cb1296) (ReplayFast.packedGroup 6 0x2f841e28ab0aa03047408f87b89b0f1f146c354e7846e1a22130c26704c15396b0c8bf8a9ab0a0443e54bf880e578aa5ec06b01aa109c1da54b78afe18f2710c7c71c412a466578a9117ed32be1e58caea92b15f4273548f8bde2c3a80ece07167e17a471244d58a0e407426a916a995332a42f385f5159d32a665485ef159951ce2b593b6a8bb32d466085e915a94cde46e85428baf177499b85d6a8b74a0c2644c878fde0f3464354238f9a387aa0cc0cb019210a2a0ad64d1aa5500614d8bdca7db1adc39653eb8c3e4ab29d2c66527494f8e30292aca787580c51053b79a1225829c7c7cf11c21ff26c3c7cf0fa2361a99fc0cd0d154b5e31087f4a5831f7ca4d52b18812488caf1528992e61ffa906c61d22bd475e13491bf8aa24aca8d8c56b0ada37a253cc74714f144ee2ac854901c123e647c913a9bc717ac6f1514982a2523a8a0c3c91665449e3f387b921ef1b14ab9487788e221da874c49d0c8a592270ac5e71c2941d65bc80328837115420d505b88d6167a470c8e10b6d1ea63d4862e9eb704b47ad4bad8bd617c46544af395e62eb27adc4550b413d5e2ff93c69eab0f1c6014f53878e2ffa770c3cb2a0139466a983c11b4d392e3f591b09c8f1d2453c4e3d8af2505a71dc3cb2c853436b4b8d0c9c5f59cc6994a798f7a24c44b08a79127e24a43c482fb1a9d386e191945a911b03dc3c28329111938662f8923c9bf71fcc8a09008962b17d42f38b149bb7464c4a84dcf85362f7a6d1c0c31206195a4aac7cf0ada194c4aa88009a0b38f46828e469b3b50044004d9180ae4aea6c2c53b284535de0a88d758c36166a6b9c3c91651359eaf68d4e9aa30f241e08ab29a9f1adc39748238e9e208a6a6c7cd244d352644589209a8f188c8af460188e218026a2c67d093217626a1c52d0d05151e2a392889a8323e43964d3b8062160269cc58d2792531269bc7bd2d7934c622684a09a5f1ef453c48b1904a22c2696c7450c8a163a695c57922a1349e1e28c049a231efc6884d238fc2203268dc5792cd5346626591be9a2f0d4ca414d118be6416a687c5790f7134268cc862e928b24444a24d078e8a163a682c7471c8133d61a98bd499e711cc2814cf1926225cc3fe4cef926225cc40149598a5a139a20cc41912b2533266bc645101d332e2b5862e998b0604aa04cbf8f42374a65bc6bb282932c62b592b0995f0f1c5f04cad8f961f1c6ba4c9fa3ca454a646ce2b0ad637da643caf321ed3216296868898d70d4c3c54bd380d201ac0e842e980460a5417480e0978301ac03481ce976f1ae43a3872e975b2b9c1e28cf6973b15bcb354b7d819a1a0a5b1cb6321d21a548294b638d221a3c8274b55a0a2439c34990ec95e70f2c1e083c915e52cf61e58a918782303a50ed6610a1127e63db87af082e0ee24dac7492a4923562b795a88c27018c906460182a213ae30c85a08837159c2cc44198e961e1a1f4c3cb2d490f8e3a4872d0f3e1ffa1b4c5e528b90ace29d878a84170d4c3c442098fc255d20f7c42f244d02a602880a4804b0acc0128369015207bc69c80a9041207bc01284e90a5e34ec69884eb08a20acc10596411aa1082e3dd84cb0f8a19243fc8961244e466467a912706f6532c6934209804a02a415984cb136a1c7c0f78d311a76595c4b09199224e4c7c69341ef8e3e02a41598025136a1f040f787632d1208241e58e231c6639347298da30ada1f5cb1442098fc64d141f141ef81520acc01289b507ea57bc3e0917d09960f2c7198bbf1c86192412b949f078225842f18da323322d8c2b794bc804b0acc10480250c265a12012c2b3041215c431e81ef2d1e4f0c054809111aa00942ab86ad0d4e28741f4861504de032c07d81070a161e5423f820b15221e02105c6f72ae90826159841b07e615c420c89f90c7a07549e180a9099608241058b7d1a76350c12b87bd2b5d082e3e085710c7a0754105860116a9106620d8419056518063e08b3d12ce2194ae38c9f0f82259c43282572b8e527c09681350c9a4f94300861b16352cf63e08b3d17274eb4ae34b3d825a04d49f2861b1679106e15985710c7a07549e180a91726353c5be8d3b08365a24ae4441b8f76259cb3e88650bc6106cae34b938f8202a415993c30ae218f40ea83cb177e390c4b388652b8e04b409a93e50c322cea105cdcf1762082c6654a91ad1257c4ae549b5ac7e0fd45c984ed006200bc00f844f088656e430d859881531c8c05444198ae2531a0fac29b17a902a615980a906d20fcc05481f52d7613a20fac1f50152132c20c8d331a7a2a441f98b9d2cae35144b089b523321d14893880b0fc634a2548c3f303ea106469e80a907ea34cc6a9864922fa132c5ce965729aa24c44b085e312e646649fe91270c5a33dc69485672979106605481f515220fd41f98b9d09965a24af987c1136a24c43a288af08322044b4983ff069a2edcb5e8ccf04ae10d2548c3f515212de63f48b5d8d8e1ee2548c2b303ea02a454883f30f82132c4da874516ba15cc27680df019a152c1ae879496bb132c3e089b50e8a25848cc894b123624c448586b716ba4e8426585990b3e59ccb52912716f2178c29b852309da00bc00f815b0c061a5c3248e2896bb132c3e089b50e8a252c48d86b727420dec2cc859f0bc62d745bcc50b0f2a2d9e02880fd01492d764b09199129a))) (q (ReplayFast.packedGroup 6 0x8400b8bd302b639cc4cb436d80be04fc3d7836d13b217dc2f585e3149245b44cd436d93b2017c09f85f70be21fac1e38a2d2346264209fca2113b2017c2f1806b00d204fc13c971714de17b40e889a2827f017c3d7972f022f178c4ec8a870bda45b44d1405faada28dc2d68a212e3e5cccab68a370b5a59543e1805f2d2e29742b485b5126223aa02fd56d146e5ccc54080d90b46035434485ad13b2031c036805f022e18644d1827704b640da08bd733146e16b4ab680d90b460354344805f022e01b40358a97144227640348a5d2e3604fc1ff83b4827f50147508974822f2a5c06b80d500da28cc214908480bf5ccc51b85ad2ada2a5c510965513b25a5c52e96030ad225fc3e1805f072e1fa454684890dd21b9c3fe938f12e625e445689491222502408b836d0d3204fc9835697aada28dcb998a810c3255b451b85ad14420f244d14a8181b2168c06a86890b5a2a5c4ec87af018e01bc036806b2e3a44248448fe314ba2a044bc89112dc226ec8b689a304ee5a5ab99d56d146e16b4b974a37aada276451b972f0fb21f7c3ee97152e630f04508572f944229bcb8bc7eb2c0528deab689d90b4628dc51097172e3f1f94b014a3793b219343ec87df144a0f0451b556d87965cbc4ec956d0fd61f94b8f8a10ae5f01b403583cb078e28143f283b5144a0ffc4b7572d881228bab95c51f04fa48b2b94c1db2489045e08b81110b155c9e1b583dcae4b18649f25723833e2632b90c6e922695c7e3268a24ae3b15a4037806d00d601a48448fe322122a044b98979115a24442c4869708aa14dc264571b93b25c5c06c80d50d1229bc5438a5d0042005c4d181610c4a04e47c24a818f8620043fe83a30dd228cc3f48a8c94c72764540864d0c92298ab8cc9a70c9a266a7d3c06f00da01ac7e88fa70dd23f22b8bca970c9a29bab8aca2f0c9a28da7d8c39d07363ec2b89c163039d5c2630c9708ae2301b403587b50f5a0eeab87c0d701aa01b4035837307e20ed41dd87e5084d5c362d89372ae1754fc370570988ee4fca543c5a3149229742f28a86ae0f0a44a8357058e1a57cab81d50d0561207e13e881f26e13bfe2888efea6f7089c9bd526d873e49b23cdc7370f3500fe073803eacaf1f04b2b54e38232538ab80c7df25ad50d60189434a3f30cd48fc51fb80c647ea12fc0ed04bd54be031952eadff161c230522d8dd248b4a81537383323bfc8ba89430022000c9b94e7b810a39eab41c7bf2d055bf63de8930adf7093c8cf56f98fb2202c1a495ccadef12743bd56f58fc21dd440656f38c1251dab78c1572dd55bbe3ec92d6addb042491956eb8c2a166ab74c55d0f295b9e1a9843484d71d94135519f8ad604dc2c5919f235d5b9619e943cadc7199435656e184ae1a62b6fc60d039d25be4b793a2a34f19248d356dd8e7a294c38856db8116024428456d9811a024432056d783060eeab6ad5f52c512bce3f58af2ada70f2c51456d182f20eea6ffc1811bfe1edc9e856cf8f5e1ec409556cd90b24804a75557fac1a55faad7cefb0c81321ead790b108664142579cc8715e55b2e4578434ad931fac2ee56c78f6a1eb41dc56c5876e05f421354238f8a508ab61c70b0f715b0632286aa95d7101c57556bd8486109ab5dd207039157b61bf91bcab0f2d04af68e2aaae708d410c4d0f8fd6343a710d5871c41515ea2b83cb2ae55ae60a882690c2a1aac10c86370b355ade15596b58506392ab57c373282d5a2616c83deac1f1d84b528794a1170b6418150738cc24fea838c46f0ae6167a782c75b0e793bde3d188009de31f9cb0743019de2422c77b830120e13bee04896889de73bcc8478f0505fe41da779cef305f60c0477d4ef39de60bf483956a9880e0f72b53d5f5299152de06280d106b933e62008cf883d707aca5b54c98aee5322b49c0df2d255a9619b833d0e795a8e19b82eead330b641ed569784b641aab4ac2390311492606d9248ad2703341ae5691850a0bd2532ca65034e065c74a568f847646f29c0c02d27015a262218032ad0f1ca416e567d889e1392b3cc3bb076e08fc0c44d2bacc258a4695533f81924cfaaf2c7c12bc9508eac39422acef060472593d12ce70d141664c85990a1902b38c3490f01599e6e384011b4d59861b994c8acbf0f5c55a565d879a2b2a964c19f25910ef61de83b4a3630f1c6084895a36222546f7565983ce18f263ec0890a3631f2b29c7e92bea1ee2b28cdb90c9a36d2b26c9290e5d30866088401184149ae204926aac9749fc0e4564387962f9ab20d0b120f60bec84b563f880e36bab1dc3bb2c6f04943dc5465880e5192b16d5f5076d58a63f5960eac331d043b082eeac270ddc1bc8032abeb0df4afa560d80da035ca5e5607848207422e3c5c70b7a1ee2b02c0cb019a1e02afac37f006557ce1a382ccabe31ff440187cd080e3702af7c3cb17d157b63268e0cabb30f2c5f14a8b82f20ed2540ca8b1502191c53955d794c2179453955d397f20f2c64155cb8fd615ec1bf87b8ab93300c3248c04ab8b06041da55c18f6e0edaa0ad415172b0f2c5ca55b98be2355aad7c42d085e411aad5c40115fd56a61e48bf8a0934124216843320a54126859842f209101d60338074a8af515c5645573a8ae2ac2aadcc0f078a2b22aa5c3cd078e2acaaa4c409080e357aaa0c40707b648544014be19aa2) (q (ReplayFast.packedGroup 6 0x622afbc7bd2bed5d162b8859b2e871904abc863aae834f6c9e0573f80a202b2b9ec47d0b315b56b6a8032adcb14d4b72573b8fc619fc40757398a6a14b49bb573780c2018c0338e90ae6b0184077832301855cce2b797318fd606042ee48e18ad21f3c91d864d0bca2382b97c6150b4109661eb851b0e5221f412c8afaa74f15bc9d3572da91617f4b91c0590b315c86207837107b5283e2b68a0e9e0b1b0c782571f8f1e565ab8ec11b023e18f2b8dc5570a055c661cd97149dab023c1a196ec953f2aac1e38a9e840b08140ff8ed4ae2f387c59c85e91c015c5619882c0ab831ebcae056b58a3e56dab50c0e500ed5a5e3bb877b0a6a203ab4ac34305ed0f8eb4a892f0e5a0f8c3cc9222ad2b25dc4a687970ffd59a635381090d55389e3df89309b6736cc7134f499e923b027a0cf411d6d08067638f3d04023d327a4cf4904023ce27a0cf2f04023d02b2acebf1d6e3b0428f827d087248b2b01c0e100520b2a753c19b035a06c474a4e8b9d1606bc0cc8fc09d173a2c0ce8ea6abcf04540b855d785220bbaacac52d29e955fe37d82ccaadb0a448c54f8b84423e2aaa9c37107b9546e11e81f2aa2709040c6550b834a091c78d951aa97b021c0428ed6975f16a48774b63975e096c5534b5596c62d52969d2d3003648d2a2ec28b067e0b2a9f6c119240a061a9e1c1212d294ece295844909414e3e9c2848d260f003400991d4a50f0cf49439156a5ff148428a8696a55314843ac52718f0e133c9f6522189ba19028efc6650c79442608c818aa1130d1c1685085847e0632835c6632d4218ea674c3c7079633a281bc7e7093a1c42795c18103a13aae32386989d43143c2a14e738aba4e4a6bbc5690bce256c2c54cd786e65ad4b3b4ca98f7a48f43cf8a5497a7055c30c859c952f1ecc31e864108a22562546c52d09c92a1e3db87b10bb529f653e8ad10be22b32540ccb5199e17cc56a4a7d8bee17d46554a7399525172537c75f0e79298e24e85d894c3578c910940a94bb187c3544a4980b63bea520c3252b2928f611881f2946f03dc95440158876012400a4a2f80c249c2516c08f01160c7c4df4a1185560fc48c54a0585060b2a4edc39f23a1276628e931a937714444d9c5a9263520d60828069048620d24d7c1010d61269e047833f01c1266e28b843d0915265e089821d03c50a4e17982ef05261cea4a4c1212aa50f0e11692fe814f03fc29184ff014e007c272436d8d7a1cf208bc99713820f0c4a481172a1e017c036806b07820db45194997879627021b6c3bb0f6e0db24bfc75d0e79045e1e189c12a1e045c02f89d9150e01b403583cb078229745199513076a0eec51e83ff0f6e25fc3e0806b00d204b40e48247293e1fdc3228647114a29f4653972692ff1f04244d3b328110f0ea878d47022d0db630c806b00d207448b68278842b0ffc66b416181de01da09fc82f24c1045e08b805f00da01ac1e5813f078e0eec502413f81ae01b41e38a0506f652f208bc117027e29bc10a8021002e185c3118160842b04fc537811713b6188c4cd413f93b204fc5108a250c9a16b209fc13f078604fc08b805f06da036406a868913b216b4531971513b216b432682151142238ca85861714c10db6510836d078628ca1b6c0d701aa01b403589af07690856036806b076a0eec1ff87b706f618f452081d52e4d04fe09f805f042a01b403593c32afe0dec1dd42158c46045a09fc48913b1045e06c80d50d1227640358069022e073c09f821506da12264d197190b590db62f68a64842b01ac03481cf13b6266a09fc06b00d2073c09f899b0bee299209fc06b00d2073c037806d0bd629944d397191d5644248448fe31e565c848ef4117842a045c512813f0b5a579a09fc9d9027e0354063806b00d225fa10ac11714e6289409680d901aa1a2402f89d900da01ac0348021002e575c530816302c25024456890b03a2091c107869914c618f41e087b707765c5208bc0d901aa1a244ec8021002e045c0b1816106da193475585ad150e01ac7f1806d2112064403481d1073e083c10a902d1e2a039401b928c86db008400b811702c2058c06c80d50d12017c508836d00da01ac03481d1041e18f43db83bb078228ba1b6ca630b5a252208bc11714c616b41b6848891d7095c34d436d822e298c2d680d901aa1a244ec80c700d601a4755836d11d6268c4bfc151132d23ae2f6819f1fc50db61e58eab0b5a27640358a210bd63f8c1b689ab02a25c8a1b6c9d903fa26ca08bc9d901b2035434485710c7a0db42d6897f1d56045c51085eb11d626ac4d9c2792cd123ae0358fe322da083c4d9898c822f3aac2d685710c7a01ac1e588eb1376045c8b6820f1fc6268c4d9c19920d523ae010801711d5265e13a81d092ff16b4244c48914dd0db64ec8021002e1934508836d11d707f4475815a92930f2c53748eb80d601a413c81d086db15c432689b322da04fe1e4971880bf27643d7805f027e16b43ec87dd06da23ac6bb97190bda0f2450848eb827e1f743ec85ad13b21f7cb8a805f2bae1934b98436d827e1f6406b80d50fbe10a43ee85ad14c6017c4ec86910bc601ac034827906da072c9f297192bae26042f6972d1e8d0db613c805f0bc601ac0348021002e07440ad413f93b2017c09f85eb06da12261e58a1086db0db413c89d900be04fc2fb85f10bc6) (ReplayFast.packedGroup 6 0x4eea41ad7d90e8a4a5c757917f1d765f740c895311d6e071c194851f020201a425f8ebf263622fc461921b23fa45d446d8835072e0e74a2e8ebd1d7208d41a291cb2c060b2c75a831f04f60bec5e892431a8a0f44215483580d205cc0ba941d043608ac116808d1d7a3b241a2883501c23b1429697af146d54c6194851f0dd20e7c160887510f245d4463953102e545febec851f097e3afc98d88c3118a486c8ba91db11b645fc0c896551d6e0ccc374839f0586003c0b95655897e3afcb2a8397073a569475e871b046a5d3c5485655820253ac0ba8eb1043602c4116808d25263b242968527256e3b0c76287831d4145fe25f810122fe47b475a801d2caa0ce493d82ccacab121cb2a57e1846a559abeec10123da040425f8ebf2fb2147c034801f009e3ad4bee8eb7098e3b1c262931b1d8a22fc90d878501ee47f446d85430a8a13bc7bd868f1d9208dc2968959134e5f7e39394111d715f76be186e9118a476ca825297881a3b2c08081bd097e08cc24392971d7645fc91a8eb500325f7406f9566afbb4a4cb2a52979d96147cbec8101037a12fc75f84390916486c46d82330f0a03dc94b57db93365f662d197db1d5e08ccbec57db8b525f52becc101037a4ccc0c457d78b4a5f562638ec6a84b03c403b527985f60d5a447c51f1272484c24892791d86193c4478ec88eab0cbc16e94250ea954ce296974aa43305f41dc4933833647c2448c0872a651946183840d898a3b12183c78501ee0a5c19986e90a3e397c9c797d51122236c49983570a8a1d5c20686510fee489c44587cf0fa2486418357d58dd2147c90d8873091a5f4e0099502afa303dcbe7c3332d695f3628b85111d863b140488834a2870c948ea950905023ad48a18eb8a6970004005934aaf9749b475754dd80f639ba9a6c18f29ba048c384528f9d5e50b4947494989de086c9a68ebd044e08ac7588eaf0c7225249afc12107ea46f29a6c52d016202f410d8809261659c421387830e4e1cdc1e885431d724d3446c488f8a224d7c49988c92436235c2468a37086e004c21c84ef111e3afa9afc3290f0a03dc28887550eae1c9c3fc935f091a486c46d85450d1a55547588227044a3af47578345075a558a9afc21b086e45ac31c8eb1044e089475e8eaf068a0eb421453178ff21a22447c3290f0a1444aca89590c7218d43938eb126be089c1128eb51d7a3abc4478eb70dd21d5498b82bc911f1e1407b83ad111e5f26a2e8eb8a4f30034194878501ee14440339281087a10e472f9278af8f10c475e57c588663acabe1c6e90872147c24957c1847e01ac213913726a95efe1f283fb23155ef628a80f10f0a4ce403d5491a2ce1a9a953d2a70bc11bde37b9490af7705440b257b981c209ac9a285270f295e5602b815c966b0f3459a56678bea17dc6f84dbd986a2d546cdcc41080e304a6adcd9b080236f22e1c409080e356a2ddc5c30b761ee2ad5c5c90b9e46ca7cfd5ab15d52bd67cf868f1f452bae5758af4aa3b5474751819f1f4154760d9951cab735524b334a81880e5e5420495b894fb29f454057b7976a2c4abdaca8727a15ece2ea87b8af6357d49e84f7baf5e3dec27a8ec4af5f13dc2788ec2af5b0c9c51754ff81e253fc75057ab833205d2bd4c5332e0a1c3401884a0904f209c2db57a78bca30fabd2c21f0b5205d2ac1c5112b055936043964caf4719bc9a257a1909647f416d579f80a2058abcec4f11d421ca4bcdc8d911961342bccc05902c53a862788ea0a4ef03c42a2927724c125b6290896ca94b20fca97801109153ec67d894a4af2f0994357561584ca1aaa5dad615176a2e02a8bd7932a2d5e5620384091ab15e4e12d824f16a1545e55f82571535542e09381f29e373c6ca859516af23095c8d74af18ade2bc2bc7c0192e253cc613493ea94d30dc4200946294a329442f385f114d1294652585eb14a1270e1e589c29df3033c06282749ddb14ec34e4ed98ad2179c2c549a98116023410c89a9137e3cc4bc74a018ad604dc2c549b78116023410c89b714023b6276bc2d914730244045808f011a025477c8ed7099a076c51c42019dda0802bc7c9e72efa2772bc6c47d2db55e2e23b88d4af1318449e5578788e25b6abc2c7ef28ad35062668d410c59593619691faa9f7024404794fa910f422c16c964d110d5e0e914912a9e8b3d1477382031fd9528e28b94a283b3075c0ec91e89e9311ccb6d4ee384063b8a76ecedd1e914266045808f060129ee203808f06a642648598a850c9229ea547c56f0bfa177251dd21b091928065008a8f05b228eabc0c5770c8554fe23e953f27792d763f08b5caeff00bc2be951b8c82546c31d577d811e024498755e9890657a2bbdc6c105424ef2976c67525d95de63dd9482a98b1164a62430f861e21babbbc6050cc21a9abbac3cb18995dce31c9162aee304440b942bf84fa0afa0fac1f518b92e2e5c5894aa6fb14049be576f81e2497abb6c2650cda1aaabb5c67d26895da62b1975caecf37cc2fb8b0aaecb17c42fa8b2caec72e8c09c8b7e966317c42fa8b30aec3061c01682d2aebf157cbaec26d0d615d6e3e8840f29015d66361873caeaf1b0cbaac7690e795d4e1218682aea3190c9b585e09a930b648048d49223d5d3e1a283f108415d3620f8188ae97113c31a84ecae9354040195747876e0eec11f963b2996))))) (q (q (q (ReplayFast.packedGroup 6 0x21cc00782c2aa2b00240059514a2f31e1407b8321068a0d0475b8eb9060e3ad466d917924f149d62d186e3093a3b040339274affb0c8419c833b1d6e3af414083a32ff70b0c42794eaac131e14b0457f9843e0884bfbceaf2fe70eb475e5637824658da9a6c27f06560af2931c1031cde00ec0858ec501c60324060850f0a22144c28a8ec31d823b2476585d127664d34386839724c63ada948c1031cde041c759810b1d8a038c06597f31d6e4a44bfa82cca523038c0818e6f020e3accbf98eb701964a4476097f705994a460838eb3020639bc0cc821f010e01840858ec501c6033406493730b6201cc2d18ec9105220cc416891311ba506c1978ebd1d964c2c404878325221a22bfbc0e3020639bc0858ec5020e3accbf98eb7051a0a3c0188199043e018406684a10b76168cad58ec700e63b2434a8829105a212447f941b02ea197475e83970ff25062bfac50f0a22144c7618ec11d9256ac9d957f3843e0cac96352d5832206640c38eaea4870c8c17d92d524855d3e2d185b12e9d4db6116822904463abc7588eb326da513473757f1868a00b409397f10f7258a43f382d2afe300b41a2870505995fbe2638e6eafdb22f442497eb072e0eb4757819f02e95fae89c91291d825f8e3718490af5f0e5c1d694eb1d5d58b62e88ec8a2b3144c8ac54b18c821a2aa41d2c71d6d470e39382f69dff024476184c51d8a2e9e25a87511d812d06371878f0efd24ce034810301c123c61cb83ad12663aba25bc42f1d79102e764840b0b4a3b1c0df8eb3044647bc97a839703220184071842f1d7a0eb475b807b1066237425b891300160aea25bc0cd0192031c72f8325253a0ccc762948312d1102e76492f508163b2447f88bd0d1a09b475982230cae189c245899b08723b0c75f86850d59102e0c092f5117a23c4759822300e2074c47f819101c6122c2488075000e10e49308ebf1066237420584b71d89102e2f182230d2625a432b865d0c462d0420591c291e30644123942704ce09b40df8ec70d1e16945d38eff2636122c478843f296217e2a0dc087065a487a97ac17d00d606441cb850d283639bcb1697e32f5e3b0428b851f25ea3b0c7658eb701220d1c07057af83025ebcbf3c4ad1d8958b6a0d8e6f016a03040c08191072e58b476285110a1e14547608ec31d9612949d98ebf0dc61c3492f8eb7105247bc160562da83639bc286818102fa01ac2558ec12c5a147428b851f1d923b0c765869f2fce024434486831d6e1f9431a83ab068e1ee407094d70e661c142ad9696afd312b476057e78a6e05f40c883972c5a3af4bd6806b284e4bd294ec32506563aec94e8eb8afcb14a4404869f0d1158b60c0817d00d6143428b851d0a3e3b0c7648ecb012220248b386890d3e5f8aa0dc1bd28363b14bd68ebd095e3b0428f960306923b2aa0dc18100d6144428785151d823b0c765809108924ecca0d87e90e1a01f4b1657e383025f8c03f81d2afc7509cbd7c5110a1e14547608ec31d961be49d952f5816a030428685170a3e3b0c765809101c20d0c75c828125ea0aeabd6c42f1d65506e04885130a2a3b24765807f22cd503e0df9250a6bf111ca0d531d80da01cc9308eb5006a0a0c01e8033088e3afa46cc19103664944763475181ea10f4033850f011201a43a88ebb2fba5eb446688db243e086c1108223043e087475e8ec91d5e3ac409088d92b06496676381c124a12366046850f0f061e14765916728261c9c269862726be58ba3a8c0f5087a143c0348103097e50bcbd78ec92fc61d44110821f043a3af47578eb1038202347639167263a3b2c46d921b133612342d186e9281e0eb475b4751897e3afc08180f5087a019c28780890ea2123490d88db243e3a8419092588ea312fca1781032faa03d421e80670a1e022498e88d911ae232c48984d106421d449278ecaafc75ebc76484bf285e3afc08180f50a1e131c8f68ec700364c7446d921b133626ec2d18eaf2faf09040c457af897e50bc07a850f0d26150446d921b2fae266abd6c50f01ea019c04497dd2f5a5ebc76457ad8a1e10f490d848d1336168c43980692f5a088410f821d1d7a3abc758808d281e0e5c1d68eb70dd247447658eb91012459c1f691c4af5b5f7403380890a1e03d448988d7098e03d42878ec72f5a4c72beec32106460c941948eb91d6e3b2c145957eafb71fe432e576184fa0c94288806701ee14d42978ec91d860224bb08eb32f5f088c349891311ae14442a097ad897e50babb0c0890a22019cbed88c52436476c90f82bb045a08a41cb8eaf26da3ac2a26c0671d7603dc01d8077105222f48f797611d6e0c9413e97d105763b2c1cb85350a5e3b24761944d133608b411485a31d5e503c75857619d7603dc01d8077106623744188893105222f428697af0dc65f3476585350a5e3b2476180891336168c2d885a51d5e3b1c0df976127860eb47588ebd044e5eb2be6cebb01ee0ca43c2946d06ae0bec75c57af8a1a03dc9098ec30a5e3b2c3c2888f911e1512ba7c18f1d5d595675984331d75580e28e97cd1d9154c62168ebca52f45fc75b84c7097e3b1c75f832503460e7c2628ec51376230c462917523b605cc00782baa2ff0d3441a8ecb020201a424383470df651b416682d128b2131c75c801d00520df475a831f1d8e47b491a82fb1d5e16a45e885d922ce) (q (ReplayFast.packedGroup 6 0x3b1407880231d6e086c41a8233046a39bc75796171d7903c607880f524e50ae641a8eb282ff3054760817f035f12d4737417f835e008c75b833105723af4b2f91f902fd06be60a8ec126e606bca93c4a71d7d06be01e81aea6e730542588ec0982b12dc76280231d6e086c2888c151d5e08fc11c824104663af47588ec91d660cc404280f52a4e39bc9b985a51d8e12f475f803d145d4dce0118eb7182a3abc11f8ebd0662086c11c8eb1010a12dc76282331d6603d41208ec900ca45643c185110186240c90f921b0d26037406d93730cb9549e25b8ec50a22305475782391d62021410d80231d6e01941198eb301ea08fc75e83310186240c90f921b04823b2406e80db22b21e0c2638ec70b4a43ec9b9c49128a61fe4371877f1d95305625b8ec50a22008c75b821b182a3b1ca938eb301ea4dcc2d88ec9048608f475e8eb1283a0cc41d1808523f60664bf75373896e3b14a938eb30a2203d49b98e6f182a5f52a93c4b71d8a14440118eb7106a08c411b82351cde3ac47648ebd01e216c44b14c15896e3b1428880231d6e16a460a8eb3106a08c411a8e6f1d623af40788962982b16a425b8ec50a22008c75b8065043603d434a819d182a214c90088c711ba23cc24594532b0617ec006921f064a5de260ac19d00463adcbd28c152a8912de25b84c51cdd12de25b8ebd04863b24b2f823f1d5e08eca0e82351d6603b425c84ad1d7e3b0401e959f2a8d12de25b8eaf04665eb225bd81700463adc1d183310436549c25b8eb301da4b1aa93c85123b6008c75b83a30436036ca93937123a203bc75a8eb91d76495e1859256acbf08d411f8eb303323aba0d7c1af00463adc032821b239e021475882390476597a148c29105ed597e9478ebcaa8b0e8c75e532b85ee13b41e8932aa88f03cc07792739d6620d47374c15843608fc11d82431d5e5074aa28ec892db03bc03944b7846608c475791f11d6105fe11a823f04763acc9398eae8047607c757896d1d9605fc01184b682ff3abc41a8eb3304a05fc1cb981d1d5d205e38082cc896f3abc10d8e6f302e205c07684b71d8e3054a2391f9a2ea20bc03d496d9d5e25b4b8291f92bfb067c73751f99d5e20d45a4c19b1d6525b675780c9003a25b4c10817e92db3abc737896d1cde3abc1238199096e3b1c0e5965e92db067c40bceb3046a3af411b8ec904623ac406d8817059a0b2cb8286e3072e3b2c8f88521066a21444b6890501de47e240bceb3046a3af41188eb101ba036c06a80cf1cbe0a341458eb907de0f5c55a82612c4e2d2225bce6f01da066440b8ecb2e0a0a0c75a803b24c220a442484b7043608ecc0a941d02e1205e737819901da086cafe8023304e0004001803b23f63ad4194832f096e3aec40b8eb8b04f066401180ed0436609c930800928d5609ec0b8061043603b4011928d239e3ac419a823b1d79305676385a7304505fe06480db0596517400e828d096a47b4760817f106a4cba0bfceb9047e08e4120817f03823af475883ef1d923b1c1eb85a5182960960ce97d4b0430e5c8f68191303b20d475984c7097e12d42628ec71d7e3b0476297a522ee26eab82c0db059a5c1476082cb072e1b8c10d98211d921474c0f8eaf0b626072c0fc23f0466607ac11cec93043090c11b981f896e3acab2fce6f04360a0c75a803b2cbe3af411a823f0476090c7598eaf283a3b2407685a724c247840b8565f85163ae414683ff303e3acc1188eb107de597ac0fc3ff096d60760ba897190a6231c4b8581b8b4a276432e98199206230a0d7cec7285a06bc1198eb2b02f06b47598233301f067c75755fd8a3e14542558ec0a3f347e475d49718b621242261c9711d65008e3a283970192036c165945d05a20a0c75c8eb5010e0cbcafe84c3004639baafec39d1d7949ce9398eb0a4eb0c2c1b0497188623aea4b6c115010a086c1ce91fa902f472420a9438898708d41218eb312da3b22011c3450052007441a91ed00463b04259849b2bf9008e00e88351d6647b41458eb91d960cbc04382c705060d1401686e30a3e008c24884c31d5e603c37f84c523663b148a780f51d92088c93a44c3832220d47598167043e54bc07a84c31d89008e01685a3301e3abc01185b104863b220b6c73d2e95008e75a8eaf0b523b1c2d88ec904f600a401180e10a4e14b47628ec32fde10f4033803b242625c445f816d102d605637d828b1d720a0c75a85a3006200a401198131d8216c42d48ec91d8e14d48b3880904864a449bc97e50219604e29984a0b0230cbc76583231d761bec948580f847e063ac06ceb3075a12dac05c107257960261d69530b00f1124048806f0e8a1e1475d8701271651b4ad293b32d4e507abecc049087203d4288806711b6237490d89bb2636123475785a30b4a1b8c764946d04823ae4043827f065e2064422810f2ff2063aac9c8352f894ade25f8ebf08720e5c1a29603020620d47598eff0336087c03487511d861234461917502ea05bc2d8941d256e0d74764823d0a5a47fa969c43d09194a5e1ce8eaea2ff12cc7604835820212d476088351d9645fc9558ebaa2ff45fc288840ca2ff12fc75f917f1d6e5f74bec931b252e231475791db25a606f41cb94332b263ad2255c4ab1d8960162d481a302e9600e2598ec6b00310c475957ff87ae0792007c22b00c60e8ca8a921f2456) (ReplayFast.packedGroup 6 0xeb49b18ecb06523aec9c5873aa6c700bc38698130af65fc4095529d86fe02ec05c802f066a0cb47658eb90e1a1cd4944d6293025495e05c8321005a217638082d2817702e442e8ecb065e3ae4ae88335017546260bb91771335217605c8321005a55fa1f2c7052d850ae61f9918907dd02e675b833106563af475c83e51d6e0c9475d8023004e0c8405c89331cde0cc475e802128823acc93b8ec506563ae41998ecb018202cc017802d05ee1cd421091f306fe58a440492570ed23b2409298131d5e5c3476040b99d6e0cc475e8321004602e4213832b1d720cc405dc3e51d7902e61998ecb0a5e3b0c2998ec1087a14d4764802124ee3b141958eb9064a3aec1988ebd018202f405d80b90642043c01687f90ede0bc417b830b07a20fb475a8eb104fa18a4a6c885910ba2064483803b0cb639bc34982b8a4ef0ccc76580230a524a7292bc8070e6a1ee2919c52f0e66513a908c68f0a2603c446e89070a8213bc2ef84a70c4e3afc32a865692d739bc347851301e2129c75f925f0caa20a441988ff11ba195c4b5862709de177a32ac06f0d1e03c41168229044608bc7578eb11d663af404681210366497c41988dd23f2112429594411d7648442d1849d0a5600f4347851301e2497c93b882910661e0c3c288ff11ba3b2c4b592fd09de1fe42ef86270ca9484601184a103121be40c897bd1d95337e030806f0d1e178c28980f10046487c489882d11ae497c4b591f9032250b42778091089214ac2ef86271b46168c2508cdf031a1bcc00d857f2ca5337e030868f01e2008c90f8da3105a169c92f8eaf032206222ddd2112b563b24146828f0b763b1c3478ecb05163ae419780870a2a03c425384b51d7e39bc030921d283e15dc8d985d51d5e50b41168cdf24bd487628a85371d863dec8fc872908765e6a908c03109424ecc76185311d92143425884b5094e3b1c7378ebf285e1a3c01e9362a3bb0ccc2d886e92ff5299e28a851f0a363b147608ec30122253a51dc42f020e3aca008c22b00c603c40cc8a3b14ce20a441688bd10925eac0b785a3001200444798ecb2f523b04288893928361b8ca368eb894cf03c49304a3b8456018c0788001000e000c01d816f1d6a214c9009469118e1b8c49c8ec10e1a3b2c479c515066a487a46cc0650502021c078839b23ba474475888732896506c764822b1d5e048446c807a90433ae475e882923de4cb23a6c33724ad07ee34982231d8214440fd86e30dd23adc26394691d8e3ad4c0d97d90e9625a20fdc6930446091c3228ec108721444078853700461234461921b1206236c4b484c71d8e1abc2d2981b0cae1d343fd862711e6208475e808714ce3ac475c85d907da07ea16ecebf1d8210e42888067012203c4011852d05ba3b2c9088eb3243a01a4081893325264a6419d8eb71d723af437482211476506a90ec0910a5a0b7476592111d663b0475f80231cde487437186e91d6e51a419c929327163ad402e946d2b4a0b3475c802d252205b4ab28eaea43b144407881ad26e94846760851101e2008c41a81071cde4a4c75b86e90666205216ec52d1d823afc29b8023067a24cc73784c90f1e4844759810730164a4c16e8eaf258a3ada908c78f004614b419e89331cde144407892110dc64dd40c881991d5e01ac2e092512a26006c01781250de2594a908c03d0a2203c4acb930b1d723af40438221065a28ba8fcc0f10a6e3b0c7bd850f0a8145fe19e9232a2b73adc37188351cde147c0d9915b2e32541466d8ebd1d6a3ae419d9256a2b721e48f788c71052123400380788d4b06fc3524c158a3e3054117822d04463af47578eb3067645fc371915aa2ff0cec28f917f22b7041c07880232ace0d8c0df87831d8e1694347915b092145fe3748eb7075a569260ac0f10a3e019c1978087122620a460a917f0dd23adca348eb5007601da8bfc087065e147c078881a982b03c4371881a91e703c40338835097e3acc75f8223243921f6a3682cd1d7209ec1b0c32f2d0d0b7607880230dc623cc737887d1d6e0ce4a34946d29a20b341b08eb51d7214d4296827b05f200ec7658ec3065e1ca416e921110fd21f64798e6f0dc61444078806700461ba47658535067a1dec98587271d7a305494c80e11d720234140887d1d613056198806b1d5e08ac96348f3804620d47598eff0ea23b0c296929312663adc19e86e91d9521a6065852d0e6e5814ba588052e0d17eea97848a8bf3059c0e644b780460c8419489331d7508e68ed94de82ff497c75f4023896e3b1401185133045008e25b8ec501e2008c75b821b02fe47e475988691cde08e4aa28ebd047e08ec1218eaf283a3b24349819b182a3b1c2d3883f02e20ccc42988f3120e17ec2fc90fb1c4e1f149444c1590d239bc60a917eaa8b47e4bd65365833a3b1a11cc4b71d8a03c460a8ec100463adc04280b91d6208e411d823d1d5e3af4764800f0b4e600a434d1f91d6612dc76280f100463adc434808500020024758823904763abc75e81992b3e4d92984c07b105221249844869a3f23acc25b8ec501e2305476080231d6e551476586f9094e3afcaa3833106560c9475e8eb91d76090cb2f971f1d92497c7bd869310d1551e25b8ec501e205fc0118eb7043620eaaa2c4b71d8a03c460a8ec100463adc032821b302e0ccc90f882d26e7497ca9351f9896e))) (q (ReplayFast.packedGroup 6 0xbc01687f9100e20243dc8ec904520e8476185190c52030c421884510b6240c8ed88d129b2197c1e885a3074a0bdc75c92fb23a10e9639386c309a6604c21e8ec087431ccc4404255900e0ec421440ed81763adc07683a11d72143403281211d62021405983a51d8214c429585331d923b0c76582290c521ca442288d104a90e9605d8eb701da0e8475c82810a1a01940908eb1010a02cc0878e5f074a3b2c29a852f1d923b0c11480c3243e475442d921b0dce1baca6c899b07b24a8a1d2c2810a1a048475880b32a061ba443c8891118e08a41d28ec9087a05ee2968ec281db02ec75b81211d62049401180f104e23b1476585250a4e148c7608ec90c863b0c37486290c5639bc07780ed1d763acc3528ec70b4a456c705817b0a9a4d62315c0f108190e8628680bb1d6e048475880b3074208a410e8ec91d6614d429888351d963b04adb8e6e8743143405d8eb700ca048475880850166030c421921f108a216c8ed921b11a202e476583a10a563b0437497d3074b143424643a182423ac404280b30a1a02ec75b80650186216c42288d101723b2c90f921b021e00b476183a505ee0f44a6c83a0874b3b0c765850d010a02cc032884511a2487c90d872704aa18a41d0cec90a623b0437492d284ab1434269843d0876549c76040b98a1a043c01685330a6a14bc7608ec91d8618a4a6c843d0171078e05d8eb700ca048475880850166043c016822703c609c4387885b0742143429985350a5e21147608ec91d86234431494d9087a0f5c12a84d28743078c09281230dee009c010802301c21c3c42d81e304e20484758822701763adc0928123021e00bc016856311820e8476188752a0e45ac75c86272ffd0e8601781e311821dac760827102423ac404280b3044e02ec75b8065024604940138021004603842b1884511a21c3c454885b021e00b472f843d1082541c3c08eb90ff220141eb937b0f7207941d283a10d6618aa420c06500461c9c2698627119e1ee439a8840919f20142e9868a9183078c13881211d620214059822701763adc032802f024604940138021004603842b1884511a21c3c42d810f005a3b244608ec30c5253641eb8eb92a0e1cd439387b909a610f476085d5302523067588875110318f4276487580ca1c9c39b8841a9aa3ae22b1c5631d92147428c8ec11d861c16c0992332f65158e011876b1d82144476285630a2e3b0a2b1c7050ab6158c4ac94d70eba1ee42e986888ed71744c09470f83c609c40908eb1044e02ec75b8065010a049409180b30186196c764870f0a22143c7608ec30ba21c249d9470f83c604847588227010a02cc05d8eb700ca09c406180270042008c28680e10cb63b247629427255e130a382c77b0efe1ccc40287b88cb7144c28e84cfafce3b02138c021004e008c07180f101c214a476241e382423ac411380bb1d6e02cc0878021004e00b40118ecb099e038c07880e11d8a149429385231d823b2476186e90ff618a438285a51d8e078c49a88cf2552259412ac7272a0e3ae20f1c0f11d8a149c76485231d8618a405a885b1206078c32d81fd0d1a09541388eb28e0b5154c0c88c0899f3b2c0908eb1044e02ec75b8065010a02cc38787531086030c90f91db1206486c26785a30e0a3b04374849300262102382c5a302423ac41138021004e008c2e885c51d923b1c3fd88c121f6189c3148ec51d86151c2ef44cf82423ac404280b3044e02ec75b80650ea621144688843120a476c3b58ec90e0a1ba476093b3095a3b0c2538ec50c52133c75f47058ff602ec75b80b3005a4aa439395071d72537c1cb87048ed702ec75b806502423ac404280b3044e1d4c90f921b1086476c01793411d821ba41cd82c3a6260b0a3a9c1230242148428f851b1d923b04761918127651c3e76580bb1d6e01940908021004e008c371870f0fce1f843f487050ea6143429085151d923b1489b86888ea71c9c3718ecb1d62089c04280b31086030c482885b0eb21fec7649739044e043c011868b0c4e101c0f2470582423ac405d8eb7024602cc01695071d720e6c382470f8dc63b2c0908eb1044e02ec75b8065024a048c059802d0f721b0ca838eb905020f5c38782df0e523b0c448802f0042009c011850d0a2a139c2a38ec48e1f0214059810f110247f442d883d03ca147c28d86271d8245f47614705844e0ffc032808505aa0f5ca6f83ef1aba21d443988a9243e1d4c9bd40bb804602ec0bc83ad1d7a10b42178ebb2ace3aca25bc7070e1e1ee205dc02d059502e626983d1238502ce19080b31d9600b405c80bb0df60b4a05dc0b31d9612dc76080bb017203040878023072e0dfc94486e30e0a1da43b583e52c5204942bf8eaf0d163b244b883c2a51302e41909257805a0b32923d5931cdd02ce05c8321005a0b2c1978eb906523aec19a8ebd096e3b0405c80c1017a02cc190810f005a0e5c1d68eaf059a1b8c9238e6f098a4adc7625247833e4dd40b78ebf22ea558441780731d6912de05d80b924ae3b0c9238ecb066a12dc75e5247805e00b4923870d0e660dfc94444b7864202e4016885d004e0c8401183291d76253c76292571d8614ac010944101760cbc75c8739096e02e406080bd0166043c00d839706fe0eb41d787b91d5e3c6c2bf816f0bbe214cc0384ef266d495e05d80b90996495c1bf929d1d7a) (q (ReplayFast.packedGroup 6 0x3ada091c0651d5e02cc08781230a1a14c429585251d923b0c762822d011203c491585a702ff12c4763412380ca12cc8ba882f096a39bc0bf8eb702463aec2a683a1a88e4dca091c02d0046048c19c8a67074105fe25a8e6f096645d4417885123b602cc2b1817f1d7602d4091417f80ca12c4253942d02fd133e26780768ac70584267c005057512ce0328eaf0ac63af425980b1017e08b410f82251d923acc7588835024e04a473784cf1d6e194432197e68ca30194757810f0b4616fca1681728c87048c75d80b3005e008c25086e30e120b0476588790f0a237445585450eae1a3498b44cf868a133a259c0651d5e043c0b784b32bf9158e0328eaf021e08ac0b784b31cde1536258942c896720d425993651d65048e0328eaf00c602cc087802f0ac60ce419d83371d6e3af475c822b010e048c2a6921e8c57213ca6f456380ca3abc059810f0042009c01180e11266038c0838e6f1d66066410f816f23f604fe8ba8001027d133e0138021004603840328eaf005a08b410f82251d923acc7589131024e12dc16643a19d961c3416641e380ca4a5a091d20110e605dc97b94de82431be476540ed868e1c3416984a1072e168ca7540bb90b221cc14083a305750196059810f005e048409181251d62021405d80ed03c63b2c19e834906860d1c75d8ebd1d723adca2383d700ca133c1d08ec10ed63b243828ec329b214648f543a18176078c76583471d6e0d2475e83431d724cb405d81e31d960d1c75b806502423ac41a48ebd06863ae41eb8281067a3aeca2380ed01be0214059810f005e21c443991fd10ae487c16f81e50a2e1c9c1d044cf83c63b2c09281230ded078e05d81e31d760cec19b83391d7a3ae475b84cf10e2158c371839b29bd158e26788710176078c75d83391d6e0cec75e83371d72158c760839b12bd158e05d81e31d760ce475b806501da048475880850166133c3a9883d0a9b03c4bf344cf82423ac405d81e31d760cec75e83371d720f5c19c8eb7050203b406f80b3021e00bc8fe885705be079439387290743189c2768ec283c702ec0f18eb704ab0d14a9841e3a88e03b40908eb1010a078c764852104aa39bc1d083d9896a3b021d0d4470dd254243288eb484ab03b403281211d620214059921f2436210c8ed802304aa3b04374950323ee004c00283970926473c2d181910319095607681211d6202140598a2f007a549a0f1c1e30a2a147c26741e380ca511c07680bb02423ac40428125024602cc017884323b6078c75e82551cde20d4c00425581da04847588085016602ec06f802f04aa3b04374957084ab174425086e31075078e06f83411d720a04a8181e31d8103b605d80df019604847588125024602cc0178021004e02c4114821d044e3b247598ebd22ce20d41a28ecb1cde3adc0f196b51d8102ee0908eb1024a048c01780ed07b23b0405d82291d92078e2e89173094102ee0138021004603b407083a11d66509c12a8ecb30163aec28a80e303c63af405d8eb702423ac4042856322850e861ec8ec104aa3b2c1d085152fcd0e860908eb1043a158c1d08ec304aa3b2c0138021004603b407080e301763adc03280850166043c017802d0186210c42d89050a9a22443ac8eb90e4e4caa2b1c3d91d820e8476181211d62021409180b30dc64ecc2e29181094e12b425a8ec71d923afc7628cdf1cdd15360908eb1043a021405980270042008c07680e101c602ec75b8065108a23741ec8ec107423b0c12a8ecb02461fe42a686e30e964ecc8c084ad1d9225a4762454d81763adc03281211d62021405980270042008c07680e101c6030c42d83d91d820e8476181e31d7a0494091810f005e47dc44883971d7210ac1e881e50c4e13b439c87b90baa1bf425043d984aa3b2c0138021004603b407080e301763adc0908eb101661ba428f83d88743095476580270042008c07680e101c602ec75b81211d6202cc28d83a11d821ba41ecc3d91d6608749c743d981c60e9641a96b51cdd0e861d080ed024a048c01783a509421f8437987b8874b0e843fc82551d96146c0138021004603b407080e301763adc03281211d62021409180b30b46460476482290c52030c481865e87430954765851b004e008401180ed01c2038c0f18ebd01763adc03281211d62021409180b3021e0e8476083a5030646042158ec907a208a48f594d8874b0e8476082551d96146c26580270042008c07680e101c6078c75e80bb1d6e048475881250166043c01784a10dc60f64a588ec88743095476580bb1d6e1ba42a64255804e008401180ed01c2038c0f18ebd01763adc03281211d6202140928123016600bc1d0862b0e4e190c76186a504aa158c3dc873508523ae41cb818305024744438887323fa232c90f82df03be0e9212ac02303c6095475e46a58046048c09281e31d7a18ac3218ec30dc61c242a68ec08c871ccc12a87b88c570e840138021004603b407080e303c63af405d8eb7024a048c09080b3005e59c43be86e30e121e0c760854d1d86220427384ef0ab64b8c76283970a22150c97382c08a9b009c010802301da038407180bb1d6e048475880b30a2e4e3c10e8eb3106a205473743d980ca021411491f701860e5c42d842b07a253621d0c0270042008c07680e101c6078c75e80bb1d6e01940908eb1010a049409180b3021e) (ReplayFast.packedGroup 6 0x2cc19c8ebb288e01947578063068a3af4115884511a20d1c76580df027e3b2405c8eb102463b0438285a30b523b1c35081f122c63b0c31389648e0b20d4737865106723aeca2380651d5e0d1475e822b067e3ae404380cb027e3b24059810f004620fc37ec1910e1250b2352c19f00f5194605c8eb1025200bc00d8021004e00b416582cd0dea594a315c6f50f710bde29a880926f107c6296977283c70084013802301c603c407085271d8904fe016813f1d6e078c1a281f1072e0b2a0f8c13f1d6e078c1a280651d5e08b40918ec10b6202e47588129024e02cc087802d0786214c46381f12456021c044800d1d723b0c24983ed0dc657441698739075e1ee20f8c02d05ed078e09f8eb7005a3af40f181f1288e3aec19c82f78dfa09c637182cc83e33af40918ec1021e019475781e30786214c4639201027e3adc11685b101723ac40938063016600b4915941b001a3ae4249833f0dc607841698ecb07724f443f287fb14e907a63718eea827f194409f8ebb02463b040f48ecb0dd207c40328eaf045a16c4059810f0dfa545491541f182463b040328eaf021e0cdc19d8eb91d7a0e8c31583c283d304fc75d80651d5e08b40918ec10b6202e475880b3021e008c19e827103c220fc91581f103220e5c1d18eb31d7a041c21081e904dd078605c8eb1005e00b404380891d72078476141f1827e3aec19e827100ca3abc11681231d8216c4059810f096504fe0328eaf045a048c76085b10166043ca23813f1cde20d475982f71d9607c4259c19b107d07c6016808701123ae476181f10e6e5a5217bd44700ca3abc11681231d8216c405986e9017507c605c8eb107da5f1a09fd447027d0786297873705ee07c4276413f80ca3abc059822d258d02ee9c29307092502e605c84b31d961a9475b80651d5e0894059802700460cf413880bb12664b1c73740bb89663b2c0328eaf044a02140918ec100c602cc286852f0a6a21147618ec9118e10f42d8848a8173019475786a51d6e0e7c75d80bb0d4a3adc0918ec100ca3abc0108027004602e475e813f0a1a1444b0180e1284e39bc49d8eb2827f3aec05c8ebd288e12cc76580651d5e089404281231d8202cc0878021004e008c91585a30b6216a47648ec70a6a459c40497e526f2131c08640b98176511c2598ecb0d4a3adc0328eaf044a02140918ec100c602cc01680230e0a20f44b1813f03c2215c46585a30b6216a475c83d11d923b1c05c82f70e4e1cdc761843d09a6189c34186a130011c160918ec100ca3abc01080270046143428880e11d8a0414a138e6f2a7a3aca05dd44709663b2c3528eb700ca0754b678eaf044a048c76080b3021e00bc01180df06920d0c75e8eb907460f5c05d813f03ca147428b85110c4e3b247618ec509da1dc434592310af648ba259c6a51d6e0194757822502463b0405986e90a3e1c3c39a8ebb288e1c141d184b31d791cd638780df02463b043528eb70dd201947578225021e008c19b833b1d723af414097fd07ae0e8c8ee85a30b52257c3828ec91d8e21c407888571d8a555c0f2470f82463b043528eb70dd20194757870f073e1bf2387c0651d5e1a9475b839f0e0b048c760851f00ca3abc11280b3010a018c42288c71086476c3528eb70dd20b0a37ec1231d820194757810f0042009c01180e301e2038476285270a463b244ae8ec28d4b00b435286fd288e557c75d46fd8dfa01947578705067e0d1419c8eb91d7a3aec1ce813e8e0b1a9492b46fd82463b0401080270046147c28e85111d963b2476283472dda4abcb2a46a583aa048c76080650042009c01680230d4a0d1437e87051d760b2c1cb837f025615fc2bd870f0a1a147c28e80e11d963b24404933e8e1f01947578225010a02cc08791fb2416066c9394705805a48fc04280651d5e089405986a5068a1bf403181231d821c147628511018645d40878023072e5ebc47891fb078616a475981911d923b1c08387098d4209da382c6a5068a49a237ec6e302463b040328eaf021e0084013802d0046038c078944701c23b1475d85270a4648fc7648ec3072e2572352c06503aa5b3c01686a5288e1bf2352c06503aa5b3c01686a50dfb3aec91f837f07711a960328eaf0dc63af437d8ecb03c6018c0918ec10a3e089405980851086241409f8eb903c20f44ae88727080e1d620f0c1231d8201947578085044a043c059922b0b523b1c2d88ec923f60644031883d10ae10c40f08eb303fa4b4209fc1231d8201947578085044a043c059922b0b523b1c2d88ec923f60644031883d10ae4c940fe843125a23aca091c13f02461c0475b465f8a4a3b12328c065073e3aba259c33b06823aec75c94471121048e0328eaf073e048a0b8c0651d5e0084013802302e104fe09f97e682e34c8c0858ebd25260e8c75b413f805e12cc25080651d5e0084013853701e204fc76485bf096a39bca168171017e087c11582251d663af475894411d76129c75f925f10662374321854309de53847bd46438f061e149858eca835f00f407894ff0a863b0c27794e082e300bc25984a1027e3b242df8065096a39bca1680f10b463abc087817122ea20bc9b9413f81e20194757822d0a2606bc01784b30942168c0328eaf0166043c3218171027e20fa321c065301d15361f68eb88967048c1cb80651d5e00b406f82d3073e)))) (q (q (ReplayFast.packedGroup 6 0x212416782cd072e0d140ba822b1d791ce60788031086e11042248ebf1d86143ca3695f31d723b2c3c2979c8e1f041c75981ad0e1e569239ad27f1d911c3ea348eb50076041c759810b1d8a018407180cb2ff2498441682cd28da5fd475c941b25225fda382c27b24863ae22a1ceb5019a032c75d85430ef6565cbef45439d763ad407180cd0f0615142a1868f09de3b2427388692fbd1a1607180768ca3003c01185a30b523abc1d6818e89670c94a23800f004620b4439807b0ac60644a168493872e061a215c325288e0184371934b1226145409043a59d7e00f432194ff1d860cfe41988dd0bc60c94a2393b3094e168c75f92111d921744757832d1d7a190c93680bf044a06bc758432d9d5e08ac94742c3845652920f1c6bd0dc102e601d8329288e5ad403b8eb7105201b443d802306525044b5a8eb9134e3ada059c0b31d76511c3c685290046131425684c1097239bc7608ec71d7e06cc03d8439058620a443d88bd23de0cb4084833f1d6e02e475c808f1daa4af40f18eaf017e26ca05cc1090a52003c01191d113b60e5c757818f257a168c05c848a867f008c03686fb134e51643bd8eb91d6a1c9ca08432d81665952161d44706920d0c1a38ebd1d723adc1cd91d123de20a42628e6f047306cc03d41e380d201acbe58e6e8167078c37c8ec10df63adc2628e6f0dc6130425c8ec71d7e00f421c802303664b1403c8eaf105201ac45e80b3017212320f1c4c103c601a40358e6f1d5e073cad041e38a521e348ab915f26de008c059977d0e49078600780230b4616940c481bf1d8d05de03091290ef23ae475a8087065a00ec8e7416986720b2c1d68eaf033e05a476082cd0dc6008c37d8ecb14ce4dd40788171a4d23b120b4c339102d048e19d9194816b21ec3a28023068a048c75c8729016a3b0438094f91d6a504475d82cd005216ec4a78ec48247146c091946c827f5efca224123917a1b8c38092d31d8102d61a283ff087a019c46488b5117a21ec28d808912ca1ca405a94472822244c75a945923961b8c1d6875909263abc1128954816b146c21e88bd1d7602d4371848c816b0d1443d94592b4a21f475a83ad05f23abc948835c8167042c8bf40659cde02d405f80c1016602e40118065067a4aba05cc0911d86145cbf440b380da520a032ceb31d765f1c7598e6f01723adc286802300ca038440481230166555476185171d821c342b092fc8167008c28688090d12168c0328199016a003ca0e8eb101660f444a1842b22ea0e9c1d7882f2639048e0119136817302d405f80c1258d02ce40480bf0a1a1a24ac885a30c4e494c4a14065868e0d2475b953d1d79003e01781231d8202e475881270252003c286851f0a3a145c2888ecb1d923b0c762863909da139439987b9100a1544aaa400f81723ac40328eaf0166043c0108027004604fc76482c3001e05c476581e10a6a03840b48ec5284e4b0c0828eb31d7639bc0cc955082d3003c09f8ec902e23b2c0f081e30586019475780b3021e05a4759821f096505a600781711d96078409f8ec903c60b0c19f8eb702463b040328eaf00c602cc0108027106a5b947378ebb260205dc46288c723b620cc2b1816900f505de0918ec1067e3adc013802102e23b2c09f8ec92dca3aec41a8e6f14821b8c0328eaf0166018c161800f03c60784980853501723ac4017899b09163b0c0098639129213920b8c00f027e3b240918ec1067e3adc37481e30586019475780b30176087c1d28eb2801f0b0c19f8eb702463b040328eaf016619440b887051d961ba40078ebd06760d0475d8eb922f2336c7628879118e5154be18ec30d0a3afa0b8c0df05860cfc75b813f1d92048c76080651d5e043c05880f1288e3b1475d8171067a0cdc0bb8ecb1d72214437482388e0b0b0c19f8eb700ca3abc059810f06920d0c75e8eb904560e8c952465185860cfc75b813f1d9202e475880651d5e02cc08786391d86022432887051d960d2475e822b25151c1632880b91d6204fc76486391d86189c161833f1d6e048c76080651d5e02cc374800f25363af439483411d71194606f82c3027e3b240328eaf021e02c407894471d8a3aec0b8833d066e05dc7658eb91096232c38242c3867e3adc09f8ec902463b040328eaf0046168c2d48ec7058603c4a2381e31d8a3aec06f869f02e20cf419b86831d963ae437494df2a521c12161c1231d82019475785a91d8e168c19f8eb7027e3b2405982c3043e08ac7598ebd106a0bdc73796b51d950b0e0328eaf067e3adc1cf870f1d7a048c76080651d5e16a476385a3027e3b24059810f0ca20b0c76581e105ee2d248fd470f82463b040328eaf0b523b1c2d1833f1d6e018c05983a30ca20b0c76581e1243e20b44398709899e5fba161c651067e3adc0918ec100ca3abc03180b30dd21c2490f921b10e60b0a384c1231d820cfc75b86e90e8a04fc76480b91d6200bc01080270046021c04489e11d723b0c296863909da038499f87392c69194619f8eb7027e3b2405c8eb102463b04017802301be194404380891d723b0c1a1863909da3b2c34587390dd258d44f04651867e3adc0328eaf00c602cc90f88730ca23b2c1a191d11d7119460918ec101661ba4160433f8ca20ce475d83451d7a0cfcc00470581723ac40918ec10c4e18e44b28ec2867f194419f8eb9010e) (q (ReplayFast.packedGroup 6 0x1ac757816112fa0184489921f145e4c044148873000a01ec0b582ba82c308ac0b88ebc817302d475b81fb1cde03c41928511288e205437197d11d96121c0f0800f050202e475e834902c205c4757933d011a02447588ec30452087421e8ec91d662024a07967109661c9c43f88cd05be077c26941718692008c112821f1d623acc046821101c1058605a8eb70502021c28881fb1cde03c4192944700c2003c0118913243e4c0441488730b4601ec15d819102d6058205cc0b51d6e0a04043851103f639bc0788325288e018400780230172244c90f9301105221cc2d1807b057606441d1816183123aba05cc51103f639bc07880b51d6e0c94a23800f004608ac75780b9057621e48f7882902c201ec00381910312168c9a840b9816a0e6c75b40b5816a095407840b580da008c0b88ec524063b0c05c80b51d8102e60b897e6816b05c4762806d01e207ec7378023016a3b2429389a701c23ae40598ecb0e5202e475a945929f6279a05ac517011205c476280f1288e07ec73780b31d960ca405a881b145e1b8c01d94591d6902d60fd8e6f001e008c39c822f045a3af475780b5030e20a492d417181e205c4760817f0dc61bec76583290f0a0cdca2381fb1cde509401a8007007a00ec49c8ebf1d6a231436f828311260abc17c8356866f1e1428881fb1cde511c4148833117a2374447417f82e23b04078834d03f639bc01194591d6a00eca12883111265f3416683d329a105ee191927882e303c4a2381fb1cde1c04a7c83a11d6a3b2401d851302e23b2c3c285af02fd05c638080230a665342078c1fb1cde3aec078817b1d8a05c475b83390e0216ea0b8c17b1d8a3aec078806f02e207ec7378023066e3ad42688eb919b621c48f791fd10520d8432f8ec30122038419e833b1d963af428a88d88cbf0cdc75a84d11d723aec0b88cdb10e247f48f7882906c205ec76280f100de07ec73780230996143c46c8ebd067603844f186f30df21d0c765872913cd0d861408ebb01e2037c29585331d863b2c92a836089a305ec7628ebb01e201bc0fd8e6f00464a6438495610a561e0c75f8ec3007a53fa19bc17b1d8a3aec078806f02e2008c19b882923de4d34a828eb91d9614cc94c433783f639bc01d942482f73aec25680f181e21e4c0bd92b51d6d05ee76080f109723afc21c80b31d96147c916972b05023ad43a68eb881e305ec76080231d8a03c475c808f25263adc268833681e303c47618ec11d8a05ec011865f1d6e0ce493d94d08cbf05c40fd8e6f242623148ed8cda81e33b04762851103f639bc078817b02e2008c04892931d6e197c19b872b1d710cde19b83628e570cac40a4709866e49d232fc17b004602449498eb71d8a3b04268c78f1d960ccc0fd8e6f01e25ad20bdcec12d260be40b8850d01be07ec73792ab24d20d8c7658ec50f060c3418b8eb91d6a09fc60a87551d921ca40bd42778a6e3deca7f843b284a1d1c41488b509a105c60b88eb725563b2c37482771d81195696a8eb28b5f1a3c99c942484ef05c475b92ab1d960ccc011806f095a12c42538ec51d7e195494c82771d723b2404385ae84ef008c03792991d7207ec737803d1d8a03c476381711d6e1b8c13b8091276603842e8833b285a208493042779d8a145407881fb1cde008c7618f7b243a10ec394868d0d2a134475988cd04ee20b40c8925e8cab14c42958ec91d8602242d7c4a71d7e12c476381fb1cde195466f41dd90da20c20b8c33902e21b8ca368eb90046197c765832f010e0ce4a6885af1d8207ec73794691d6a00ec166827b0a1a018400780f1182a3b242968ec3087a5a4c17c887d07e60fec43f888523fa07cc40c88d1107a3ac40ee89648cbf0ce492745af867207ec73785bb0cbd133e8d982cc881b58b475743d98652487a0fdc3d903f63aecbee840d1d5e131476288351d6603c4bea82dd8a22087c0ce85a905ba0034a5242dd833a133a0fdc8351d663bfc16e81fb1d950b762628ec5106a3acc01184b50e123b043a88ec283f712fc75f84c51d8a20d475984b51d8207ec3a88ec905ba3b0a206c40d0b5e564c75d84bf0ea61cac76485d105b91d4e41a8eb3174e3b0a395d5931d7620d47598eff00461c2476584b52b263aec25f8ebf106a07ec75947098a5e0cf449945af906a003c011818903823b1c25a84c51d823b142d787091d921abc2d28c428e1313147628835096a3b0475987511d86564c75d84bf05b916be41a8eb3001e1a4c34a92591d9116ae0f98eb0899f087c246c5a90bf50c1e28892ee83c33b0475b81e11d6a123476597d1248d0786192806701e214340078023060e3b2c29785351d863b24044843d03c2210c489921f23b620a490d848b2e9e16941cb87091d8d07860078023044608b47598eaf106a0784737899b118a231c8ed883300f6133c0c88492891b0c941a6852f1d8614d4764808901e2143406f80232ec239bc01d944d145e088c75943d3869a3b2c2978ec30a6a3b2421e808904f6019c078850d001e008c72f82b705060a2c75a8eb906460bec3a98843243e386c441921b2822122c246872b2e9e16bc2d585b126fe3abc1e997f28ea7037c011936d0e7308b411797f68b771ce429985bb102d1ce6387802329a10e86011853107420ce438794d0874312c42988ebb0e7212842d185d12b563abca1683a11052) (ReplayFast.packedGroup 6 0x5c5419888f308221b8c4898ecb0ff2581428787371d8502e60058181000a001c0838eb307da0fc410c94572932545a05ac08f1d6e01ec8f78075072e474475c88ff000a001c0838eb302163b1400585a301c607ec73794391d6a09f49a1937124c602f41998ebd1d96471440487f91d921a4c32e408f80ea00140038107301901d6003800b000a07ec73780751d6e1c3c3f380b480eb008c0078187000a001c083800b03f6023c03d88bd000a001c0838eb302163b1400585a301c607ec737800f0a22514c4cd84911d963b0c371971f1d720cac03a82230e6902d603d88bd000a001c00585a3019607ec737870f23921b8c75a94f1247e173413d8ec124c61242047c1d30b8a3b0203dc8290027001400381071d66038c0fd8e6f035a01ea003c00b000e3b042e88ec90b8a3b1c0fd8e6f1d76023c75b800501c612cc46d80131d8a144c34785410a8a129ca1787851d7e3b0c76582110df20cfa009cebb000a0424be240079d76023c75b83250016168c05a8829117a47bc0038161057a004c247400781723b1c00585a3016a20a445e899b1d863aec0478eb7064a07ec737800501c65ad4765883311ba47bc43d80cb018e003c0118e5f1d8a144498d8a4109163afc37186eb0dce10dc0038013087e0aec2a1839714920a1475c83990736251c75e892f25c64b7476494b90b5d02e605a882923de22f475d808f1d6e0c940fd800b0b46001400780230b823b2428e80b909160584009810d057606fc24940b583f639bc00280e3001e008c05a925b030d02d60fd8e6f1d76023c75b800b0b4600140718397016a3b242e08238816b0c940fd8e6f000a147405a82231d66509ca128563000e4d4443c40b5800a038c0fd8e6f00c202ec0b08ec526020004a12408f9d76008c007808f3012061a047c00b000a032c0c0808f1d8217342ea91b310b9023e00581810322001407180cb03f639bc047882900e6281475a408f917a002c0c081911d76168c0478ec90a3a02d419483231d965fac75c40b59d7621ec00280cb004602d475e80b90dc6516489482d30e0a3ad205cc51d117a124205ac51d117a001407180cb03f639bc030822f122607a40bb408f8016168c00280cb03f6003c2e585d324fe46cca1382d30a225f8a005c00f0046063c05a8ebb0016602475b400b816a3aec0478ec1001e008c0c7818925ea06441cb800501c603340fd8e6f00c20adc19280b90dd20584765810d04da05c4133807b096620a48f7840b05761a2400588090fca487c75e95ad044e16aa05cc0b51d760c940fd8e6f011e3b040078023031e062497a800501c6205205ac08f1d82003c011818f03124bd40c88397000a038c0fd8e6f016a3af41d68eb700f620a48f7840b2542001406680cb0dd23b2c4048b40816b28ec002408f8962003c0118189000a07ec047942703a5023e0078023031200140fd808f016a3aea047c08f1d9607ec7378ec70a6e003c01181890322001407180cd069a0434136807b1066237405c868f1d921a2440495308173129c75f86f9276647e2047cec701723aec194808e817307ec00780230312001405ac10703a5023e0fd8e6f0a6e003c011818f03124bd40c8800501c603341a68785021a09b4bde807b0d1e20a476488c90d121fe43f2842d0eae3af437183a91a6100160fd8e6f001e008c07880b91d82077c7628255000a14c42998ec91d96088c1168eb31d5e023c14081711d8e1a3cbde408f84aa02e476080050a623b241168eaf03f639bc0078023032206cc0c485c51d8d001612a81fb1cde008c0028eaf045a087c7648eb30dfa02e476080b51d6e09540028eaf04563af4011806f28423ae416f882923de276a002c28103be3b140bf80b91d8201bc07880b51d6e0c940fd8e6f001e008c0c78189072e064416f882923de474415d82c11d720014371808f27664be40708ec31d7e0d0c13b8eca85bf07ec73780f1288e01ea11cc2391d8d0a0605c8ec1093a0a0475e825503be3b1405c8ec103f639bc07880b51d6e511c16f8eaf045a3b242df8ec7285a01ec25383a485bf168c0ef8ec502fe02e476080b51d6e03c4a2381fb1cde17142e88ec71d9206cc347896b09663b0c46d8541094e50ba140c25501723b04115822f081909560ef8ec502fe02e4760806f01e202d475b832503f639bca23802304aa3ae41408ebf007a084451788290112002c8f78ec3057614aca10839b1d790a0605c84a71d8109560bf80f1016a3adc19281fb1cde511c0308087243e07ec73780f1016a3adc0ef8ec5105a084475f80b91d8212942594211807a50920f0c21f1d65077e05c97e882ff02e476097e703c23b2407880b51d6e0c94a2381fb1cde05fc0ef832d1d7a02e4760806f0a2a143c7658ec30122459a0f0c0f1016a3adc192944703f639bc0bf81df065a3af405c8ec100de008c28985210a323b147658ec30692480a0efc0b91d82077c76485130955077e05c8ec1094a16fc75f84ab03f639bc01e80bf01723b0407880b51d6e143ca128ec3105210ac9d9417f81723b04007802303be05fc0c441df81723b04007802325ea063c0bfc5d10cb63b220b8c1bf0311058637480b2817302e476280f1016a3adc19281fb1cde511cb5a80b381663b2a05cc48701e202d475b832503f639bca2380232fa207842888ecb01723ae4047834301c2))) (q (ReplayFast.packedGroup 6 0x69c749417f832e067c741416982d22ccc58885e5163d05ee11e8d4282ef0decaf6416982d22c5458341698be22c0a0b0c7af0f6e0ee209fc0db05990486730962681e35e8cbb480e080f701b403d40c790525a82060cea72a3902fe30193c6817b0254b5840bb8bce02e62b484590b1102de1738740816b13743a040b3849e0d4c821904b0e5240e2047c0a5019603fc8c382f080eb140c284807381fe0292032c7bf28e500d6ac387fc80471ed43d683b680271d1c35c8886802329940d181b30355003e1a4943e801703cc1ec400995d610247cf4007847655ca002c7770efe14bc3a0400180120e5c0098eb7000e3abc00080050016472475a98112f91002e0fd800b0002003c002400983f6002c00080050012003e75d810d065202ca004c0131d6e00040038eaf000a031c06281fb1cde003c38780111d7a008c75c9811065e3ad476591c905061c2c1d380088047004475e80131d6e001c75781fb1cde002c7598199000a038c007828b027e3ac4946803500763ad41858a10802300140858ec500263adc0038eaf03f600447374013800e3abc0fd8e6f00163acc0cc8001017a001407180cb018e003c011832524ee0ccc198832b1d763b147658ebd1d720e7c90491db00263ac41f69445287207f475a825f07f60afc34982f30dc63b24213875d2615004e0038eaf000a07ec737800b1d66066407193088017000400281071d760c9c75e83231d720ca476583251d6e030405e80071d5e07ec737800b1d82004c41497ed0b4619442d88ec705ee3b22009c00503f639bc0038eaf01c61a92005c001064e3af41918eb906523b2c1928eb7018202f40038eaf000a038c06680c503f639bc007870d22720e9c1d78d31033e168c98e97ed105100060038eaf000a038c0fd8e6f000202fc0058013284d002e00081fb00ca0014086800b2fd1019600080bf000e3abc00280e303f639bc0858ec50027520c0058ec103f639bc28985151d923b2c38683a08017001c757800503f6144428f851d1d8a509c76580651d91002603d81691d7d00060038eaf03f639bc0cf80071d5e00240f08009017620c44498829117a21ec0038eaf045a3b241128eb10016004c75b800100e63aec002800f284e01d41d383af011e3b0405a8eb5016e3ae4145813e816f0014071941102f61c9c3c1878528263b2a05ac005284e032c06380c5001e0a0c03d8ebf04e20c1a047c005284e001c757822d1d92089475881fb1cde0e8489884b680eb001400480bb105221ec0038eaf044a3ac400580131d6e00040398ebb0196008c1b28eb900ea472c75a407584fe490a004c00b00263adc00080071d5e001407181fb1cde01848e78003007647ec75a8397011d00060038eaf000a038c06581fb1cde008c0438085016e00040048eb91d6249841f6882910924bec0b74013800e3abc0098eb504fa01d441491ef073e0aea03ac0131d6a07ec737803b0171004e0fd8e6f000e3abc0cf80751d76002c0038eaf000a032c0fd8e6f004602d40098225045a087c7588ec91d66509c05d8829106647bc46e80f11d825f4476592e310120e5c21391d10a9903c600280071d5e087c7599427045a3b241128eb10016033406380c503f639bc007913101e23afc0d787850242190a078c05b088200cc13d8287057a173c37192f88177001407181fb29b9004e0098004816b001c757800501c607ec7378087010a02dc75c8eb12a9e478a03ac0071d5e001407181fb1cde041c759821f258d01ce0038eaf000a041c759821f0027038c0fd8e6f00c24992005c0071d5e001407181fb1cde018475e822b00e63aec0838eb30332002c75b83a32686004c75a4073800a038c0fd8e6f00c2001c7578ebd045601cc90f8873122620a40058eb70746158a005c00b03f639bc03a803b1d6a023e141800501960b2a03ac0071d5e3af411581fb1cde018400280e3241e01ce0058ebd000e3abc00280c703f639bc0078087011200040048eb91d8601cc75a828514923afc03a88291092067c9b44075800a038c0fd8e6f001e008c1089261284e1952039cebd03f639bc0038eaf033e07ec7378009000e3abc115800501c60e74039400b800e3abc75e822b000a038c06381fb1cde003c1cb800b1d6e01d4043808900123ae4761828b011e3afc5248eb5016a509c759819900e502d600780871d720a2c0448ec3000a031c5248eb5010a3ac40048001072e001c757822b01c607ec7378537016a0434039942d017620a442494db0b46129476083c31d921a840f840bb83f639bc05cc685000901ce0b791e100e502d60038eaf000a07ec73781071d6606640e48986811f01d40048001072e001c757822b000a038c0fd8e6f011e3aec0838eb3033251ac930408f80ea00240038eaf0456001404794273001023e1cb80071d5e07ec737808f1092067c0b7408f83f639bc414821080eb01d40028ec5284e042c2614075800e3abc11581fb1cde0e5c03a920b1d7501ee141935e80eb00140fd8e6f000e3abc1cb8011820e00447594013909a00140038eaf01c607ec737808700123ae40b7956122ea3afc417925e8017001c15b83b4800f00140fd8e6f000e041c75981ad011e3adc005807503020e5c03d91ef114e001400381071d66042c76280e303f639bc0308013130e47444168eb9016a0f4405c8ebd0442) (q (ReplayFast.packedGroup 6 0x754a4e87dd07ee1e745e28e491aa6095c3e0949f12ce178c43293e5040e38223cec3f3128219140ea949d183e101c50287970f3a200451bd2152d5128162038961244e48a43d196a893b336e45c88d0104ae27624f3cef72d5123ae6dc88eb172125061fd83f326d615dc4a04969a60a48da4b2c4012aa51f7633a958f0fc6203c22889648c0f1f742bb90730cc2181c4b449e387922c1a4edd133288527663e0949e939f095ca4f49cb87962fba4d9d4f713660f345bf49b3879253da4d3cac707922fd24cdc04f0391265e1e58be492771b840f18a968e071ed42df44518fd615dc33a92ed2b1e203c49d841d083e18ec297936b08a21ccc0f993d5005a1c0c366871f0ef504e64cb8b8f02722a824cbc13d026a2bda4c3c473011d25f63308d0a92e30f041e38d0092d715dc33a958f0fc625a69b585da92cb08ec206495fa7ca15dc3f588930bba0464426495d99d234324adc5772db2180c05f88d11162017e02f8eac907720ec5d8824f165d253e83986610d4e4dac4a4c4ad0bb1251ea6b863a928349bc2f0493b8aee19d4ac787e3101e59ac11d950a927333fca288d3e926b2fbc1e48ac0920b17049b593fa8b87170c6ad48ff80be4612478d5c711b34e4446548d1a0e619848cd48cf83aa4ee2466c75d25d9232e203972685231ec43db8290919319f4a1448c5aaf228f43574127824e07e22dac7c90ada191c3f98ddb0b691f5e6c387d71b4d2306ac38e369163051c0aa80328e6b042439a46858f9a1a1219ec7e706790b7607a82dc833b0674bd248ab81ea560a26cc4d92efd22a60439734914f145451b47a98c321ea2117c55f045d10ae034842a88170eb42054171846605c244fc1b927d9227601b96a09127180cb9948918676481a447c5a513b122360ff8996910f01b44d348858bfe4f3a441c7f9284521b63f7886c91031f8cbb5487f810652f243ec56f2e5921ee07f937c90f300aca1a4381aa4a57c2174c38105d121d63e092e890e70dfcb1d48718a2a2232436c7c51c4121a6aa5955a90bb19ec5c3485986fa2de2428ce3b1c5d05ee31c817a909f0ce4a1e484d82b6057c02c93f2908b0894af34843859e0b341cb832123f521063d7959c907f1544679483d868a0b4241dc25b155120d622c85f12e8120ce0ab80be906332fc70c482d82a2208e30c93ca90431f1c70c481b8bd620663e4923c81731ad405c93c92d39205e2b48220902b4ffcb7048098f8e48f23fec67926891ea60aa84790b391df612d85f30d311de616382948ed71efc9da47598d661b423abc7bb2ba91d5630a94668ea7119c2cc47518c2a45b215cd62f05711d360ed93b68d53187c35485370f151ce6216894084431efc11047378c3e465a2e9c6150ba51cd6294800e8ba74e9ca45856f0ba61662395cdd50aae0994136826b101620443ca87e5067610846ea855707e60094b8d850700aa03eca77470f8c121762385c95b13950b5e2b882d726051c261c9815e8e0b1edc1bd837d03e656ba103c13d040d1bf635884bb03951be61a9882319b11bce3798e550e9e3962379c7490e96394a373cee11ca11a9672b8e5d0e8e396a342c6b90e9e1bba32fc67b0c7e18ec11d87af1025197607086790ede18fc31d935b0f5e1eccb19881306ca1d0a32dc095227a0c2232ac76926ed19463f283b72e9a0eea321c4dd2e8615fc0ae805900a253022ebcdeb0bea2c822eac7410e760d0c3bf45d38d4e327c35545cf8bba04642eb45c585da0a522dfc3b907760d1426745bb868a0b4a2d7c1db049e10048d793912aa516ae1b98d2a8a5716ac5e7852b0bc64f9a295c5e50bc61c6c8af8cbd0a56330a2d5cbdd0be22f3a2c4c25725d1160e33a8f4e8ac706048e0825f2bea5ada2a6c583228d14ae3a587bf0a55150e33a93aa8a5724c4a4389730a55150633a8577275d14ae34796208a4f1794a0245238d661e7ca46873c8a3b02d43d992208173179405c44d3880e48ea268c55f0d61130e2b884dd2e86167a047c6bd016a078ca60828500a60c4c04744b78fc219bc259c773101512ae47484a592e6227c47b87a907b9124e7b58f651e523a147a6953d1eb9010e0f981f9047a18ea020c0370082010c7524491803a00b40ae448f81963762245c4f709ea438a055c0fb015510fe3a48d4e88570404a6144118fc2203a206d2f1101d102e11f834508410fb629184e487b3509428889ce81130224a5143d3846a09d4065842087870b645db43af8f760d821d4c6e108aa588a1d3c6cf0e490e9622c8d38874319a435785250bb10e661b996af20e90d869d691ae86af15fc2be9150867f584c3dc433d8c1a4ae219bc75d0fc62032199c64928be18ba196c4012256227421a432bab0e3922194c6672cb10c2e01882ef05ea0d0cab542f189ba4cc2173c02d00360aba16fc53b0f0d0b063ae880c857f05f41bd961c857b1d8498c42bb88fe167a140c6c30e22517439e427786e6054c1ca42718f424ed2133c373277618241f8976d084d097e02b804f039d09561b98e4a84730fc48e2422f84da4d9a111c3532dce22c43c44221826e4ed20fdc02f003e056a0f8c13702722dda0f4c1e9173604d468941e9826e04e45ba41e199c6333c29d8ca48333293c0cc85f50bee37820efd7652ecd06be5868ae483570244296943a8333293c7098a4f0be637a20bfc17f1e4e) (ReplayFast.packedGroup 6 0x2b7a063c3f301860fec00a866d03ee0fdc0af824d0ff221d430285a3018e108c8e2842723e60cec1cb826f06420d243588201014e1cfc07681390326076c0ff81e9164a40ec836872920c903b67a68f3d1e523d947c38f7d010a087408a80f30a3648aa063c3f301860fec00a866d03ee19a41fb815f049a1fe443a86050b460be408986b104de038c08080fb020e51c410d8f3d1e523a1400080ed006e3d741d194eb1092031a10dc4070273097409c8ada81db3cf47948f651efe3a14000822700c60c9c01b81af1efa080cabb8099126e3e1c28888391eea4804ad5844901d9080e27784f729ea3dc20d7c4f311a5044e1f980c307f607dc1fb815f0b464554100808b014e0c5418e831b10f603fc0d780e10642044c1a3873f04063d3479e8f6b1e523e1c7ac8f7d1ebe018c13f82588407064c0ff905120ca40ec83683d70e52097457d41939fee3e4c8149013205e064c63e41138406044c7fb8f932036402c80181932691044e04281ff02263e8482890652062416481a8063087601141d1881e84073d347b584311ec906be0af806900da2604249401587ee0fec0af824d10ea181406185a307e60cbc35386ab10e2123c06e8233046a086c3188085035e3f34a388063022a21140538315063a21ec8ba90e5212e41ec86a827f002906be1f98605049a0cbc35383fb0d56123c43880dd046608d41fb80c310ea086c3188f77150e17640af87f900120e5c3f583bf04a6196488e8f8504063c54053831522261cec8538729035d196606185a307f61fec7c38fe504060444bb88f171096029c18a8857222a42a41eb94d88c632a1c2ec87f9205a406c3fd8009205e1fac1df82538e1a15743bf421b8d5621c4119815f04363e4c0cb8f3c84371aac43882330bb208d410d86a702be168c12981db03d2101c7b5425384ba3dac7948253022a079420496cc84bb04d409b8cfa84a73e143148f7d0aa2177a126c8750c0a1a3406185a307f60fdc1f9825d049a0cbc35386ab10e2086c11982352e7617645438253026a21340af8f3d1ed63ca47c286311b6e18a41e58f7d1b8e57fc2ef46318802076ca7595390cb1094e5948aff03b6406c9e88f9e849b097443a86050186168c1fd83f707e619b433581f70c621ac4475888d049e2ca40ed825311e2057c1268f3c91e315bc2cc425384a612ec43d8e9d04023b7c01b805902b6043c08c8f932b3e250a446c8eb0c0a18c41f980c307f619b40fb866b04ba21d44468ff691d70fcc33588eb04b918c606183f30cd60fec336825d10ea181413781070c6223ae1e48afe91a7143c04c46318cda19ac247842703ee18c480d888d83b635ca318cd7303b610b4809425d90ea181406185a307f60fdc1f9825d0c8a19b4335866903ee34d45148ae91a06289c512824f233e076c68f8ff710fa522c24786a304de056c096917b287a109c81580e3021e16bc8d78f932026406c42f8327080a4664915850f0c61097643a860501860fec1fb83f3065e1aac4388247046608d4b9d8a871eee34d45748d03233e076c68f901b2996097243ac60507f60fdc42d4871acd209bc355485ba7ce26ca426c56f22a6166240ad3530e6a51da3cec2472d811df61e68d328e0b0f3456e432f87f659a4af086aa8187030c302832e87030e04bb18137026a34721c0cb11155604f4573432f87e6030c1fd894e84bb33e468140c381861faca4e8676818752741f983fb0fba0fdc06195d2849b04d4bdb40c38aee1e7431e8645259a52741f983fb0fba0fdc17c8705018609342f188ff065e0e0412e867787ee2a421c0c5e327ca04b42bb884d023217744d983810ce734041e48afc8703101c1c0978b093a595c6a68d4a8703101c12b87c111e20f2443a8cef234a02140eb89a110e10cbe3ee88ff1a7a0f046c9914104bb257c2e893e50aee166402c84432db257d4b53814721ee16fa126c0c30aee18f432292cd293a0fcc1fd83f713b2101c12e832f0b32110c1268931244e256c48587d10f9a0e04b708d9310b238fa1c0cb8d10b22ef2197c5770c7a1914203825d0c06093212ec7970f82200469e881516fd093612691411a790936498890b293e5b8446940c38aee18f41fb83f307f6527432295e52d3e030c5d1963f049a33ba061c3f307ee0fec2bb96d9293a1f7432286270186178c47f969f2bca24c44b993fd121619dc339877d04ba23ac6af8afd0a6e060419e8dc107021d2c3a296391b890976af2893112161df44b993fd080e33bc91387cd049a2ef45c68aab03020cf2126c7452bca095c8d292e90a6e0d343c2879518fd030eaf2896124522764502840719de489c3d087a307b60cbc0618df71a7a5a045d940c3810a24c4485949f2dc24bfc126825d13722e8c06193b510b62232382c7bb0aee1e7431e864507e60fec3ee83f707961c1491189388e0b0f2c2bb879d0c7a19dc32292cd07e60fec3ee83f70e0a101c91247058f7615dcb6c8a0916de095c9128931293e0ffc204890b12e617dc2f88ce714822b6c67d8893028e055446a84490e0a00cc8d98cc48f3b0fcc1fd87dd07ee07544a086452af21e743dd8a3b1262242c4b98a050796290649c8b6f2dc2178c2f893e519f528ee3ce87bb07e60fec3ee893112162504abc864507ee28ec69f8b812dc2178c2f893e51a3d28ee1e5879d87f60fcc4a095790c8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc082839707ee0be4197946f04da03fc2538f37066222448ff8f35080e04c2198cf2f1e7606443c18f33066212d473c4331864a03dc933976e865f0fec1fb83f304de04bc0af80e3238a39e478c8f2f1e6a0684198840523c50c9e2ae80ec864704141fd83f7070204d451b9450863700542f180ed2d0a0fdc0898359068e1e5435184af27ce3caca2b4113802a178c07696850cd619b41f9842702250c5e292842485b708d4213855d26a5044e3f58161099d03b607694ed0225097624e889282635b4c54c411387e603b400a85e3018e044c33581ff07f60fdc098825384b2009c1bf825282630fcc07680150bc6031c089866b03fe19a4136813082270fcc06180ed018e060400a85e30d4e59a4a1585d9150e3ddc292811304ba0b6c12943159a6646bc5bf42db81a2109c9dd425d8fd6203c942841d28421d04b7b40ed802a178c1fd83f7293203b418a866b282904d61fd83f7062e19ac5da97b7174a04d468f40ed87ee0fec0618015020a526412e840705b60e0418b8645136603b425581db01d90c5e1fd80150bc60c5216dc10507ee0fec0618015293209742f182db0c8a0c563558871030a08d4bda42db880e0c5c16d831b0bea0c545b942db9a662dfc573824f05b50c5e1e583c916222aac59381db0ad6534c465425d8fd6178c2b7887d291604b40ad81190bb6191412e83170f820f2c1e48b271556076c5024317880e0c5c573831b953a012456f43178bc6216c18ac24f0efa0b6e20381db235e217c899922913cd09762519414849b00bc00f816282571ed43d981830255092e3f58203089257d423a80a10a1507663f581d8825f0fec080826e820b00542f183fb07ee0fcc9f3812f0496060412681050273005c01080692e25041600a85e307e60fdc9f3824b020a0fec09780c7049a06043f582530f6e0dfc54385dd0cd619a4070825901fe04e40e7425983020734795804d02c5041613686b1020a3caa129d3bb1c960d142138815250909360c087eb0ade21f4a4588f11d5a051c12490f70e05092eac586728493572ca65815b2bea1104449421b8eda4dda0f4c1db0ad60226a6995528093076c255401587e6005430480c700924d4c04481ff03d1080e2ef967d0bb907fe0c087eb00da01bc06b85dd084e1edc66241e9802a031c30480490d4e1ac49a9866904da02241f98755026303fc0c087eb039e04c409c81d98bba064e0b08345108104e624a818100fa0262098c1810fd6109c0b084b5254d04be50583cb147d026606895f5013103fe1f9960d07f60fdc07f8891084e47cc1a28e4b06fe5e7cac6831e81ff06041fd83f72d8e5714ae5888702c65e7cac68019109e0c7a072c89716d9029e67383cb1abd022600a860907ee029a024c3f301860fec00a80c703ee0fdc024808901ca18249f3812f265203fc979933b20361b9caa4840708120f2c673412f8c125bcc7fb91e7085e406a07fc181265250ac2ec8f771bfe1494ae59441095e5e3a072c08907e6030c1fd8015018e07dc30481910d1a168c80980e5072e06047c9842d0866406c7fb9329205a1764543822d1c96044c0ba83452052214c2138519120e5f6a072c0150c12031c04483f301860fec0fb9013085a10cc80d8ff726524bca063c6092ed9029e9f38a9081130054304808903b2029c00a8609018e59a40c8868d0186168c17c85d9022604bc186831b062e07fc19080ff095e039207fc19321c903960ea8f95027207a413f8131108a3f8c7688e9501ca03fa098c84b10a647f448382db026243b20ffc55d06c5076605380150c12031c355966903221a3406185a307e607642ec8113025e224419d92850f22587a097d0cd218e04bc7e040a7802a1824063966907e6029c4a481d98302288c96c9285084504e68538fb5025f08a40ec40a7802a182406386ab03221a3406185a307f604bc0538315085a04e20f4d07f1f4a076631485192a7621120c9d0a320fa3f6c13f97a1108904e687690e5212e08a431485190cae240448192011152211475491691f9904be00a8609018e1aac0ea81910d1a030c2d182f9085a43b4114812f1f9a1764422811310a6439448381318c52146432b412f9e1606440c091e5037a51c404b8ea882271cdc2ef40ff810a18a428c8da31cf6018474a40c78d4619a43368049002a18241fd83f727ce02240e681d100d201340828163004e00bc08e80e10cee02663f591d92f6102261fb93e703022a42024c01507ee01240c091b51521012630488f10ba61a8c25d81d0808b03945154015802a0fec1fb8605291621f40ad811911e2129c8da8af3151d005612687f910ea181406183fb07ee0fcc17c815f002a19b433481f7018e01ac2e880451e7a3dd4042806701121ac41008f4d014e0c5418e831b10f608747be8f5f1eb23d947b88517087a0c8c13f804901e6076470d408980ce0fcc1fd81f71e7a01ac17c848f0d4609bc8b49383084e3dfc07181071d0a51c400085111eca00dc1138327035e02641018f7c808b0fcc1fd81f707ee057c3fc813901da076c8118045091e4e0c10d842728e1011603383f307ee0fec09c80ed03b6263c0fb815f0d6208040538315063a0c6c07f80e106423fdc814901320164004079804504fe044c124812f0111044e033811315ba092c09980888227019c098824b011103b60f48b05027a) (ReplayFast.packedGroup 6 0x109695d83f7056110167df842d1f95100e63f835317b90fbe3c2831a87d714543c2854487d308acb2643af83720464902818887471ac411b86a6870316548b243638d721d1c6a04359a55a1574a2d4333901e1aac39a86a686635634bcc86e0865f179c404432781ba1392191c26d02190c6e7088e451c4a179470342278d960b9439e422585ba404a10ec21d044a087c1158fee843b0c6c10e82271f310c6e7c58f8880ef067c0cb8e7e80733c7c0d38e8c800301dc44e803900010c56a9a83ee8623294c8e983b685b7179ca47429d810a4a7a12cc7250962457a129c23b07d6542a0f4cc171886319c6288c05186a103c32981e884a313c4396424b80d20134ba442499b9e2fe2103c5770bb507c627081f083ff1454b0441f18cc618fa0d0c3f9063a21ba097ccab0a5632ca08ecc05181e17c45ff41018de61a92061c5a50b4e3f2205fc5072aba140a053c7e50cca203a02fd73d0f664ef2024c61927ed005e30c93f4802b017c00a801707f6030c053812f07ee0fcc05f8db91c56076c1e483e916661fac0248df7191a04f408088a11146238c43288fb0b1a4e5c9c3845509ea024c26585091ba104060ed972711960ffc2178e49101e46bc3228d0910bd02fe00b80c3014e316405f81db002e029c1f98c1e817f04bc12b80bf040e219c3e087f6817f00541fd80a707ee02fca2b8049152102fe00b8c3f014f04bc1f991b5014e02fc0d083c9023a04f4080979110c64f9c47185e3136106be262850a834351bc1fd812f07922a6a05fc0c3025e51bc05f40a7818600541fd812f014e0f24a378b22814f46d405381a128de278a0d0c13d0f824f9c2f19474832b09440ca412fa93a04ba0cac5f3233d04ee0ed8964825f0fdc00b8bf6824f15ac0ed8065276a1a441b0411da8de2ae2080c3c927ce183c55a40bf87922af2053d46f07922a8a02fc3f707f62d141e4805f28de2a6a02fc3fb16b2005e1e58016809317fc02f88d5017e224c77c84a91e5500863068181039a0964016857b023a0cf4b3b4017879a029c00a80c307ee01243dd83f3002e2b6c56f812715c1005e053801501860fdc1fd804907e6005c080808d0032009c50b8ef9141628541e3825703b6281c79694ed02c5005e00b802100d201ac13c81c903a2180c0b14101802a030c1fb83fb00921eec1f9810119fe33f41e38ce7017e33ec2b585f12769049e12b83608203029c00a83f70fde04041fb80c317d6029c02483ae817f15bc05f88d50f52119c12488b12bea0a3c72540a787ee0fec5a24049802a0fec1fb83cb014e049c0248b44824f1fbcb4f85f12c85012600a83f70fde0124080c2572d3d012606183f70796012408081db17d5040606183f707962fac1e680ed0fd6029c1fb80150796030c2d183fb07e60404139812f15ba15ac09d8333172a049c322880f083e07dc7fb84b1098e12f42608ff31d363fc47fa843907b1049e66589092dc1040607680a7002a030c1fb83fb079604b41f98181024e06543f7969f2c8615ac1998bf9034209d408096de834308d4b9d41958c1a3fda09ac86b0539049e09381f704764eea097cd1503e22b82076c7ef0ced029e0968f5680930fdc1f995d8808311cc0f1401581860fec1fb83f3002a0104a4c8049014e03b41e3812d291657942f181070782354c6998b7f0227076c4b440ed8092029c1f980150bc60104083949901860fec1fb80ed0782354c6998b7f03b648dc45188a510ca25ec18a879d27f903b61e38048814f01241f9949907ee25c2024c3f700820fcc1fd80c3002a526405385e3020e1b9c20381130c8a01241e58b8d1b1a076c07688ca809333b45b6804919ed044e20385e3020e108c3558247022604b4a45812f01ca04f4b22412f825a522c2f186a719da2db467b8ceb03b617d42c38ad9018e07dc25c90168227044c6768b6d075e33da089c85101ca076c46c91ae820f1f8c335880f28ee041611a840c81ff23f447d88a512f2279a076c8a3114a23ec4bd965b0c5d018620081e8808303b42ae80150bc603b402083f707e61a9c9a9866d02621c5ca2b81812b8a1c041914041a93201040c083f728ad010607687eb002a178cb42866d008223c42538a8e80830fcc1fd80150bc603b419381ff091e0b6c99d83f702be03fc08287eb0186168c17c887104a609bc09786450cd24ca40378113018a038c07d8107077e1e541b387b50496129c3a287810e820b541889541063604d40008041065e101420180611d0639f47408e770a1e258a030c5e300c206840ca81af1e4d0cbe73f81a11e3d0c9e9f180ec86372ab40ed8b2883ff03b40ff855d018e03b400a85e30d4e1ac4334826d0636044c1a3879483ff031c07680150bc60fec1f981ff2d0a19ac994831782620ed2129c0ed0fd600542f183fb0bb217743359329062d07fe1f983f707f600542f180c72de607fc12940ff802a178c1f980ff0bb219b433583238fd617740b081d9084d0c6e19c94d0862f0fcc0b08131884e0cec50f40ff81fe00542f184a711e103fe00a85e3064e1ac418d83f307f61fac07696850cda19ac32280ff026209bc8e283bf06ce52641914131864e0c6c00a85e301da5a14335866d07e604c43ca923906365712098c0150bc61ac41f9866b1122571207fc0150bc60c9c358831b07e6030c1fd80ed2d0a19b40fb866b062e)) (q (ReplayFast.packedGroup 6 0x14540ff8225010a04548f8884310a603d44639047208226ec81f4225a02208947f641ff83fe1e144f541fd8d1241220b7c1672d8e4a0c1cb8745032201a422988b10066043c08d8bab043a11040b7868903fa214c28c8b55118e36cc16191052312443a161c7850ba643320fecd0518c10686463888e82e7076c4aa4141819e0fc421341118e920f8a075c3c71791020e14180478e2a0e4c1584003898e0a0c21295a32ce657cca798283084a57cca3695a3009e0b3406591ed2e060db43678191072e59ccaaf806706aa18bc02385a90a3e1314390871f0202020c21c931b117e230c90d88b922ea236c318817302ea000c058822b08c23da47b085f107d5020e212804f05060b3406591ed2e061c7c39084c50c5e011c28f806706aa16a42ee95f328da0db40c883212ce6557c25f8111054a06840a08f01217242ac04180eb0585050662786f925290446ad182832ce6059c0a040478c5e1094ad1804f05060b3406591ed03220e5cb39946d2abe019c25f8047098a12d487990b721a63dbc84d851501ee04441f440478c5e17741aa84252b46013c14182cd019647b4b81819101be036c1cb967328da557c0338167097e011c8f884c5096a1c8438f81fd039a0fc41fc82a5034209d428586a70d1610dc86d90ad212a406478487850c720bf42458ca2886f53a49b48f39021e28f20fec2832be651b4ad1970306da59cc0a0c1610b3a040464b95d32c861d3c3a485e71c39011e262885311ba212c45c862f0bba0d5414184252be651b402782cd019647b4b81836d0d9e064406f96732abe019c25a804721b642b47b380f70f0a229c3188ea109de10dc27390d8808f212c45c86cf096a1c8438f810102823dcc2c380470c62118c21b843b09de139c87f41418456212c42388b92402018c28a86571ec642340888587008e506c0a0846301d607f427780f91e05195e42988dd240203dc3c283eb11e617ac535462f86aa0a0c21295f328da568c02782cd019647b4b81836d0d9e064419080df072e59ccaaf8067097e131425a862f220e43147bc90e1214243d407b81110b0e011c11583e902de124c42588b90c62118c21b84ef09cd18be2d486570c5e435c85f909d21f208ac07b80870a22529232bd77102ea08ac7b6462f8872212c42988b9118e18c44dd8f828bbb0a0c21295a3009e0b34068806702ce01a425a853d8fd61774a9687b703310d5614184252be651b4ad1804f059a032c8f6970306da1b3c0c883972abe019c25f84c5096a1c7c29e8355252914f6af9967328da446486790ef1f0e42a4885851101ee08ac088808710850d56b39946d0c5e195c28f822b0a7a3dfc86590a50222021c1aa88428a7b147ca368785211e3d9485d80870222011c21c884302de14f442588b908bd195e8738785216118be88187852181183e8bb98048ba742f44dd90c28ba31ef43df8dfc825314ac094457b8c22168228dd12f0b3d066668796d482d306640b444498892412a094c1292379146628c85a90636169c86191050f0a443228cc0630a3616c488b902d223a1464866451ba206408c88590c10a3302140ff44a9895216c42d390dc8953437c2d490ec87df30041e38c4c87570e746008c0f0f922ffc2f38dfb18150c1e3f4840480cf019c38f84a880cf0a0c21282cd01be0c1c34680db2b46174c3f287eb0d121f7c3d687b10f5e0eac19080d12be659cca36955f09e6131c25a84c5097e019c9f9865680cf1c941b6868d0d12183c0178453062a46f42748f9509de5cf428c851b0ba218bc1f7808700ce4a0c2bd40678d1e3f940338fd88c1f1a34034860f0caf146c317842d0a3118be7df868f1f81183e458859c8ba70eac1838283084a0b34af996732b46131c25a85d30d1a037c06d81d9101a1a221f7cfb31f6e0fbc7da45d38506013c27984252b4659cc1d5840505560c1c34682cd01b6557c03f84c7098a174c1fd82748ba717442e98b5508623e8a202c37307710ece39083b906e60ac21d5c3070506109416680df01b60344af9967328da568caaf84f3098e131425f804f00d248d40dc83b3075605e40c09703273e00cc29594fd095e0c54409868d190e3d2c6de43078506109416680df01b60344af9967328da568caaf84f3098e131425f804f00d2183cb8187210db60c1c91a83b3075605e40c0852b00660c54a7e84af26ce204c6438dbd1886179c6324307884a568c02782830c1e5c0c38f95f328da0db43679673059a557c26384b5098a12fc0c9859d080a18bc7de8fc11e3a3eec7e280470872161c23088b7117a0c1c61e8747187518be07b862f1176236c1f5842d1fa118be216862e8c63161c02384608c5f3c7c7e48fcd1f8e011c21c96fe8c1f0a0c21296732abe13cc94181b90c1e18a621784331f71183e7cb842d1f31109602784248ba319142e8869115e917462e88fdc8ba73efc7cb86951f8117463498fa08af73f847ee8f911faa3ecc79387fb0b0e0f5c6d8452b8f72145e2bf85168a4b0cf42bc96308a373f8c7ef8fc307de3f9a28ccfcb1f723f341f78fd08a2f15f4019450f980e0f1c637433f968e0f1c5ac4129805e04a419f44f3809e47b40659459084b0a0c38a842480cf019c0ff44cf8866418a257c80d0d1512ae2f385f1188512a6027843c8927144428a850f2201112616e90c4888352c49b3443d8506) (q (ReplayFast.packedGroup 6 0x155c68586b109aa03ec10b80bf0767007c8b543ab8d865b721cec6452295002e0059008872f222448e911f0da60b54359873c8017002c490435586e252aa190c0692f464e34b1c430786820a4c158956c843b4cc410e897e85bb1eb416042c3805a34ea158c7af2cfa039c99a4279815a52b402981e284a319943d987ad0c761ccc110424b8f7208b60348f24845701a43328ee506660882112c26d2dc50886332880a843f138432e421d8d922a32109c769299d07fe4a282de83fb199435541f585aa0c120f4c6750bb507962358598834304640c4419dac6e062209cc43908b904a62b4876a822f15ac11040d98e8e082a06bc77b101503563db859e80df4fa410c406d89523f3a035c4090a4d01a606c83c7138a04a4036806b108201bc034861f2e1e045a034c12900d601b4420806f076a03641e587bb01ae03540348bc103a204b4123819d2a220eec08b837b027209a450484272f7626ac8ef8361142506763f2960d07e21fa4094806b00da210403780d907961eec08b8a1b02724efc22a84772c4a2862037c06f00d61834b6440d981b227c2094c0d9025206741e683c92e1e28820cec0d90252268c1e5970f131905de30681d0827301ac03481d104d204e2094c129078e0f344c8412994660f144d140d980da01ac06c9521025105d67dc8115873e420206cc0d501b2457c3ec8623022a1914a87816f87e2103206cc9c50e361c8c4f4806b00d20f141e09523138226140e781d101b2053ca4c827881b327dc06b80d90efe035421489c500de10244ef89d30e963e9c5d790e082532104b888b7b2c1a547c8af41158c3a16b2087c4a91f9903e62b893dc81eb1ef4b1240f38e761d041a195d6816309443c340af883e5cea043c4170581020e5d68cb90bce32aa033c6092f2d018e0fa8bec808f0234aef400d8eae574a005c88b2115000e0018321084a5162001c0030506013c00580472ce5002e03381670506013c005946d28ba1c5418382b080171314001928309e6002c3229367096a019c0b395a70322131c25f804f050601a4006871b0dfe1c5437a86fb10260ac40ab814f07220c1c1f891c90596034406d852b0252018c0418087073a436a031c08700c602bc34981e9067d02be1ce904c810f16c41f7400d89e612d4033800b045a13140018191098e4a0c25f8283009e01a4aaf95a3059a57cc1cb80d101b6043c041851300c616c4006817501ee03d44299047034240fa031c06301ee0792031c513045a018c08a9027044a3fcc8038785010e4562041c19103fe0b0c041843320bd020e290822d0b6200340ba80af01e6214c9009067118e0d52005c4b5098a000c2798191098e4a0c03384bf0506002c2778083084a557cad1946d059a59cc05880f9058603cc216904e821f084c0ce40f981f2043c0bb816f0866432a0bbc42f21b505be28f85a9001b529400685fa821f419c82b905f0a3e10e424640f9843e08ac82740b182ce07640c980df01b603443a29283009e03e4058821f045608740b79053023618e40bb40f9872e4a0c07c80f701ea411c820903f0c1e26ea07cd28302ce076406f80db01a2013c07c814f07f60aaa07cc1910a2a0e5c08a816700c6013c03480f9033a21fc112891323f61e1446b810f0a8a1a340fe86890d061f949f984052b1907f67fc902d115640920cec11b02ee059401993f307e2093208ac0850c25039e31a852d2cf9020e00584ef096a13142798191098e000c9418067097e013c14180830dfe1c5437a86fb0562053c1c880f9022a446c88c910720d243e478987b90b52087c21c80e709ea17ec888850d0c6a59f208ac115033a0b7487e84f71e2d067687a84f71e1d045682e84f71ddd020e25a84c5000613cc263928300ce059c25f804f0506557cad1946d059a59ccaf980d101b6037c0c981d9022a07fa005c4c500064a0c141804f001607f40ce80832ce657cc0ffd0eb085e41a20fec00309e6019c0b3804f05060a5c03492bf28ba0b2c8e595a301a2036c06f871b0dfe1c5437a852505625d640ab839107e214ac25790f110260eac2e1419d801607f425a84c5000613cc263928300ce059c25f804f0506020ca3682cd2ce657cc06880db01be064c0ec811583fe0454877843120d9045607b8397032205bc08a811b02ee18e483782dd221905de0bb83152379045607b8167043a092c08a8511099d045603191fb243e04549009027033a3fea125c087010a403a0b7c1672d8e0e5c0c8806908a6124c12580330fca043c08d821d088247ec344816e83ff112486741fda8d20ce438c958483cb03d4820400b80060a0c02780470e8a1314141955f0f2a002a0b7c087010a4032005c04f0506019c0b384f32b4659cc0f280032d8e4a0caaf84c7096a0b340ec819301be036c068839728da1d142628191097e05bc3f28813049612bc22986270c7207fc0b3821d0586002c2198ff483cb1f7c1d9416f898e000c27995a300ce059c25a8283059a07640c980df01b603441cb967328da557c3a284c503224a0c25f804f0e4a0db40b781fd0d5e1a2c3138639043a07fc161800b2056408480f8ff50b52147c21c80f30bf5002e0318085022a47c442588532402215c46381e507c6147c1aa800b20cd0f8e84f83d721b50d56031851f0b524c6c00590568587411421790ae83ff59cc0b3821d00c6) (ReplayFast.packedGroup 6 0x9c63cb827093ef0a1450842e980520ba2458c8b12e2d27c61b996768beb27c42f385f515f127c657b85ef1b55221e43c84e701ba059444342538f6e094c8ef49eb888e121602c848490eb1f8443a447988f24efa2edc56f291621f40a585da90eb177443a46c58d8a346a0a0c0d1028127a63db905b05770ddc3c282bb0a41279e302810693c71994b718105820a203a4c8c3c7132111e623c84670f0a118c9ec49df8ae612324adc59f0552256a131c665096e533c3ba826293b318143c849d38ada194c3a649c5805e139a4e0c353179d0b6e16d8de70bea2c724ddc7e1045526e65f685f117cd26464dc89911ae126e62f885eb1ad926ce99d9399250926ae0e9811903a1268e2ff93cc934311c4285475388f2015c2d0460f8c32166c30c87530c1d26462f38d80918f231c2f88e14840b3d041028ee31fd1263e1e38bfa90a75afc429495f8f8e257a4c6ce030be239024c2c3c71b1d2286b3388a0930315dc9fd863b26d659ec2ec497988f2119c2904243848608fc2ec497182ae5c924b1c1f71db5257e3e487cb1b05251e3d6894692b70a8c23146278aea1232129c66504a6203a0f3c62703ce1994206494f80b205723ffd26b0ffd0f861b883e09293244c3f286130c2a03c24a3c7b30cca251c1104945883e48624a1c36d261e25063b784e4927354040ae431d88e60c74afc4937824a0ee2490c68f0cde0cca48fc7e50d2620341a383be8e1f06043874913883a1d9ca794909966237d42fb8b0e91d7118c4754907800a0db2481c1c50d4d24069fc92950ffd23fe2f38c4691fb30f42f38c4a91f306e442048d58d7e1b043c248518f5a1ed43d985bf0232062406d823f11a912ae255885091eb1d4424648f38c621ab2382c3cb0e0923c61e68ab891d7183cb7548dd84ca072246dc6bd2b952366a3695f30e79235e0c185be91ab1b04166802291a7481c1da48c79bf217ac6f548c396c6093c12b8b2c917f123435f8544917b156c2a580e09177033406e8274916f463ca8046138fca107c309405587ea0152458c8b11bca17bc58548b18bea179c58c48ab8ad2322a454c4072cc5229e6e98de4914704f43b547738c324f943b993f291432cac2f88b08913b0f34553489787963492448d3e52af65c749b58a3d03a10856a4f821525d1223e018801f055d22363dd949e910f55ec296887890ff0a4c39f487b8c32073243cc5712e8521d623187b8848b0614122487396c22faa431c0c9019a1a1a42fc41f083a153a42dc5710f71215e12b8b4e8a9f153c2b080e090a7378c6f84851986217ac61a484f82fa0ed2426c41d01c1212e1738580882b104c20a80e0908f15f42bf84e7147a18fa279c01f09e51e160ac8784908b11fc2cd859908d6183a23fc57308c6183c23f85a090871b1c3d986c50c1e166a386c70d0bb11c1e3d987070bc120e6b91859a906b465435845d78bae179c2f78b12903f4aec39b4815896e140434747fb823607e23cec26d001d1e4633583328f0b052c019468f8c3e1a94245868e8efb1ac4355866709151dce233860e845f4cfc117475186fe5b423a1c77301c11cde43996788e6b19346ce45798af2176a252c40f234e19240ed84a48e6705141ca45fd8bfa23c2396c661040d1cae2ab86b08e53178cb60471785b2359a37fc649244d1be60ab94ae8a470b5429146f385aa1d0a1f0c2d907c11b9e12b8121812a0482369c7bd1fd518ce2c993ee843b1d7410e82c0860f076c2b6830687c313342b681db07c218ca352c6712c291a5622a812d27990c1e47c8ffc843b0c1c10e4693ad2e2032348c9171252353a347d75d01c11a262b785da8cfb115436b467788c6166a199c333101519ce3f085dd0f71197e0ab93c48cbb032c8ae46598df61bc4ba34657902208d49ab463984660632318c0cd01ba09ba317c67d01c1189eb4791bd0c2719c440744b38fc619f4259451b9d16411a280c41d2de905463ec83330b1d01be8a291d31025001e2068007101d0156b5c875102a2185413485a10d621aac02a85010c6e01ba034c0690a35011e03480468a7b01a429e452b80d214aa28bc0690a2d0cce0348332833301a40cc452580d21492307c0691161026603480988ac701a42b145fb80d21caa1abc06906ad06ae03481aa84c701a413145dd80d243da2edc069224d0e66034839881e301a407842bd80d20af22e9c06926bd003e034800e8b8701a4a4845ad80d25ee22d5c0692ca516a6034939e84d701a4135426180d209822cec0691df5151e03496a68a8b01a42d5452180d2584a28fc0692275146603495f48a2b01a42a3420980d20822288c0692ae9143603494b289eb01a4a6144f380d221e2277c0692841133e03491fe895301a49c1449380d2459a246c06922a1038603480e0891701a489b403380d200ca231c069225d0bc63648d1a85c719948ef94950c7d087e034875d28fa1374178821f08c6197c17191ff23421972231c75d09ba0bc4a8c82930f5a11861a082c0843f01a406f80cd01ba087a22ec75d2596202c3d787ad0fca18f41b2897e84a31d74332822104a24b2c3d787e512fe0d948ef444983aa563a220d35b0c7d10ee22c93db121624fcad88d2d05bd10de22c88350f3e1e8448f86d0886323d49e04425825a4f121f5c28512fd0fa63d887b506ee0b048c5897e876702fc1d980a487c7)))) (q (q (ReplayFast.packedGroup 6 0x254c4c887f2919b4c7c52483c7079a2bbc2f58aec843b1d743f188cd04392d8e3ae821d843a202a5b0c3710fa21ef43fb9227295222943228567194e554a5a7c3c515a9147616a81d50a392d265df8b931c852d062ae861116492a86116885a81d33a8c823906d206a418407497ce9343154c4d0493d8d7a0a54550420b927a082a40bc4592b6a5a7208bcaeb022d17a62f488169673381465a8daf2a6e35ea02ec0a100b92cc616d901c965f2cdc6fe8e2d1b765bec5dc4b2d965a39fc0d68f46965b069c0d28e9e826b04d44154b2b8c3e5d7a594c4b90d612c9e59381a503363c7a593cf47032e3e62592c3a304de1ac2591c1b103463e62590c6b314a91486b03959a8907120c2904b1fac961ab210dc6c3043650dc3a04b1d9b320f1459b4b1b9b760b6466a4079807601e2579caf31b512c5622691711a6104563148433022901de7cc839f206500e603b803895e735a465295371bb928a6afb8e528d9338145148dae86171b241858af2961b032c066877e80132c340044b1384da0742229c4e308a52b5e3d68afe95a3280c16c8a3e81e7078c2ce80f2959f361ca404acd95ae2b345688975159d2a767fb90351f422a748234b11878a3692587c169190d2c361e695b888f3118c23c4b0b8d6a2952584c3c51ad12c165828b96836706cc7e6819f1d5106ce0d181b31d192c1e3a0821b05dd2c166d48d690b5e3732581cb03035a066c7464b039f32067c74f4a558f7a295254fca77153d2bfeb0c873a95fb1bec39e430796762aac58f8b2715fa2cdc580830715a92bee597881b16352b4e25084c8832b2b4c5b48c9b196633340ca8cc6950739646978e4e874b290c2f88a85074a2a0a528ca5114be2a242f28a7095f30bbc5354af789c6546a4ccc5f70be2266257ac10122392bce26d874095e3321431e4aeb967238042f98e3e822f2ef459c8e01022e38c2574c4591c0d2b9e383857891832f0c7038e351b8a2cfc0ca8e448657561c19588c10c8e38a2572c5bd07752b8604a830895bf28cc63d4adda50a14a44d945799de215e40194adba9ea175256cc6c315e12ab635d885094df29bc2724aa9a8ba4afc1b64aa781a25162551c7bd02252a860f1859d261d2a76192930c951f55f45334a8783ba512253ac7bf0cb529ae002873c94cf1cf439f80910459299602c8938949f293c1cf839b1f99293e7d790829493257c91e401f805e007c0ae407980f2077414f4a418f7e361251dd1cd1de528de06f84ae946730b42668c5894572ffc0b58c3094530b6465a472d8fd618240c0872c944f1f9411546ed9a16155cb8d83a3242d169635c874f16e216943764a218b4216642ae8e7306b20e8c8dd40f18c261f94a3c891301e1287e30987e5143e199411084410a5e139c171802f03e5287e20b80a694171f9411042258c2612dc280851f044a03824c6d4170bba16aa2acc7c70f8a2632138c271247913c627884f71e2103561e380d5181503b61f88cae81ab0354657855901da1eec8908931127e25cc50591b10f8a1d249fc8a1b885a1e224c0c3f7142515662ac83c70fde28a491e8a1b17fd035638f80d48ab30354076954b195e15360ab9788876756fc4a64347a39a02942ac86b0820f0d1c40640d58fde143c076954b143e32bc06a83c70d6e57dc6978455052e0fe40838a0b07ee0ecc4c08a2106ce15343e291b08a9b1eec2a6923c94430e540a995f9042e46fa4c0cc911afa391c6bc4107995e0fc4aa583f90f762584914894d125e57dc0768a1f0c1203541e38981002a041c5108459191e358c6aa8b831ad6076cb444a219ac2355c6488ffd1add287e51480d50fde48f47a98a1b8bce0fba182c5e7247903b61e3830501da17c460240ed81da0f1c91e87c70e2a3022076c3c70fde03b408e8caf078e1eec4988953143e252c48d9009052e0c14aa583f912161fbc91e94cd0f4228a43b5860d025a0e543db833f1812334c32296e118090c167a980ed995e286c1e38a2101da1fbc08e40ed878e32bc0768bfd078e48f41f887a30f76253444483f9131e2f245a382d928c602542168304944328841e3954b195e055c1fb83f907e228ac2f193e5144e2e146b28c931b12356426681db05b21cc2513c1570bd622145134a2baa9632bc91e883314531f24513c7ef07dd28966c284330f1528861e380d5143e30145fe843717fd287e3f7850e81ab552c65787ef0a1e055c69795f7052e115406a839488fb5e340ab847c9437552c50cc15700911e5e477879683d315dc3f181e8942f2464456897d8da21e942c644d58be21a72218c5e708610ece304872b0aae25f4685826d076613524c0c66107e2260250ac3651021284e30f871508e620fc2a895f92766284643784c8919f5b8446795c6940b094c3dc481daf1a5dec23f973c8c4f4ecc264459f8cca533a20dc6b70da2106c40e447d88fa235450286270b3d282e1f889e694131aec578452188de148245bc8b702b919fe302879101a626ca16fc74705bd18be33f862e91ab4ef4bc688d52a7d0aee3db82ba84c73b9413149d98fc62762383c7ad0e0d1e463f18790886f17c421b47d78f921f5a2dac5eb0b6905b6296816c84a71ec41294773935a1dca336c5570a15019e3368066870311141c04a07807655ba464c7e3119117463dd85d0940b15cc82d48318be220c23cbc7bd1295) (q (ReplayFast.packedGroup 6 0x31fc6328c2d16b230fc12b8a40824701844348823167e2eac5244061872a21a403082e70e4a13d42ab812313c62854b7141238246187c1f144f5872a0184392888f05ce13d4332825119a2296ca8d44f590d20184392812309bf03541f040618e3e01821f0c3e117b901861ca829700c2035422dcad718fd018643483952efa4fc4030866506ae13842a587710bad01864348a13072a4fc4265977d0d7a21a4bc482a90f36187c595802f09be1a94070818f0ee207341b684f51022191403087bb07de29244b3845b11f644925d6cc7b2bee31ba5d5c4ab18ca2ea6bd38c4c915731bc6268c2d115630fa5d3c75d26621cec3d68460946b035451a8bdc96db095cb324a8d8eba154c3ca969324921a0c965833b26ad0b763ae8b630f5a25fc39d8327259614b454686830062036c1774123a8fa1d745b685570f2a5a4c8df868f02460b74b524b6d8eba2d8c3d6855d2c1e1e54595835c967f31646328c4d0c8e01821f0cc5918f62d646268c0f183e0f84616406198b230fc5ac8c0f00c2307a51acc7b187e303c60f82d90f7e28d259bc47717a52b5e63d8c7717ba307c009c40300252a3e1738a8e942b28f459f49f789ba4fc22a5ca1506d907fe0ff8eec87d71d742a582e7111e0fac2a989438f2a0c64a1c850b00b6299a2a5c75d05461af41b6854b09be2b5a3cdc943151a27dc3cd881080d30a8c154847700d10fae5b189ff0f5a0faa597d071111d2c6e06a955a8a9727fc2a5897f2c1e50da4d7c4c9135e2c92582cdf708b23742344c1590d11230e1ca87b9052e2c82196cbb91c9e335458d8e391b76366412b8353065908967728a0b044a1da450f444b8d861da498896350896160241dcb05160103e62b880f9135a2d743c2474790761d1c4614717880e1c5a544c64519e125163f2894493d3007c2488b6c8b7706841dd410786ee27a408385ba8b5f16bc59b4a5f92961fdc5978966824f26f452f8a3f14fe049c5444a95929a1fdc48e88a5152929c65388a5f14a204a2534cb730dc116262e8894d123a2e9c3fb88a514d21624a058e548b13502c5de8da119ba38fc20083530b1129a66cc851d14d12e9e6e0940b1b752e9630f8456965f238c47d88a5165e2e945d18ba928122eca5d2cb4f1716049c0ed89651b252e2e70694091c552d3e6f48def2e5237da597cdaf1b6a50246dc4a95969e2a54a058bb8952b2d3ca058dbb1b3204ec7164a5b88824e5431f462f92961fdc47188a51672296c2c6424581c218bc20f8244822f17444798b8b022d23ce59b8a95165d13b6276916b11e52e7e30893f708e218441a395f8973b1d1c68b4b3b977e370c7198e052df62cea230c9a508c22de232bc6310cad2e6ea3e86cb15dd195e247877b0cad2e56115866503fa1ebc43882310c792e3eb7c877a8baf187c59585d6971b134c7114a6f94de2bfa5c4c7bd25c12de63ae8b7905812d3e6e08bbd1c6204ec6d04ae995d2377a398cdd71c9a36ec5dc8e2d1636076c26687309243187c4904a699c9a36ec6cc8a6919a92c6e58d8e4c9613114c019410591760412522ce1f1c02179471f48878e821cec3b8943690f3221c65088788dcf09cc096973f0dce29145844b1d8fca0ee4beb880e96232a4c4de8a3f1406291c76b8a7e948b2c743de8b4f16220d4c3c583c50a76364a51ad78312c1288e3a28d169283299c4a087408dab116407a45bb944629144de8a3f1cca28d2169c6d528621ad47294105a2c60412083c2d30b76041a5a7cb4f193127164e28a3c970f1a8408246e795aa2c0455586e7166516be5dc8d991c5a16bc6dd4b858f5e4f625c1c747290d2cfe3d791de952b37f42f98e38945303d451449a5a28a474c40640b381a2034c4de89a514062a4c54a877b01652c465888b3e97030bbc8c580db01be1dc4257881296f7544c407423d83ee08ec11e880e942b285431e4327a3160d042108031064d137e26f876f0e752de6993880a96ef16543dc4b7589062e725b9c4472a9920164028a8d0e75229e9ef89530fe653343e488a696e31acc9d04b6f8aba4d523e5c7bb12ce48f443288e70f421f1c3e54b6d8d9a58425b4c1410045114e28b845289274cfc3458493109d240e48186ac963347d4b5e863c93ff1d744ff8b630f2a1eb4b51897e8a971d742ab854b15ae25fc3d682c12ea6202a56bd4372316036c34192ca93ff2d8c1f68ad693fb44b43c389ff0e8e27f2539c5e30efb19f42d045f589b21b34a6445318d621a9c2648531259d175e07082650ef9172e1b9814516320e5216dc5cb10e1082e3f785d70bea29cc16d88b1297e1d2c1054b358c2619ac4384b1982f21d4400181ce95df08b40198ca10e761d043b882ee95db4e4c99f8b2488d711ac650807493c3278491e4aa1935a2a82518cca9247a1f1c59a49e18f8e1f241e68b1893631e7c52a46ef8d6a1bba4c2c86d24791e4630487908f97162c5cf8ded1b5a5e446f9464b814e184c3328a0b083a4e24220445b878e116a313c6270a05116e6b785e71afd115e12981fd04560e5419ac7af26ba477a14cca532ead04ce06a8a490a821eec498894b247a22bc48588e30f421f1c3e58cad1ba627845c48985192a28c46cf8d951b1626c422b845b2bb65b8412b8d17195204cc29c853f0c965b9c19a829923d114764b2851d2255264626084bd230d257e4af87bb1262) (ReplayFast.packedGroup 6 0x471cb3c495f8f32253c173888f0f2a18442c0494f8f2a1e6403087e50f66184c0ce82a3115523bebbe846091571ecc1b9873703260b32402c50302da202a34fc69f0a3e107440741afa5b612fc0d742fb82d209cca8b82b5206240ec17d9046843f087c546479587ee1e54030880511561e62466c0dd09cd22ae1b982e70ca222ac2058b1c91570dcc3f287b90dea0eea410c7d50d060d7406985ac900b1e543cc83f700c21f941b982e70fc71c9448994592cf113b644786cd13fe1c92254c5510a0657e427684a92dc50ad615a8aae8fab03245be47ab8fca0efc928880e87cb0f94af9479b815656643584799a78a01823cac06106e61f943dc86db27891dc6069877a8e5f0fdc397476f955632a4552472f87e201843f2837314a61cbc2e487b30e6d1cbe03087e513491b9e10986350ca917263f2956d2bae1dc4a7945b98b72172426445ed864e2b2462685ed18c901861f8806084d71e34086826a8a9f1d742a787948433465410c4691985a30fc63f8c650d222eac3df94a08dc730fc6268bab02511ae60a2815300651a966e98c3e865b31ec1968a5518dd1a4662c8c4d0c8e3192338d3b30ce119ee34890088ce3604c39f45f7987e2f745ac8c2d15be31bc04a84591e1917be45d91628b132f4476c8bce83530a1c0d4429986be31ec5d58bdd183e100c14c454b9b7236bc2f28db488c31dc43b780e0871b24ac49887bf0f323814364872e86c737bc7038e011b920d8c70243378fc21da4109880d071a5d4a16ecbd7179a2f3c2188bd0827730c461d8c23141e30ca030c3f900c21f8c09d8675101e103411d93fa827704ec38c806108c20cdc06a8833187e1efc06a8c77181e31643ea856b05b9118603087dd16360cde09d80610fc62de419b875d08c20cec2a9879489eb2abc5628ab71ffa2af224bcc2718a231847668bd488c31f8c224c3f716c510066e88dc90be62c021f0cb5316a22d3421b8b4a87a731d4631882118790dde3f185770cea4bb440783490ef62324297975082770f4c1bb8061183e10042e887f7114a303c09d844912c90dde38a837687a70ddc03080d50d861da481b876928ba5d621bbc3f706ee0f841e944019066556a1e9c35f18ca303c60f8b590806100412b92e91cce0f4c73443e1a2420ddc3dd894b11de0f8423083c718120474a66446186ee018441988cc87c30ddc07587bb126224fc89683c7180a14ec5fe43918ade1af4bbe8b752cd6078c1c88f5686ef279c030c3f700c104ee6078b590276316211ec4b10e210186030871906ee08f451a429985b2423a11ec23d06ee01841f087e10d861da414c87110e2a125c230951909a32eac45544618d861f84baa8b8105d6575c016858087c32eac40c83ee847b01843f083e1047a0d5630f822a847b1f841aa89a501aa08f21f0c35516350dde1bb83e112e2556a1f4c9ad0d76120c42d43e187d20ddcaad815700920f8211ec23d07d70d7c5ee8c7b183e2d642018c5905b2076c80243e980c20ddc3f087690d860a6438884a709620fa42d0437786ee03521c7cc5d103631121c6c52d0ca90dde03087e106ee1184782437780c21da43f086c305321c441bb86e306be129c25884b527e65d545c0802d03f216840ab910904e6545c19380c115390dde06a8355842619c43b48d2308420d04bac432d8d6e1ae463442dd81aa31ec63b8c0f183e2d6462c86b906e2076c3d588a512c90aee06a8c3f112a1efc06a8c7b18ee303c1aa8c1e80c30fdc030413388b25892083c97917a503ce0798ac0820b30ec0998c2281e730dc6298a0116a5018603087b7065a0ddc07984d92db20aec51a40f380c21ec4079832d06ee0e3439280d505ba04141c78106871b0ddc06a832d00c21ec41bc8253071a5e8c2ab83e3071e2b8c5c3886f163e556a1c6c0f30e490cb603087b106ee0cb41c687fd146a03541bc87b72a3656ec1f4c1572ab50cb61f4837701aa03cc19684df0f7a28a44b0845524522bcc22c8b3927ae25c437343e980c2094c1c6c4df06ef018407983e90e4903ce03080f3071a1ed4aee40f380c20e3403080f3146a03543da86e1090626b458840f386f20ddc3da87b10f6e078c23d80f28173388c72185e51c0901861f580b900c2116e096845b09a20fba244c7bf091113465d58129187d116e1f7912302523d4a1f5c061066b055caad81572a9502e603080b9066a187c434433583fa0cd411540b980c221a40a2815307d6157430f93eb12064a0c33780b928f20f8c347822d2c1d02e605c84de87d71c941f58a1308b50fae030845b07d6137c30f84579dca07f422b935d06ae477a1f5c45b00c20fac1c98ba488fb2f7453a8b5888b7018422d839300822c6a22dcb1b00c20fac332971d172a0e4c308894f03c50fae03083930d7a078c1c087b9097a11a425c88050d4d0c9e19385f70bd62aea193cc430bde2afa16eca8d146904ce6098ffd1865048e94184d123d902e6a3e875d174e08b439e93b3064e4b2c2ae959509910186434839500c2048c16e80b9146a0b9c3ae83eb08ba2a3c33d804f031e072432e9329232a1e5205cc5d1052e02e40998589152904ce89181328173257c61f8c2d18ca31dc63780b918990b76392804912e20b7426f41238e3e01841ca8869024611f427a829708b627dc59f44f5a2462922091c06110d2048c4b88bab1492))) (q (ReplayFast.packedGroup 6 0x532c3cc828901ae0abc07cc05b1345035e442802f87e200bc1c9806101ae244c01780f90922049438c82cc824b00bc03080d70fca0dcc09291b9083e16ea092c3f7035e00bc07c806101ae1f9409285530e3e087c45b80591911049603083730fca00bc07c8491024a06bc06b8209056a0b044bf841f0f6606842df42b5805e007c242862500c2244c3f28373116e27a402687fd05f634c41ae810b0991082601780610fca0dcc5568736823f5bec5b540f980c2035c489802f0fca0dcc0a58159023e0fdc2358651163a294c20f840b04120ad43b180f910410ad61fb806106e61f940ac846b122616fc166821f0b2615c42ca8029143a22f4437862684130fdc03083730fca11aca3c8033051e184442d897f07c5047e01781590296018406b87e506e6047c43c82b50ec646e4279841f04120b1c3c29171018a2d0434142b5805e01841b987e501ae047c43c814b12260824a3682cd005246cc2c9859507ee5cfc15a827306ae107c4109345101609ac49985ed1de627845ee426b8f1e09aa1abc37316390ad63f283732f4634c41ac420980c20dcc3f2802f029659e208fc15902962a8422440d7805e0e4c1fb80610fca00bc06b811f056a08241b984a92ba204b41ab81690c4a0a6491e87a10f921dac61843578412047c03083570df6282a1abc02f00c20dcc3f280d7023e082400f83568953007c36186432c2106be03081af005d0ad61fb820901ae00bc1af973f14a612a431281691de60ad2254c06106e61f9408f820914a65d5c01780d7003e287c1abd1650c55048e026812284130fdc104430794ca1b82104c061023e00bc06b84910fca0dcc1af81250412189417d42098c2606847a8412585de462c09241af8fca0dcc30985ba824b04941df419d8d7a29940f1411f80c200bc06b84910fca0dcc08f82cd2ce6036c0d083b8823f00bc03087e506e6067408f81190b7d067603087e506e659e206bc3f701ad049606d81a081af00bc0ac80610fca0dcc06b819d024a46dc3d9881f00c21f941b9802f041213cc09280f9035e01bc06b91b70b2a1ecc3bc96db0f0906be03080d7041204948db87b32eaa294c1b987e50e6d04960308373005e082427981af0fca0c1c3d98571066e04941638736824b04943c2406fa28a0bcc8e9806f01b628da183c209035e0184017815902961f941b987b90ce61b0c092c5ed02490826392819d80c206bc13980d7005e052c3f28373060e08242798cb70d7615c42ca819d06ae123439b80cf0006062406089951316267c4c1899d1dae264a1abc02f029601841b980d7060e082465b85952a550c1eb9e805f2f1a277a104c02f02b2052c03087e506e608245508878841300bc0a580610fca0dcc10487b90ae60c1c2468aa70e6d0c1e017806106e61f9410487b907021b82104c06110a200ba0d7c02f02b22e7c06b8061144e00bc1b987e50c26052c0c481af09e608241c087b302b2048c438835f060e26941c987370ef21c043c289af0d4603044ca898b130626747698992860f01845138373005e13cc30988710cde139432a420982b2052c2cc8209018a12e459241af8e4a01843f2861301ae0dcc017814b0312289c15887b3070215cc0ce891f035e1b82158c4770b3106be8e38736833b5df424681e281af0184017815902961f941b985e30b2e164c3dc80d70d862d7443a808b012204942608504824b26b4588923d0f92275206bc72500c20dcc3f2802f0b2621443dc402f87e20fdc01740a79a5e2cea017c02f0e3201843ca87b3005e244c3f28373060d00be3ca82b10afe164403087e5014e049401793f702d209cc1b9819d0c6e1e6403087e50f2a1ecc06b837300a6207a0cec7990b22029c09280d727ee01840b482970ede1e543d9812504e6029c3f281af2b120674120841f101d0ac63ca80a7024a035c9fb82b081af1c54017c725024a1e543d995dd005e3d241ab402f8f2a1ecc09295dd055216442548061014e1f942808657005e196405280cb019a1f5406b465988e6287232bc02b0f66577415482a300c21f941b9858116e62c546508657033a247c20e85151422141232bc7e501b6107c34945018f2a1ecc09295dd054601843f2837311b21cda015c02700561602254c0a727ee04961fb84a90f2a049405380610fca0dcc280859104e605a43cc871305ce195c31bc20126d618dc0f9841f10261bec1df465787c22d622c8c5010952029c3ca8061144e0ac2280c0610f2a12a405387b30fca4f141b987372576016c2d044a98e2a049603087950f661f941b9812512260c1e1838798824b04943924307a8b21cda092c7950f6601843f283730f320a8c39b88ab238e049458e42b18f32223c42540b58cae1aba059c2b1261d029e1fb872f0f2a1ecc05380b50c4a02cc2c880610fca0dcc2608659100902ce3ca80b50c4a15c439780a72eae02cc030857504e61e6414b87b30fca0dcc39b8003163a102c78d8abf060e2bec40d8d2f162d02d61fb80a7096e018428087990f2a1ecc39780b3111e0b9c3f186110b0202d477286130fca0dcc39b807b09511f8e3cc80b305ce223c05387950e5e018430885812eae287a059c715014f0fdc3ca80a70c4a15d43cc85e30e5e01841b980b30fca1f8a059c27300d21c7c04894b72efa278405940a787ee253c3cc80610fca0dcc173895f014e) (q (ReplayFast.packedGroup 6 0xdcc01783bb00b206e40dd81530ea203a422b811705462c5415180610fca0dcc36d86df0a56132406280d31e92159208bc061005e01643f28373077606ec074845707ee0d7c0db81b902a6055c09689450ea207cc1db841d022e049449d8f490a2a189a092c0610fca0dcc1db841d05e6115436c87b9052a145c528968313a1045ebbe81e3127a261c25c973f021a038423084e1052503a6017805902a601843f2875106e6045c1518b1502ae03a41db841d077606e40dd89450db61ee4264802b09161454092411780c200bc1fb87e506e60eec02c81b90376054c0ab812d0ea229a435e85a90d7e1b040458b150db2132450e853716221eec4b3894d11ce20944fe80f994da3b6452c405980b21c9206cc5a90a550166030811706e61f94017875107ee4f1415182a901b2192c02c86db0a56294407c89f4822f01841b987e5005e1d449e28059076e10744a286db022e1ee42c0802b1942049428a8cf2824b1a445d580f8822f01843f283730db61ee4015892081f348f43e487c7188d03ce4d489c881d31b745b940d9aefa2bba05ac05b09d5016602c8724814f5c0c01487e512410166411802f87e2016438c83f700c200bc02c80a7016a03646c8802f00c2114405a87fb00c20d7c02c80a7059200bc25980f904e6045c026805101d20064086824481d302d4017806100b2029c529975701b203a42e880f90ff614dc0d780e9014e02d408b805114a60d7c09684c11de603ca08bc06100b2029c05a80e90fca042e37a893881e7042c08b40e980c2029c02c802f06e61bd4a6540d98fca0dcc35d8a091272299415486e0816b0fdc017806108a203643cc80a701d24aec02d82e70006294c05a85d1005e01640fc849d2eae03cc2f18a7d099214dc09240f3816a03a402c80a714a65d5c3cc82e703f203ca06cc0a700b200bc37d9284816b0164017879907ee02d2053c3f700b21c640538059005e02d407482e72f2a018407c80e9005e016406c80a72d2202d417387e506e61f740fc815d02561d1481b87b311862284479412b94fa04ac1f5415d805e016405380b50fba03a406c82e703f25a44079c2970ba2259c47383eb247a26c407940fd8dee202a07cc02f00c2181459a40e98e2a016205ac0610fca0dcc504856f2606056407c40a787ee016438c802f00c2114405a8799092200bc02c80a701b20bd4030835f0ba20dcc3f287fb01fa0edc7a8841f083a060cac084b302ba006402880e1032a09cc086849d0a6e03a40d7ca7d024b04941f540e986be1bc426080e8832b1e6405a802f00c201641b98f510306057400c87e5076e1074be0412598d6242207ec02f00b2029c06c80b50f32124417a806106be17441b987e52cc240dc49c8a650e8a01340288f510b7a173459a84c90a6e521c460819512123bca06cc6c30ed240da05ac3f700c200bc02c837329961b1c56c86c50f321e14a3f80b481af3bcc51640b5a63e2c441e68988814f00bc030837300b2282435d87e5060e1e6202cc06100b2029c14191c72be653ca053c061014e01643f28799092202beb3995f31019029e02c802f00c21f941b994cb0ade0a3c1f296731019016605380fd0922007c06b8061016a00bc3f280d9116e1b3400c804d00b20144b3095c1024a09cc05787e504d6217c2dc880a824b00bc5b780b481d309cca8b80e8821709c447840fd87ee036403087e501ae02d4017856f06e6128c05383b707fe03f41a685ff0b3211545d687bb2a2e4ba207ec02f263e01843f28373076e00bc25182730ade532c44080af2e7e17fc2cc80fd088e00a436640fd9226038442f84bf0219036638f80b481af018401780b51102244c05780a70fca0dcc178947d01c2035c248854f06b64934b51810b043a4cc41b9850b01360eec0c1859c81af0dcca6586cb0f0902d61fb80a707260364017896b0e4a035c017806101b202d409280a70ff6124417a812d0fca0dcc1db83ff01fa29f41f587bb121204ac49883530e8e5b2a05ac66b15ba02d2092d78b005d0366053839301ae00bc1bb802f014e035c06c86050ff6124417a85e3025a03f63e583ea81b317fc01740d7814e1c9401780610fca0e440ce40a787ee035c030802f01b21e6414b80fd08a204940d781e903be23cc0538b0b15d5077e51888a11616077a0f4c061005e0b9c0578913043a51f43ae88bd128506be0308b35005d03f603080d90f3200bc3f28373024a223c0d7802f1102018448980af01fa087208bc117199106be57281a8824b1c7c06c411f85b219ea07ec55328fa153c07080fd2bf5045e64e8cb5023e2b5206cc725022e1e64030802f035e04947a480d8835f07a4a3f8183117d03663cc871300c2035c0178125018a033c069977d04de26cc0fb89b70f762534498882512a606bc53e81df1332036454241af80c200bc3cc8125019e0314137808d022e0804a66889c822f1e6414b80d700c200bc1b985e3035e082430281172992150414485f4822f28c408b42098f3206bc173829701ae018401783730412532433a87ab25da107ca6b81f32f0108262f18a310c0a045a0d7c79900c206bc017412586e604920fbc06106e62c44092c8bf024a15120d7c7e506e60edc1dd841d0b82060c2e3880b117e1af43b8412b8f76345c48440d787ee035a092c7e50256060c0fb841f077d035e017806106e6) (ReplayFast.packedGroup 6 0x16404d82e70fca0dcc489894528fa049c2a78393009e46540e9400180c200ac053805901360b9c3f28373122651641dd80f900020a5c19685e3052e0572000c061005e0dcc3f2802b1226026ca2c83bb0376016405382d705ce03e40b881c10ba20edc4a281f3286e0a5c3fe8d310e4e087ca3e875d0e26153c070834d01c613441f082051ce23b74be78f3f07c208147388edd00025f3c414882b25ba20dc81e913f007e3bf207cc7e50cca09441158a1f02e2375204dc0610fca0dcc01580a70ffa34c4489802f128a043404d94d1025e01fc2b084c88137018401787e506e600ac0538277278a05140938311021a25140b280f902ae1ff469883b7077606e409784c910be1e4c04d412f805e01849e287e506e600ac053894502ca03e40ab812d08aa2eac37188a70f4248f2093c75d1736117439d86350f71043603087e5005e00ac05393c506e625140b280f902ae04b42f181bb0b7e159c371923d0ed61f1c61c40f98ffa1994128822b05c607146ea40a780b200ac030802f0fca0dcc07c82e7111e029c08685810f720a1c0d48a8d09d90436086802f0056016407c80a700c2244ca1b81570b361ecc4bf85a108aa0a5c09d410d805e00ac02c80f9014e01843f283731226223c17389451042202c3ae81a90c321602053c88f05ce018448983730fca187c0788b63035216044a48019014d03e603087e506e600ac01793c5021a0eec0db93eb02ae04b45d587cb0dc5035e3e488268137294404580d680e716a414a852a80b31c7c015c3f7005e0164015806104aa0604163816d00e60abc306825e80e701841b98059005e00ac12a8a532eae05b441985d106be060403982c70d8a4f1409686b90fba049c0488ef912ce239c30681d1067a12742b396490c8a131425f85030136290c52683a5229a295a04dc08b1de6162c4fd4073a50a19ac304870c80570fdc03087e5005e0164039802b03be089414b837302da026c0a992bb2afa3d44bab81bb05322eac0ae409b80e60164030802f032a026c00186fb039e102ca79409b832a01840178373025e2514039816d05ce07cc3f280590056077c11283b7083a03e4bab809b0f6607a403e84b500fe0abcb1a80290e8507a614b81d3048e4b9445d82750212142c423864505322eac0f4419580c200bc097816d0fca0164039802b03be089414b85e3098e13040ca843d0df6014c40594f30a16191420581c9048e13440f4d3df1216254c34c87f30f3e1f2452a8e0e832b05b425885e300c20dcc017894500e60b9c0f987e500b200ac0ef8297076e107407c975701361eccb1a87450ba206541c68a83127e100c3c44195a7be254c3f9879f0f92295470b8d171975026e3dc93030c7a5b6454b867901360382097c061005e01cc0b687e500b200ac0ef8225052e115402d84bd032a55f4373812f0531077e0ab82d707d24f5a015c3f700550576654838e805701cc015800300c2016401786fb02ba054c0d7c715257505763f294f31016102c0e781c90d4217ba015c07300b200bc03087e50056055c0a9819502ba45920cac373196e4c0a0aec05900e61c54447402b80e60164030837302ba06540148019005632dcb81419580b201841b9802f1ea21f941db875102ba112c039816d111e160440a8b5d0ce6174c02988c3143a0e3c398416d8e2a01620aec07300b2057401480190e2a5c0a0aec061005e01cc59787e5052e016447a88150c320cdc2d0845502772eb4097c6d7071d03f628b839880e7018401783f706e6016413b93c502ae01cc1af80fd058e089409687e50dea14ac3dc856714a229c43b5923d0f92292a07ec061005e08941fb93c5028a055c13b87e506e60edc7a881bb01f203f40458a511de626fa07ec3730bba0e6414a851681f3474c37385c880e700bc03093c502ae03e41fb807314a60dcc02c8277028a1c5409687e50dea1bec3dc975516e6202c0b685670c8a1f540528509175617444b091990ed604ea07cc061005e01cc02c93c502ae01843f283730dea1ee4015881480e701841b9802f00b24f140ab814507ee1c5409687e5076e3d4420e81bb036e112c17980f900c200bc9e281570fca0dcc2e8894500e6034c015868301f901ce0178061278a055c1b98f51037606e41fb835f028a09dc3f285dd07322dcc8b2844d0e2213243a2853700e6521c18d8ef317b503e635885370ba220548df8b1112ce2534473882501f244b44df412b8a2a142a059c86f239a3caa02cc061005e01644198cd704aa1f941b981810b7e27c41fb93c5025a4f4c1ff87250aee159c147946d2bba1b840598455097a12fc253867f1e5659241238645025604bc1b187bf2c4504be3dd89670fee239c459858d025e5b9c1e9412bad061f2c1b1405980b21c92086d3c502ae1f94086840b101a57cc16191b2821b0dcc20285bf058659ca02cc05900c20dcc01789450fca04348e382a328b20aa420295f301a2037c0bc8813091a16a4257857d0f710436030802f07ee01641b989450fca4f1413b8157028a03a43dc95dd14d21b842be973f08aa049425e84bf0972115c086412581a20b1435c410d8ace0d7ca3682cd00520434349840b03a2091c45d88470c8a2eac3528ef3111a2f52086c35f14ce1d14230810d022f091c5d58ef317b62f540ff8bcc81d30a3c2d480d10599016639280610fca))))) (q (q (q (ReplayFast.packedGroup 6 0x7c0ae41ff803e045c1008117003e041404d871f0fe2187c3dd894d12c2249c899815d8fde574c64b815d07fe24020aec18127a257146ff837b056e191434289b511d2101c6df4117803e00363f7800c8137007c3f7945701361af40f1977d020a045c0ae87e50e3e129c23d84690a321ee40e596490956007c91e87c92bdd072e98580e70e75057604d86bd03c65df4082801f0e3e07dc23d8469097a07fc2a388db03022b6c19888bb0395045e04d82790d7a078cbbe8105040a1f94160847b08d214643dc820904161d14ae0946d06be12f400f87ef022e0572105c73b01ce204a104d77d0a321af446d94c9198a51b44a0420581361af40f1977d020a007c0fb84a708f611a425e851903fe236c0c081992c9233142a383310396218c11b82c5117653420ffc09b095607fa04dc01f0fde515c00f83fd0d7a078c38f977d08f604142348519003e026c20b841314d60bb40cc81ff0403590c2f395ee813709e435e81f703c612e438f835f06465df4082809b0c261184a79409b820a078c23d977d08d2146435e871f04021714176809a84035df435e850d11b22a2a0ffc1e308aa007c3f796432bde1c2cae941f98f661c0a0fbc4bf0dc107c625e86e083d31d24bbc41df86fa1de20dcc57900661edc24f85e083531eec3e29480833b0904abd4195897a2ca20b6c4b92c15057625f84bd03a626acbcc415397ca2fd45f982df17e104ee2628520816f1374a8c80b70baa14d406e8440825f099413682bc824f1e4cb528834821b074c0e78233031d041e26e95190baa2c3429480be820b007c65740f9a6d649040b2401f87ee0fe400f40e3988230e46cd94071879007e38a801e814f0b1c3bc8f512b8205f48f9409b858a241a03cc5571205007e1f887ef0002007c04d87bb00f24f14053812d0e3e1b8423484bd097e12e44b08967126203a489988e712a621b43f980e301671fbc0008c410bce313a03cc0790e3e1eec4a6892f079a2b145578ac3158e0f0c55a4079803e1fbc000809b07061b3c3dd977d0d7a078c38f95dd08d212e425e84bf295a02cc0c893c50d720fc4096827b00f21d5c4b089672266239c07180e984aa4f4c7958125240d038e3f787bb0b1223f45d58d170d4e1d2c3229451183501e61af8bdf16b632046178353012a196c03c8e7481670fc404d87ef0e3e1af40f1801f000201cc3ab820b0fd629949e240a78d821afc9e28277028a1ae40748b68813711dca9583f108ee078c3f7801f01361c7c000877706be0dccb8581590296235437087b30f5a1afc36085a9277e21e48b880cf028226fc4e489ed0d0e29ea04dc01f0cbe01ce3f780012cb9007e1f887ef003e002402080d4803f5df406a40098012007c00091b1067e143caa588330f76253448e87f7114a49ac3e294810e8a3d4c06a898f078e2ff45e484590da25aac35987a709961bccb00401f803e263c06a87c50f7649ac38f91210fee52043a588a50e8a0db438a82d52e42302200fc0012361002600480730136029c05980012b7217446c383670f6e1fdc91388a50c8a307c1ee81d50c7a007a059c0a7013601cc00487b7000256e46c3850f2ab61ef40ab92272dd625c4ac340a780e6029c04d8d87000200241b383ef187e15a461f87bf2b72389c8a387f712e6229460f8a35015b148c1ed40a780121ed424186e0813701cc0008c8280e701cc00083ef23623d4c044c5e70ead01ceaa580090f6e041a030cab91db22aea004c00900c21cccaad406180121cccaa54009800200241ca807300c2556c21195b90e2a17446418d8712622b3c91389730e8a191428783ef2476022438c85d106be100c8558ae9160a187cb4d878a811317440968455090a110c22293772a3618ba030c07300c20e52039c335072900ae20781db0111007e5ac8c5918de2a8c6074009872a00043f680090056007c03095b90a1e31dc60f8c8316c2303a030c12d000202b200fc0010846018406a95b90e3e007a030c0010fda00241ca802b033a2aa40f18153097a12e406c807305d6116c01fc8c503e2175a015c15910b608b443c401f86be1ddc201810121690026030802b003e0e54b9f812d03f200043f684230e4a026c01f8153009a062c004862502d209cc0608a9e80c30e5400f800102ae556c89189848057007c1ca812d00021fb4030802b01371a0421180d52b720cac7368a5e803f026c1ca80010fda029c392801f02a6137c01fc22d007d007e09680010fda007c8b287b90d6602b42d78895187e205c41d40ada3620fbc6bb8f52814f000404d83950fda055c0ac8725014e1ee41168b1a814f00041c085931441026e1ca80010fda018401582ba80c305642d48b770dc100fe3dc85810586328457f402f84ca585412086fc80030fe4000402b8d7a29a2000c3f100561c640178061000200ac440818104aa244c1b989450fca27c466b946d29a216fc14793c50aee0fdc4bf803f0ab62b8c30680b2807f0184017802b000220cc12a888113e2335c1b9894503021f942df93c5005a07cc01483f728da0a3c4bf85772c561e4438f812d003a02b44f5803f0bee174402cc3e112c224a402c85f1092e305a02ccbcf020a30da01fc7cb0bed0006015871907ee026c03087e500b20dcc000802b014e0b9c4899459077603e416b829717560574196400180020184017802b014e) (q (ReplayFast.packedGroup 6 0x3022093c2ed195e552c3cb93a30bc60354a4b872b07ee04bc18596e9024e1ecc3da87ad0d961ae4461432d8c2a055c9fb43238f2e4e8a190c1db196103b607682ed01aa137419084c32e8a4e7422a85e30c8a4e8c89a89530e8a24643ac9518864303543e282ed0fde3d4c91e85e707de4d842bb8a8129264eba133c51d2a3222943a28266832b065462b42818fce1274140431588e2072a0cac4a5183903ee2ab84dd0a0e461c05f80fb03290bb61768307878e2ff2176ccaf00120a5caa58ca90dae178c22a84591ea6055c2d041cb8c22072a103ca550dae1ad422c8c38807f502c4ed8916801300243f7820700020bb401f8083079a4f145608c4518e204b432f82fb9aee30da176c207007e020c00482ed0cbe0bc61e68ac085db00243f78001007e020c1e68ac1186e31c410287c51c32317215fd4b72131099e4bd964684bb133c2a74207807e020c4e54121802a0ff202cc7c9086100fe0908009007e07fc32f93c5025a1fbc0008059185e308c6bb8c2480b30484004803f03fe197c1fb83f10fde000404187bb0fd64f4c12a8181040a18341a28a532d7a47d4b248f77040e12742ef874109f6016491e41ff879a2ada090c03f132d02ee3a581a9085a5de201fc03f00121fbc05d81210002197c12e8bab03fe1d5c620425d87e21fbc00093d304aa0d1490396bd0c1a592425a8f2a824300fc090825d04ce17acaf742678fde5a7a12ec03f0796048412e881b2bdd097640c8d2082430f2c05d803f0012183409094671371048600480bb03fe270cb21825d03d102ee01f800904e65e149e280b107ee04b4b9f83cd2a2e0484557403f801200fc13380bb0cbe1d5430a87ef0f760f2c15f87e505da270caf78beb066615b4322914d04d6325a15fc65f0fde574a135c7e51242032c0fa4267807e00243f780bb04ce00041028c41016607fa133c7ef2ba6590c4e1845903fe57dc1008c97004209b40fac6130fca118440594f30cde213205dc03f0fde01cca2b40b1879a2a6a01fc0b1001200fc32f93c5025a0fdc1f887bb0fee219c1e68aaf15362ad404a8407041a091c15840618bfa2dc4a65403f801202c49e2812d07ee1f1404187bb0eae24c44a589610bc624944b9891b11c624a401f8061040a0b7410e8e47298a23f461885a50e3230e2030c009278a04b41fb83f1079a2ad403088d109e900fe058800907ee0fc49e283730ff207d413b8145007e1b0c990898d014e00cc2278b06807f002405881f5040a4f140a282770f7624c44b987570bc60fc43e287f9017630c46098b4d007e274c61940bb8f76252c47181330176311a01fc0e313a21574116960f007d08169e98267068a09520fac7bb1296238c00480b1278a04b41b981f50fd21b0c3dc8567079a2ae422c858c83eb1eec1e68ac302662ae2058c20503ea1f143fc87ef0f761d5c498894b12c2178c49f891b1252325c35b95f71a5e106c0588455070a4fcc5108bf483eb0814004826b07e60dec3f787bb0fee222ca2b83cb178e2d1404a82f10fd21b0c12e82bf10b61ee4af78beb0aea598c1ff842d03ea0c52178c3cb0fde1d5c2f182050ff2020c3dd8bf12c4a11549f98a210e490816004826b06f61fbc3ab9457138608049dd83ff244a0084322826d040a1c3a135c3cb05e200243f787bb0eae24c42f1897328ae57645a294510c8a4e9caf789d317d64fcc9f288912af612ec13542f38ae221643b942f180121fbc3dd87571262178c4b983cb28ae5764100964328a20604099864514c62fc2043c7e5010d0af63f286130eba51f415e42ed8ae2251c50242df8d8616aa16bc4070a450af648983211015002665783f10fde0f1c4e383f700110aee3ab8bf8856f0a6c32d41ff88b207fa15ac56d0e990ac63ab87292449099e149826683bf1b1c0ef42998b461f5a0f2c57303c90a4eb778000850f51e42fd427b86765f82138c997185909ae08d88c4848b1da4691421d989235dc61d40b18e9202c20f4c56f0fd6060444987a90b7e125428c41cba7e628820a9c55f00fe0c8a082c55d2eed035e1bd89f9196d020e38a801f0fde515c06b882d0105035e00f87ef28ae054c06b8105003e08043f5818103f21b820a9c01f01ae078c38f87ef0f76072cb4f8931127e0f2c0a941cb803e1fbc3ab95d31386276404d40d788aa007c06b87ef0395035e06b81e90e3e1fc42f1801f020a270c10089d90f7624c40ae41e988aa007c0f4808304d2065206bc455003e1fbc06b81cbac8620c4b4f40d78d7a020c082801f0fde1c7c25f84a7097212f4a2b964314ba072c13486452bde08040e8856902ce035a0f4c1ff0e09072e0c097310bb2072c0b0408383d2020c10e801f0fde087c08b923d2bde17acb4f421f8ade180c158421d810611dc9df87b30dc1082eaf7881b2d3d08263f2837b082e53cc48f869302f20d0c18a4205893210520aec973124a1fbc0ae945683ff1eec4988953197e1fca041c01f0106080400f809b0107005404181e9803e5e12041c083003e080400f80830137045c91e40838106026c00f81050fde1eec30681810b063514274871f03d200844b3824701562444b4f9643106213542f884f1132d07a64d9866b11921c3a08bc7c90f8e225a041c09b003e04143dd81ff0e3e045c2f18559129a25844939133040a020c4638e1107960d4c0f48bf2840b) (ReplayFast.packedGroup 6 0x2636787ef001a005c0148019004e022c157800928ae4d3c9e240098d9e003400b801900520abc0b083f92f0e00220b0d7850117005c00c8029001a1b3c15781611386024404583f928f600220b0c6cf001a005c00c8029055e034406787ef138600041f8865f084e4f4c10e415d85362ac2063c29b06de3d6c01f40b18d2a00fa044c29b007d019e0c0833d0a4a0b1c420403f8f7a13e200bc017007e019c058807306e61fbc00083cd0112031c55c83f11c4e2ad43ab8973080e51442f182b10c8a123c31892072cd24af49e840c78fd60dcc2b7887d291617f40a58455049657dc5624089879a01cc55d80c701122ae2063c00d06e61b3c06385e302ba0a5c1738753257659e43d7832c82bb1fbc000800927ea154457640c78eae01ca058c017007e031c03380b100e61f1400687bd079a057455795170ade259c3ab88650bc6166c096931f041a02540ff415d879a2ae470c8abe818f005c01f8073064e0c8a033c3f9007d01667a881192cf100febc28017802e1fbc033800127a609541a283f1084e031c0068067002e1b3c01f83f904aa4f4c1a287ef0002060402c83f1278a09dcb5e91f5025a05149fd812513e21f2c01885e301d3592425a80e8824b1fac2ee82c703710166367829700b24aea033c6cf001a005c01f815d0e5a019c30481252c861ef41e5816117d6155c685872b0ad61914136914b099602fa033c12502ba005c304818104d20e8479581cd009a154403f81d900ce03820b0c7ef02ba005c3c895d307962fd405d808102550576367800d002e00fcb2187ef2d3e05742f887bd07962d1412b8809293e43a4095415d8fde5a7c367800d002e00fcb2185f103021ef41e582bb0c1a35144048e1912ce04ac3d088e7067a12742c581932c9204b4130914e824b1b3c0068017007e06043f587ef055a09c41b3964300121824396826908b21e441d08f2b039a574c101804d025a050c3e28a171e6202040ec815d0efe08b439d40599952178c12f403fa63e15bc30191a303021fac004825f2605005e02c801702c208743f78001001a1ef412185e3129a049414b8d2f0dae115401f86ed11fa081c2f38bd103563122103c7bd179e30ec0d5cd170e8a0e5a01fc00d002e058412180b300b2087409282970dae11546978551007e461c10341258aa2178c1fc87ef0002049459583a30d4e485c05f403f802e003402c8161043a090c059812507f21fbc00083f1052e366c0d58c39007e29843a788fd01f630ea0d5cc13179e0a5c38c88fd1a9230ec26e821a824b178c1fc83730fde000436783f1278a09dc26c81450d720d1c0538551165646fc1d186a70a0e45840d58125062e1c92121c017045f045c91e40a7931a1774053421d822e0cd20b0c0171432016200bc0172bde08043e48242802f01640068161002e186402489a108e2079443780a90e3205b200bc7ef0d9e1c9402c8619236e1ebc422837d08e2005c00695ef0d9e0ab43f782c703be3d441db80f1068205f428a84c90502121c277821d102a08ba10ec7ef2d3e17ac2da8873195105b6066855515a505863008059801a05b402c83f900120a5c10e8a550d6a1c640b0421d80120a5c08b87bd0d9e0874b7e893f129a1b5c44482dd11fa0d4c896830909ee30942f38c2280b305b43f795ef04e20164b21421d870a00220b6c00d0fde1b3c10e8615052200041b9865f07e2055c37c82e72dd616843d7807b005e0edc21380df0d1605b2148c21d001a015400486cf0559087610e81170cbe055c14b8a732479090e3cb87f2843b1fbc10541178fde000408b42078b0e08720b0c207185104ae1e58bf0824f184c3f2869e81e3166447c85a0801b0fdcbc28015001902063048181067a12740b088410326592412182c70cd214f4070807d162500361fb95ef024e080407889c30102205400640a1814211d4afc40f1ac8615a400680810d9e1fbc30f872501e20af413888df192d049e4e180810d9e0a4438c87ef024e0fec0958008824f205430a8843024e1d4c4758519058e0bcc30a83f306ee129c25684b50a610a4604089c30fde1b3c392894900aa072c18a8343001102061fb80808517471c1dd41178f8a1f2462740818fde515c00a828b0e320204255809a81030a2c4e187190fde18641458291009211c48db855310ee26843d787b727660274264808107720eec0c995ef2d3e045c1ff85eb0fe62544899923b2ba62514aa185ac85230fec1ad800885170fdcbc2801507ee1b3c3f78363071e04acaf787c9066904ae39287e90c32012423891b72db61edc23f83f303be0a2c17082e51ea20a4409583af0a2a02741c8c28101c10e3e1b183fb00110e361ff95c0870b0a5c65443778fd23d441db871102fa48e21b3c7ef04e25a7c21b964286c70fdc1adc7ef052e57bcb4f85eb19510a4606d817d05220eea06ec0db01ba1e021acc17d11b90d5e20f884e83b3026424a81d886871154b454337882e56b219ac4ab24790cb69d486d6861709a495942ed89b61194281409f813e570a140c72509361322051c4bd0145049e018964e823b000454840ed8fde03b48d88001195d03b61e380ed195e0fc4aa587c5024e04744199123247904763f7811d2b9249ac4b741278fde32bc176954b065a3d4c3cb93a30bce0fbc06a87c50f7a049c890893112e61ffc3a2874b0502))) (q (ReplayFast.packedGroup 6 0xe04227832b2332238c3a08509219200d45c58161099a022a02cd3c5000208e405483ff025a0fc41b9827309e6016452983ad058e028c3c2804d0c4a05a428d8ef3159901663f4805881470dcc27987e9058e1e1408540938fd2002c9e283f100c600241b980010f7a0edc1dc8a53058e04649b5809302ae09dc07e80870d020cac848809fa1660f5c80a409386e61fa41dc94e3076e0b1c27987850c4a2c3a044c063074d021e6dc854b1b6a08746e3403597462d3c6d7400b80c600244fa8063066a002c01a87e50d9e021cbd189130d1d021e40a872481035cfc0e9403580c600245fb803507f6018c004800b066a3cc430f86cf055a50045ee835f080641dc02a8c3f0112161c1b74035866a002c004806316b2574c01a8c3f02ba09c40408c7f27d6091c09e87bd05021fdc22a8867013d02062a8813d00c600243de82810fee115443395f90126028c1068c77048e10bc04093672eea1914b374035810e018cae9800b066a018c3aa977500c600243de8b590fee22941f98c1f1196101c4e981d5006a316204fc20d012619b2043c00b066a187c031800917ba2d640638c3f027a0222005c00900c6002c5fb4067880e192419081db01fd00fe32692268017002c1f983fb0242018c19a8067001600fc0438c972d3e00245ac87bd2eea027c62c8d2f2bee24c43fb82070712115448588670ae24fcc2f188ce813f1ef4323856d0e9a307a043c9130fca0b0420f808711020972043c7e50582107c48980870ffa0972043c7e50582107c3ae880b12261a0c2a7852d061a4cc201fc00b07f6002c1f980632d3e0024ae987bd126225cc04f81212ee900d63de957b0c8a0054b3797748017018c0048bf7006a0fd4033808712261f9419a8063006a00245ee94010016325c3ae82c1101621fc20f852d04c2038401f8181011204b403f81c8807f244c3ae887f0fca202c160841f007e20840a6814309c618d428c824a8017018c0049009122e48a460f836b00160b6421683da807f244c3f2803e810f00d41fa806300122f740438d37192d027e2698c1e810f018cae9800900c62f74a0087bd2dfa02243fb8a5512e60e1c452809e807f1d74160880b10fe107c2a7817b249a086201ac00900c62f74a008067066a34bc64b83fd006a021cae94035ad3e5bf44b98d2f192e1ef4044836f12ce295401f812d08aa23ec359879f0f4a02c49eb80350e8a1cec26594bb18b10b5e3de8b59183e320c62689d318b1019e031800900ce2fda04fcc1f05ae5802033c06707f6019c19a833707e6027c103c0632d3e00245ac87bd007e1fdc4a5838910ce238c61f8c1f28125e44bba854318b1027e031969f00122d6463f87bd2ba6027c61f80a3040e31dc1769774866f018cb4f806707e600240318b59066a1ef43fb88671262242c0318009183e0cdc62c833d025a0e2433e93d6867b15c43de8b93119e07542f1864127e64f9441c844308aa051c28c80f5131a31da19bc7bd12ce23ec3fb886703b65e4492283892eea02c630180b085db06042bb833c813f1ef44b388fb18ca320c61f8c590642307a033c06300122fdc19b806300121b3ca00840318fe1c9401f87e900c65a7c19a87bd1a5e5bf452a86d70f16325c49f86b308aa14dc29d878904e21d148c382ed0e7a027c16f83f500ce16045298750807f00fc61f813d16b10cde031800917ee018c004833528025a7c2018c7f0c321ef401f878b025a14ec9fb8270866b018ca2b40b181621b5a193d7030729018e3ef949b00c50c561fb81a0861325d4217836885170dcc145840480c71f7ca538062840f179410e415d88b20a02051c7bd0485018e05183f700c5028e0318249040e057439189a717ce2ac42f9830922be52745f4843b17ca17a40518b4486131c6c18a8723134e1ef41218308840f0cd43ef87f5293a178c38d83270ad2365c10386b515850cd61e48ab8865b374c3d286d2864f0f2455d43238f9a1f3c6234315ab522b2a184cac307922fc2179c7df294d018e3ef94a700c6092438d87df05e61b3ca4e81a186e60fe40d0839506070b9c0c4d679238e51641dc80db03110bce38d82f307922c2c5f842f396162b0a124c7df0c2e1fd210ac3f11209057655f83c917d9018e39187df0f7a1b3c17983f902ba018c4d383c904b62f1c1a983030492457c2f1821486070fe45e3871b17e21d2c111840707ea2f8a179c2970fbe0bcc8af949d0c2e1c6c181837303424f12181c6cf02ba55a41e48be70bd22fa2179c2970fbe0bcc1b993c50fea527430b871b0343124409fc13f2ce65184b3c413f87720edc09f81a085e71ef40ae89a704920f24498893f12e61c6c0ff8bf085c31924627415d82ba2aba16ec6c91c12381c21f8e04857b0dfcb6b42bb8eee2bd2066c0cd09ae152405f419d927e25cc0ff4017a786067400b42b5a38a4cf44208b1885631ef40ec40658ad619243e687bd0dfe01941ea94a88523245c48c9133127e07fa140c7bd0dae252c1c4891b11c625f212fc90b12e64f820ecc7d30e960762121c7cd0e96253439c948083ff1d2c0ff421d8f9e19340f7967e840f29541c4876a84070fd46e041ff9436578a0ecc64d19e106e618186c908b237748458da8835734f4ade8d1c83271f9419b4161acda2d22045cdcb1ba22e5c6d48dcd0c8e0ad200bc57115e1003672d8b8d1b85) (q (ReplayFast.packedGroup 6 0x1e4a8d84e70cda11548b782d280f31b3c39282e70d164fac0b8968480c30184b7480dd0f02109c29a8529076a1ab40b886a680cf0a0c045406580160fc40028035001a018c00080670112019406d87612dd2479c01196a480cb00041f88067230601e43d680650e7901e61b996c50515019e14b828316422362002c035001a018c00580010d9e0fc49e283f7000a1c9403380db00f24fac2ae81b7062d01e6162808a80cf0184b7487810a6a14a44814061a32a4faa002c03500164f140a283f707e20fe4006806300021b3c03087af000a019c03c8af72a36138435c82eb0bad01e6049803105d61c9403c806510fe5ba4b4984e480f3033403c8493267e0d74b744093a3160bbc1da80db01be538c345940c80cf018c005800d006a001413b93c5028a08b41fb83f106e600045338741052a4ecc2ce852f0066114c249806706920ed4a71940c80cf2be4097892c800b002c01a8277278a0514116800d00c60004a3688d914ce0b140028065825e4faa030d3c5028a09dc32f83f106e600041258061076e0eec11c94e302fa06ec35891f325b2299a030c22d28da23643a082c3058a13842eb403580160fe400583f700ce00d43f4800d00160dcc03180090f7a1b3c04983f117ba028c38482e700ca0c445648b5918f630fc60f8061049e04dc16c9073147a3d0a032c00b0012018c5ee83f10f7a1b0cb3080651082294c782873d144631fa051c00900c6002c006803500ce024c1f887bd278a01841b983f10fd2234433094c920e6085438380f881270dcc2ed406780160fe400583f700c60024033805b9592016c5ac4067801a019c01a87e900160dcc36783f10622024c1c982e72cf201ec2bd409386e64f140ef84f30f09019e00583f700160dcc01a87e90d861cdc1f88a5315f900d600583f9006901963d98373030a171c16d406195922d6462c8c1f187e093c09b8360806b018c0048c7716b2002c006803500c231fc08283f118b2307c031800b00122b2412787bd00ce0a5c212836080c3018c00580010012320c1b9819d0522389c0308c3e806b002c1fc803500160fdc0048063001600045ee83f100c9022eaf982cd06725ba2032cc8318ee0c8c63d8c1f0e9e1c5a01ac00b07ee00240318bdd006a04b4006800b00021ef41f883a71592320c5ac8c4d183e093c4e98c5901f65acc616403580160dcc031800100120fc41ca83f7052e2f7401a8c8318ee31ec60f874f023d016e62685e9187d00d6031800b07ee0dcc1ca86cf05ce0fc40068001006a06843d6872500b600741418a8f0ec2157403292072d7a1ab2032c3bd076a08cc12086ac80b7223c17382af11b2014c02d866d0aba583c8c1873d14de1d7c15a83bd076a08cc33386ac806b002c1b983950d9e0fdc03180010e4a00d41448283170a5d1a01ac2af00b6072a006c00b07ee003438c8063001200d414b806680b32dac6678ce5198232d4a018c9c802f02d400b403580c60024005803500020fc49e2865f04ee051402c818127a609541a296bd024a4eac6328c83187e31dc62c8065183d0166031800b006a002432f93c5025a0004045403580160fe400680350f06018c005800106e6002402c80a301520fc45648b59187e04dc04940a9852e2b646978c7a81470a5c031800900cf2c2c63b405980c6002400680350f06002c000837307e24f14096806700b2024e3de8ac92a2e27bc4f98c6519062d645ee8c3f183e101c68885f3065a4ba45c989cf0a2603dc22c834f03ae4a02033c00b278a018c004800107e2028c3de8c6519062d6461f8c77183e024c033813318b2190c61640a380c60024005800107e24f1401a87eb06e61ef40a5856f02b2092c049cc8318ee307ca328c7a806b002c1fc8034811731946418c3f0612313201ac0630016000400495170f7a319464185ed2cfe3132006c00b00c61b3c006808b07f200d2045d3d304aa0d140c0837300020fc4b5e92070e4a0b1c71e8ae70d72266c13b403580160fdc004806300160e9c00680350fd60dcc1f880590116018c00487bd00161fdc4598373076e0ffca8b8c7f2dce2f72045c0010f7a252c48d896112520dcc71e812d0fd6294c37d86f50e7a532449c966114ca058416e80510ace53143b58a1d080101660a58688806b002403186cf0fd6002c00083730f7a0fc41ca82970e4a3d5c4618d2f0dae1fdc3d985771116100c3f5849d006a3d441db8711030a48e201ac4550d9e223c14b843d14a61bec029873d19c228740dc40178fd210f402c83b6801b002c1fc800b07ee002c01a839300c60024367840306be00d404480170fd20a5c005800106e60fc400691c500b2013c0438f51047e109c13a834903a62c8411e408785920eb4b5d4059a38a1fa417392bb0bba3d441bb823f084e09d41a4823d096a074a006c00b06e60fc40318009006a02243f4829700020edc3de87010df60eac4b08d2f2266003463040178fd21b3c17380630012002c1b9800104e659e400192bb0592014c02b83f114a6005c1d691f51e362ccc55582571e89005e005837307e21fa41398063000200243de83b926d65f5c043801700b1021e3128169010e423c80983d7216101661959048806b0d7c00480630806002c00083730f7a0fc49e2812d0112024c11c91ad015201640ab814504ee029c2ee839901fa25844a5918b0066) (ReplayFast.packedGroup 6 0x22cb4f80b52bca018c00582710a762892005c0210032020439080b500c6024c1f987e52d3e022c01a800b2bca029c057802300fa0332011c7e50ea20d5c31385550a2a09d420e81d300460cc2031d69f09562ea2005c01901021c8405a808b2d3e00842f18035017e1f941f980c70ea2002c04582710a7600842f195e5014e12c406b82a70db6026c29d8c4d00c631645848b83192d035e0418c4d187e2d64aac8bf68017178c39095e5014e008400595eb019b00cc26c893112a653345fb8c3f16b2225445140c7817e02be3f280ae8127020439080b5012502fe0408721016a178c049d5d31106029c91e95e52d3e024c62640358e42029c234847b08e600cc13887e50a76574c20c8035189902d600c80810042023c30740a7825631da045c08b18fd017632e81bf059a234a019c519014d002e00586bf03f21b6c0bc81c103760174019400b88da002c24080a680330064a2b40998f661afc04c40b1a65e0722054c32b0575029e01981790ea259cc1dc40998fd6146446b803280bf060c02f80990599028e36082a10dc1023e3d995e908c5020600289cb010200146374081800a1f7ca53893480bf1fac15e4029926e1ee2010c0050042017c014808f139500a6014800500421c7c4e54029804257bc3e480051396017c014861f010220b41349643040215a49d887f3025a25440e6919302ce5b042db4081800a00844e580810106265c02f80290c3e022c1af87ef0f761c4c0a980a32ba6289c0fa806f192e258426689292972205409540a3abde028c1008756814700144e580830c3e1eec411970908ee492c0378599071a598a040c05f0052008400289cb0aa20c2c509406f87962faa02ac61511d6118c2378598804300a402f806f0fca0d54014805f2e023164010806f00aa30fc0408791189a15a4af287e50c3e09ac199807507390206014802123ae017a037c021014e00a4037949928ae182439681810ac609a48d18f2b18b20734af28c3f009a15ac09681430b520ea2037c021014e00a402f97011e62313420180552bca1c54b8095d31e621f3c63f806f0c8a1aa2037c93112e6489cb1080a280bf02a401440218052017c0379499094619ac99d928528ae1c3c299879d004101be053871f00dd01d65198c9680df00a402f80a7010201bc11283fd06f6105c0c980d7048a0ae2037c029014e017c040970108062d645ee835f0c261f945098271012a187c513807502a607d464b820900de3bd416c8c1e81031f94a4d945680bf029c38a80a70e3e029c01480a9010206043f581f9043e1824b8095d306be100c63f805f01623cac0e6804d2a02058a040c029014e02a4b8080b50e3e2d645ee835f080631fc05f8537142609c4acc8095010102fe5ee840306be574c4418b59142609c404a861f26ce01d43228ee71cc607ba05ac0a7005202a4b80871f2ba60d7c2018c7f142602c65ee824716b202ac13880951cc624c44b3865b10ca08341c4819d1a9502a69609456814f00a400289352e0231ba051c407040500a6014801928ae00144e5820b011f183402f8563010500a600c800518de1c7c00c802928ae0014637821f2bca017c138969f08060acc63f405f88e61c543f581810c1a07e42b186e0805300640028c6f0e3e006463f84032d3e017caf28029056609c2031c647294100a661f95e517ba31fc201800518de5a7c38a84730052023c0548d291a96018c69983f50146029a054c00518de2f74bba85e500c631641fa80a3192e1fdc094888b0712422c60f40a38d7a078c26e888680c717943238062811f11cc38a8c3f2bca2f7463f969f16b2028c6948d4b03562db4699808f014f2e7464b40a396b25dd409e8488805300a4b4f405f80322f7463f835f08060014637969f28ae20b430c805f16b209c403a80950a760206731878a80eb21bc055808080bf1864416847700be012438a81e527021d4c9258075014603c427e8626814718640248599108a055407895c110820a14533816d25b2189a014cc8318fe313463b802917ed024e0ec89310636097a045c3cb17e90226163851680f321244ab406580a62eea031c56b141a49f48a584551a3101863e68d9c803300646a3800500c21c843918c6c80c31c840028c7117de1f04121871b18d100d6326869727fe5882014c7c103b100663908005126900363e08bee801711b4240851880132ab437040058d9e0024031800b000a00a400c950d07e228fc0008a9902820fdc20382bf14050016005800d006a081400583f7000a00d4006800b00c60024030871900ca100c14b83f906e60fc41c9807901121ef44a688890dae34bc0dc8ce0811318543be40798d9e0b9c3f4861f165646fc2a892e50d4e02fc285953308ea1442032c71907261b3c44782e70fd20dcc36187b907e2086c03280e700f21604270861f0bae1a9c164876d2b9d01e637c861507da1a9a032c4dd00921602030c063001600d41fc8009000a0dcc00083f1278a09dc0a280a701fa00041f882d6800b002c1fb800500160fe400680630d9e1c9403096e9063201e2030c6cf000a223c031800b0002003401a82e707e20194392806700c2037c250829706920ed43c6861f27d606f433e84c880f31b3c031800b0002003401a800505ce0fc403280090e4a019c03080df01b60fe444782970f7a5ba48f395c1076a)))) (q (q (ReplayFast.packedGroup 6 0xc004800b000a51bc9e9800102810016004800b0006001400a970113ba27d44ea854d045e179c4e840158012002c00a8d47000100560018005002a1c544ee40158006034c067800b028200241fc837301a2031400294d1076e57043ef89dd166e0fc41fb8ef9002a04b4079401594a22614538401395a22a4a005c003000a277439089c313e9002600480190e2a0dcc00180092efa034c06880cf018a009ca6883bd028200043f2915f0ca21c741dd85c100690026001800513b9000e00a87150012002c1b980151c7a004c9e98255058e51bc35c83f100020e540018086802b00240058015002e27c466b93d304aa060436082c507e21b84a378001240e12fc0bb40178016005400480170e3e008a00bc01700ae0082011c00b001200541fb835f002e0fc41fc801f004600045ee84032f16124402f81e30dc20bd40808777013241e4849805105fe3c1a011c7210029008615180990a89005e1b9839505460aa404c8198802b0024005801513e2335c9e9825500620b141f893c528de0004b5e860d01d1005600a80050e46008200ac009002651bc3924013800a0084a4e800980261c64004401380121c54004800b0046002c00a801702ae04b4002801300e9005e0058009002e008e38d8000802f002c1b983f7072a005400280090fd2004c00b8023005e0edc1ff80550c3e17445eb804f0066074a02ac0150016004c00b802300120dcc01787e9076e0fc47a8817d084e0d2430f839507fe174400283f717ae0b9c2ee95cf0d6200ce1238931115e5b9c636402f80160054009801700460dcc1fb839505ce00243f482c9000601ec1ac8b2b0c3e122c1c84023800a31bc429822e802f002c1b983f7072a0b9c1f8801500121fa400b86152e5e210c03d84a706ed005e005801507f20fdc1b9839507e2005c0044015800a0084009c71b0013002c1fc800b00120e4c00940098026002c0118001002a007c004871f187e31fc6418c7700531efc12140098cbe11dc00440138016008c000801507ee0dcc1f8839505460aa4009802900aa260438f802f022e1eec91e8931016623f449f897303fe23fc071402f852e100c616847d187d00a60058373002a0e5415482a3004600a433b871f00b601cc4f08b31017622c2014c0230052178c4f0805a8053004c0058373002a0e5415482a308f1004e0058373002a0e5414b83f707e2008c0008029005e017400987af00c205f49b583b10e3e2bc41af80330d0212ac2a5805908060cac735809f227d01861b9839507e207340e7865d0006234a019c00b002a0fdc1b9835f00261eb43d7805d00460004014839505460fc40be936b07622bc40308af90cba321a009c05d001600540118001005200bc1b9839505520a8c14b83f707e200cc2e580d919421c7c9f8806109560c6c05c854b148a004c02c406180021a0411780a880bb002c00a8023000200a41b9839505460fc402e80b10e3e002c00a83f706e60d7c03087c30f5e008c000802907e20e54151805d0bc605f41d8936b15e21a04824923d06550186011800b002a000401485e306e60e5415482a307ee0fc4145803302f2328438f80d927e20d7c3408777045e100c195810121a100be1b9839505520a8c1f8846320e2166c0318179091900a60058373002a0e5415483f1004600041fb802f005205a4312871f00ce01a41da83ff238a47b4008806080d30d7c13991c7190d019e1af81690c4a09cc1d88c8680530dcc1ca86db00510186a8b8acb15722afc2938aba80530dcc1ca8029031100be1b98069072900a639b91c70051008e3908015800a002c0118015000231146388c6f186e0c8c182401580fa002c0118001002a0fc432f815700c2185403396eb2e5e5704017855d026101860028c4518ba2d4c6388c6f183231a432682570bd6101c030407d80461c9203acc4518e20bec637402380160bcc00ac005002a00861788c6e802b0dcc3ef8315002a04fc0a59679051e18cc3dc401586e60e541fb8302801700841fd801900160084002970100fa1c5400a800b00325c04037861f000a01f401080a7004602043f28a270126023c38f95e506a20cbc135808b192e01d41d9409388ee11ec2348519006600b43608b728103002c00c97012ba6024c040800b00325c04010800500fa023c049808b014e5794121408f8146023c9df409380160064b8080050e3e01f2040c02100160064b80806f014e574c22a800500fa11dc04583f306a215a4af2832f129624c45ac88e312e6163409e94bf1a01008e00580192e0201bc30f8021000a01f441f855108e6189c01187e50666289c18e826b0cde58f4370402380160064b80800500fa187c010881d06a215a4239871f2bf2027441f84cb0aa2008c322808126cd008eae9808b014e58844b988f7125652e464b86bd016e18b4011408180160064b80800500fa0084ae980a70c3e4d1c04086e100060c4c1da83ff0b860db45cc8c9681031eb40fc407d939631ba02fc47b08d2017c286400b80160fec010400b81021c7c005406fabde3132031c05d10f5002e01080810016007401686c10542028c39081f703e211dc239969f28ae022c0b18271039e14ec0c080d6806b2e3c2c7400b81021c54005402380de3162005c0190102002c3f581812cee18340fc87b706fe5cc40f484b50662073a005c0810e42) (q (ReplayFast.packedGroup 6 0x8ec0054007800e00941f9857f0aee003c4dd87e11dca154405096e313c605c40444007804a020c007859f0eea199420884b71dca001c42e800b8a3e002a003c007010600041fe4025801e12dc332821305c6104411d8ee50b3e1dd4041848b0017011cb714007801e167c3ba8ee504c6001c3db8024800f009c00787e11dca0fd413189bb0cca01b4005812709fe001a005c06d001e098c33282130fc2002a036c00f0fc20fd433281eb00da18fa013c0830002003c2cf8093004e094c0af85710ded009e04b80030cca003c10987e104c6009c3db85510015025e04980030cca5c740418001001e1f849ce863f02be07b40f34093801e187c4dd402781060004007859f0eea1994109841113761f8477291df0476103428f93a5004d022604488408107003c30e89ba80db000c0f3400f80da003c30e81fc80db003c04981fc804f5a340fd861504990096194848a801f000c772866500da003c0138025004e020c0074025846a0004128866504421ebc31d91df004a108406f8055004a0a1c13489c481073b943b280478f3a0152013c00f0cca203c40887af0eca1d9c8ef8083008d003e0138665001e573439240938c3e0152007c665001e09b4053400f846a3b943328097001e0d24403852f0126108204bc6650131024ead9892104dd009e38f8665012e009c31f863b04621ebc407840d012608841b281ed261e1dec30f8630812f199404b80998b1e016204bc71f0cca14bc04b877b0132027c053d6690c3a015204fcee50cca011c0078b5f23bd0266136826511dd025e33296f900b1023e30b861900a9020e13680548103000c6074071a10a2dea02bd6e707e249aa022c00317fd0106020808280230fc4008809b002e015c03891e503660fe4022407181360fc400b801100ae3aa40299051035a01140a7814900aa2acc0478a4e80af026c1f880170022014c941889f20a2293c0268ab3029e0116008805301360fc400b9083008a3aa4941889f00ae293c7e68b471566051403881f307ee4922038d01b14ee4b7c1879096808b0044029809b07e2005c841804521620264643404581360fc400b812d0022014c1a68071048e47949ae8a4f1f9a406c5a391f1086a45d4457882f10c20114106407180e20044029809b07e2005c841838320a2027c04087ef2a960cfc0e8936b14ed020604d83f1002e00441c180532106414404f8f0b008a20bc44d8081149e0f3a040c09b002e0044785936b14ee020404b93e705f2492498a409f86322d9c83d82f9150e281a04cc0ef064a47949ae8fcd2592406a02bc01100ad023e9f3818a8103004404d833f2b7229da02bd283190d004604d842307e2017c39180110136017c5d083ff0e364bf404d94e5003a012c3a595e320da25dc41284330f11012e5f883c118110076b0d8bf48023026c053801101362e84215823508520cec00e805f01521c841568098803b012c027801c8023017c04d842301020d0419d801117c2023c02b809f00364f9c086409f813e026c053c3f30845027e04083410676004404782ab0152026610b8ef280af015c1f982ab147602a2047c08117c2036c047805e80af015c028801d863e02c2008c08101b6026c00e802d013e06440c380110132056a04fc0a71aa200b400e80530102036c04d805f084650645d0809e814f00b400e80530102036c04d805f084650645d08ab1013f4f9c08687f50f5e1eb4174809902c6166436f83f3055902661fa8422811f4f9cacd4081813610a4ab1823503a20262029c05301021c6c41e408180a6029ca2e809b0102023c1c183f1002e41ecb2083f717920f146438aaf01660fe47548b43015e21bc94182cb072a51c406d8374811f020402980a728ba026ca72809f2c8202a43fa87db257e0b3c8778227011e1c8c94a409f8136005c056809e81633bcc05440ad8102014c053945d07ea0fcc054801d1de602943fa80cb0fb60b42054cbc707822f2204fc0530e360b3a040c09f00a72a441fb809b28ba2a4404e83f1002e02048e490b12b46425c05882fd1e16014c0d7408181365174548809d07e2005c02a8191167a0fe4054833f015a3aa4059923f067200b41fb9543249246540408a76816700ec84b827f2162590409a896c815b2a4404d945d013a0fc400b80ad2c820fdc058c0eb17b902be14683950386321a056c33902060fdc1ae40a99522026c83d80a92b72007c28740a987f241ec07695b8814f5694051c7db0fe9027e38d95a2813b0fc4211409ba2be047204cc0c11aa22ac2049c66504420d24407408f8e961d24639408787e2057a040c3f907e207ca03ec7bd12c101ee0018f5280eb1f7c8d4949d0c460c52039c0030a1d006600c810e80db18740a84069825a091c2fc40678e961f4489989232bc60e6c377406382ae4fbc6ba4061854a007a02fc003152101765f483c11801016e60f840719050166001811c809b01340c88055800621a2026c2470322000c0d881a500b247b40268b2700aa3daa02cc19b00060644064810300b2015431440598322000c0cd81b1034a3f349758f6a80ab182c01ac18d031603249994033800603b2018c0b7020d00be3d380ac804f4e6c1154023893a1f9c2e74021846a08dcae64019818601b200bd26b184100565e883531895002e650968c80131ef43df8c36800b20f4844919c8007) (ReplayFast.packedGroup 6 0x34626e8070819f198c03840538006014a003c721000d003e007879a819b03d403940a9878202a205cc257017103263918058818f0f04052401392e62002003c0070025031600396508043001c0104037800e00da040c0070101030e0038c7680b7001c02d40c1800e100a05fc00703c102f600395b88177001c1e740b9800e2daa05bc0071a0102d60038cf68167001c63240b1800e320a057c007199d02b60038da88157001c6e240a5800e357a050c007147d02660038b90812f001c60f4085800e30b203dc007198101860038bdc80a3001c5bf4047800e2fda020c00718f500ce0038c3e806315c403840078fde017c00180d500661fbc0398041052e1eec000805100621c7c00383f1002e01843fb81a911161d14023406180c2000c07540318006035401987ef00e601041c980330fde01cc38f800100060fc400b8423010a1fbc04a80d5006601cc02082a30552018435e807b0e2a00c457c80cb01b61974052896280f7000c3f78055006601cc06a804100c2021404a83f10002108c00b882300f6014414b87bb014209e401e81a9114a1d141b682d5286e02f432e8bcb1dd20f7a030c0330fde01cc030805e810f55ec0384033810a00ca017d133005d02163f7808387f2017a03ecc47188a309436a8c3080eb349c01240498092185c9f794c680930154024815700bd01c603a83c100e101d60018c0280e32fac038871b00e21c8c03a8c5300061ef40008c5b00d2300c9588c5480e301c462c407580e21c8462c407180063d52033cc8106a62f7a02bc0010139004e1fb83f900ae26b41f8978d140626f4bbe8a7f148e004c51c405788ee019c0ac814b00ae16a42b9848d0dc1019e23b895b2e15015e23b8bd300a900f63df87f680772fb40008c66806f2d6412b8c648043361c14c8e28801b019c03e40058f7a0032000c001241a00046a380010e36000c0418075012e02ac000949d0c2e178c01280050336065c5158021078a3002010c001281222b448586990c8a341c05640058bc6000400287d900ae52740388617097a130412c84c72e6e009401b8e891d1e3a4401d812d07e23c6c010803d0c8a103201ec1a50bc61a6448688ed007a30246238c390b0a463201ece97025a3c6c2f186e90dd63a6417b8039073630045ff85850b6d00ee012825b00021f64a4e8071004a06d474388550042245434c864502dd00de02b806b0a7600940d681a7033e02c401b8fa9042200f421c882b07b222e40948138806f0094000949d006e24644568099007650940ee80ae806f015c03585390a7e0094000890b0d321914ae680b31f363c84010827b1f760c940438f8d010a08a4517803724ba3b3a059c90b0d3224fc29f97cf0a7214ec108803d087220a441583d9116a22e4755864f0272117c7ff88e50f1224bc1929271145e27344eb918713c902c602b806b0a7214fc012800104b252747d58fd31e463e74108803d105220ac43580af12161a6432295cd04f63ef4192829d1f1e021e9ae820f010d02be1c18919115a026413e96fd053d02b62d9816b0b623ffc6048c0711ca1ad41f340ab800201d402b84c70982000c3ec949d00e2020c2f180ab0c8a163c3a2806b004a02b434e94b503363a4a056d485121d02ae000807500ae025c30b84c70982000c3ec949d00e2096400280830bc601ac012817f0d2e04b4485890f115a209405594092dfa3112055cbff187230c40b580ab0f0d026604c8fff1872502c61b40ab9f5a1ba47eb4099988e502c62240978e420002041c08300063012041c3c5004901d68af800080af1c8c0004025814e0fe40418ac100ea1c8c035809700ae2b2c0128abf01062b0404c8ab915361ef404d85e308762adca4e871b15762b0c5b68abd13220fdc5628a79155d015e012951700d6026455c8e27115e000c02b83f7155d01d60198ac8804b009456480ab15961c6c04c806b004a2b240418ac10f7a2b0c03a92b1156502ae012920d1591026604c8097812e2b2204cc08f22be2b2c1248ab30fa2020c56087230e3601ac561807d0e960fc489987fe812f020c0198ac081071c8402a406b80d2025c5fa40698006303404c8003181a020c63f800718c6188c8af8c81293a312c0348c3d07f20fc44b8819516ad01a6204806b12ea01a447040078006303400383c718fd02661e28ac6800f000c60683c5158e001c04c8c1c8153000c072409b8006026a053c00317c102860018306813f000c1f7409580060cfa031c00329c9014600191b0804b000caa5401f80062cf200ec42f0229003e0288346800f000c00e800718ae018c5ab81db000630341498c81293200946254007800630340318b57000e320420487d1012e2fd437c8c3d0f7e026460e842306e2003c63f86210c0e312c3fa806d07ee15a43d787ad0fb62f6c8358c7528c631e413385d5185602ac9d980952902451c3728f08801f1efc0038c81000630340318b570fde03b406a8c6d0d7a099c00f82a518560a5c5ed800f0cb5026604b83f117e9025e001961a80c7025c56383c500c5025e13480890127020c63f4089a93201b2041c003224101b631097010d6204ec355406380063032023c36d05aa447a017c407005d009e0018c0507822fb2012c40f12a9003e1a982f92242100a005c61b00c5001e0128083001e167c3ba8665082212dc772800723be))) (q (ReplayFast.packedGroup 6 0xb4462f90890196036c3a5905500570fe413a401f800e003c00580110002091c00f85e300560734096814f0e461c6c03487210066003662f8c5d001a319a00fc007003b188c0294019800e005c0128011003200bc003801f048e006400b80250016004400780010bc600ac0e6812d029e1c8c38d80690066317c633874b003a4a1c7e8402f8c463f3200fc01900223e6400b8025001e00041fc83f11176539c7e7801f005e001c0e2935d006100be003800f002200640008f9907f222eca738fcf003e005c012802f00fe071c7c08031a7de01c2017c007002e009431181ce803300640038017004a002c008800f00020e0c123802f073e00c42f181cd025a053c391871b00d200cc62f8c670e9600749439086806300c40034033806600d44ba8856806b095c5a640338002095c5ad402f9802301460880bb17fe226403c89748033003c0088001005e0064003802f0063005c0128623149d00be00383f9002e00940058011001e00ac03b8007001e005c012800b00560e7c008800111761974a738fb10b4e313c391871b00d21dfc623874b210d00ae6008c050bca2ffa00cc0191809005e008800f0002064403a80170336068c1e28019980250146084017832200440078019009a005c7cc40198022003c0c88b03002f0fe41394011800600aa007c3f10006005c0038003001e004496b87db2b461ebc310800b29321c8c390802f0066013c03f84c5006a01b435383a30032091c06783f701c20d7cabe834b0e8a000c0348009044600c201ac007002200cc25f87210e464b5c1fc87db0016000c0078297293201a401a83f70002002403e894d2cc600c44448b5b185e019c570403587ee46fc03295f88067001c0088721000e52643108003001e0fdc1738393021900be00180568023000c000809d0006001c0079499004a0044014c029006a18e45964011a2120042014c03928662c9a008c61d002206cc9418b22801f001ca4c800107e218743fa91a908461ec41ca802b005e003c01081b30049003e003861d07ee1c848d483f10002108c391802b06be1fd43d8839500d60fe4007871b0112002c0db800900620c04529803318222ffc0148c0880670d4c0ba403180022f645ef92b1179100be003812303860222015c3f1002f000400b4021831644241bc8394803f000400f82e11885007e1c186470ca600ea009c721000f004c00f800700bd00660468090802700ac009802f004200641fa80730f7a22a4063402f80a200861fc80198056006420480808033004c015805900e61ef400f80232cc600dc037401380b200fc01b803f00320fcc010801f006201240118055011e1ea406980d70b32051c23380430b3a089c172875b0ce2004a00cc01f0066007c0188019005601cc3de89612266012402c801f004600dc03080472d3e01bc138829b015248ec216865a8043012402c80730f7a008401f8931121600bc01e8003006e022c4ae804706a60adcb3a403d8056012400f8023015e02fc01e80b90d3500be010803f003e00c400cc05900e6007c02a803700c2011c14d80188043016c01780b3003e00c406c801f00624efc233845527b200ac1f9804900e6008403d405b805e01cc1f9801f006201240508c170c224f649df883908aa119c07a80c3007e01ec16f80a507ee0f04023403f803e00ce01880d8805f0fcc00f802b009201cc3de80230d1a00bc05580c5006646941fd8084805f00ac03987bd12c244cc00f802309a6027a015c059016100863de87f712c21b4c452802e8027004c06340198f7a252c8c886152dd61664096845501c60e2a009c01f0046016401b806f2ba6000c1e880bd002600ac0b980a88027000c02c83d1084602f400f8023006e01bcae9802100aa01cc01f861500261914043936b0031004e00f800300b202f401b95d30046008400996fd00e500fe00f802300de1ef401f969e806f007c0118003004201541f88157013e02c404b805b010600c406b96f10bc600dc39a80b28107007c011809f02e60252028c01f004601ba015c56d17f202dc02880b50ca600aa024c049003d01ee01880cc807b00f4057404181b646aa01ec64d00f500ce60b853b0159007e01e8093003e00cc02380010f7e010406f87f7114a020405880972eb64ac489587450132030a020c0590106025401980c100821efc06480b1126225ccb2380e70fee22944988973080e0444a40880309961e8c32296a903aa076c06a40c180820304064c7490161030601e80330f7e0fcc498893f01821e2204cc2d52eb100f601e805e810b026460b403d8192020401980b10fa210243df83f700c20344042803d114a52043a283f9012a03943df95372e42010416a873f06da132cb56807281a30fe41fb8061019202c401987bf010210243e88095244e1fdc32288a501a203961f8809681a30dc44b4969902260754068804081a700c430c80d70b32119c066c0cd01c9010e02180d28133095c04c40e780060292063c0b70006031a072c0d312b201c2071c7a71711037e1f88046819b046c02188cd02c9008e011871f019a1c64011c56f0006037c7ab85ff0046055c8da805e81bf46d4bc58724819b17fc2b78599236a030c22a91b5019903765b28bee8123024406940d9a292015206bc0310b35034606880d480e318f403840d58c7e01c2069c64100e1) (q (ReplayFast.packedGroup 3 0x41f884230012008c008800f0322002c03a85f307f25e4c139860b20a1002e1e280448013015c0038011001e000400b8019003a1c8c034862300121c84005824104662d540068c048017001c3908017031e4c54016801b06f20c9a004c4c5000e00643918623003e074c096800f0a6e01a4005872100120fdc4a5878b11c633d400a94091381007e00b800f04660424015401d8e36001a00cc0170022009488480290041005e0038017004a006400e8017004a0064008800f0002178c00f802f0196036c02083f904ea2d5426281d0805f001c05182d0803f001c00b80250032007c008800f0002319c391871b00d2) (ReplayFast.packedGroup 2 0x18001001a029a001c003000e000400e800f00160024035801301ba001401382b100950016000801d009601ac004874b001e004c002832329122a24353400981360022003c723000d003e9f38006801b188c003400b80060172004c0630003000c0038009000251bc0124001800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40509 : (runProg 6 (evenMask 217) (s40509,get4 s40509 0) p40509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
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
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h32 h46 h54 h61 h64 h84 h94 h96 h100 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s40509 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3234 u61 61) u64 64),Z7316,(R u1 Z4 1)⟩,⟨Z654,Z4244,Z654,Z654⟩,⟨(R u32 Z1554 32),(R (R Z5093 u20 20) u84 84),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2271,Z5781,Z2271,Z2271⟩⟩,⟨⟨(R Z188 u84 84),Z3522,Z7579,(R Z188 u84 84)⟩,⟨(R u1 Z823 1),Z4646,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,(R (R Z5191 u20 20) u84 84),Z1757,Z1757⟩,⟨Z2448,Z6742,Z2448,Z2448⟩⟩,⟨⟨(R u71 Z365 71),Z3753,Z7822,(R u71 Z365 71)⟩,⟨Z1088,Z4857,Z1088,Z1088⟩,⟨Z1963,Z5338,Z1963,Z1963⟩,⟨(R u116 Z2649 116),Z6984,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z529,Z3974,Z529,Z529⟩,⟨(R u121 Z1279 121),Z4951,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2131,Z5474,Z2131,Z2131⟩,⟨Z2877,Z7164,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3326,Z7378,(R u65 Z25 65)⟩,⟨(R u7 Z713 7),Z4306,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1600 u96 96),(R (R Z5114 u20 20) u84 84),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2287,Z5810,Z2287,Z2287⟩⟩,⟨⟨Z292,Z3593,Z7672,Z292⟩,⟨Z897,Z4737,Z897,Z897⟩,⟨Z1817,Z5264,Z1817,Z1817⟩,⟨Z2487,Z6788,Z2487,Z2487⟩⟩,⟨⟨(R u65 Z424 65),Z3783,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1129,Z4875,Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z5383,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z7045,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨Z555,Z4041,Z555,Z555⟩,⟨Z1352,Z5017,Z1352,Z1352⟩,⟨(R (R Z2188 u110 110) u122 122),Z5501,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z2940 57),Z7198,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3386,Z7437,(R u1 Z41 1)⟩,⟨(R u71 Z749 71),Z4418,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),(R (R Z5156 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5846,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z3645,Z7714,(R u7 Z316 7)⟩,⟨(R Z942 u20 20),(R (R Z4762 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5283,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u121 Z2542 121),Z6894,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z462,Z3829,Z462,Z462⟩,⟨(R u71 Z1169 71),Z4903,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2052 u36 36),Z5403,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7069,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z581,(R (R Z4126 u20 20) u84 84),Z581,Z581⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5053,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2222,Z5579,Z2222,Z2222⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7244,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3452,Z7470,(R u7 (R u1 Z89 1) 7)⟩,⟨Z785,Z4586,Z785,Z785⟩,⟨(R Z1736 u36 36),(R (R Z5174 u20 20) u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2428,Z6041,Z2428,Z2428⟩⟩,⟨⟨(R u71 Z333 71),Z3708,Z7781,(R u71 Z333 71)⟩,⟨Z1050,Z4792,Z1050,Z1050⟩,⟨Z1911,Z5308,Z1911,Z1911⟩,⟨(R (R Z2611 u118 118) u122 122),Z6932,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z490,Z3873,Z490,Z490⟩,⟨(R Z1231 u84 84),Z4926,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u100 Z2075 100),Z5454,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2855,Z7119,Z2855,Z2855⟩⟩,⟨⟨Z620,(R (R Z4171 u20 20) u84 84),Z620,Z620⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5073 u20 20) u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2241,Z5754,Z2241,Z2241⟩,⟨(R u121 Z3055 121),Z7286,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3257,Z7337,(R u1 Z12 1)⟩,⟨(R (R Z676 u30 30) u46 46),Z4258,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u32 Z1560 32),(R (R Z5097 u20 20) u84 84),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2275,Z5788,Z2275,Z2275⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3531,Z7627,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z847 65),Z4668,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1779,Z5202,Z1779,Z1779⟩,⟨Z2452,Z6751,Z2452,Z2452⟩⟩,⟨⟨(R u71 Z369 71),Z3758,Z7827,(R u71 Z369 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4862,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5368,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2656,Z7002,Z2656,Z2656⟩⟩,⟨⟨Z541,(R (R Z3980 u20 20) u84 84),Z541,Z541⟩,⟨(R u28 Z1302 28),Z4961,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2157 u46 46),Z5481,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7173,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3351,Z7384,(R u65 Z29 65)⟩,⟨(R u7 Z720 7),Z4312,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1604 u96 96),(R (R Z5143 u20 20) u84 84),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2310,Z5816,Z2310,Z2310⟩⟩,⟨⟨Z296,Z3610,Z7684,Z296⟩,⟨Z910,Z4747,Z910,Z910⟩,⟨(R u100 Z1848 100),Z5268,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2502 u110 110),Z6852,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u65 Z431 65),Z3801,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1139 7),Z4882,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),Z5388,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2735,Z7049,Z2735,Z2735⟩⟩,⟨⟨Z561,(R (R Z4052 u20 20) u84 84),Z561,Z561⟩,⟨Z1379,Z5027,Z1379,Z1379⟩,⟨Z2198,Z5540,Z2198,Z2198⟩,⟨(R u57 Z2947 57),Z7219,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3422,Z7441,(R u1 Z45 1)⟩,⟨Z759,Z4554,Z759,Z759⟩,⟨(R u65 Z1698 65),(R (R Z5161 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2404,Z5852,Z2404,Z2404⟩⟩,⟨⟨(R u71 Z320 71),Z3661,Z7720,(R u71 Z320 71)⟩,⟨Z961,(R (R Z4766 u20 20) u84 84),Z961,Z961⟩,⟨(R u100 Z1866 100),Z5290,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2550 121),Z6898,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z472,Z3835,Z472,Z472⟩,⟨(R u71 Z1175 71),(R (R Z4907 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2058,Z5408,Z2058,Z2058⟩,⟨Z2827,Z7075,Z2827,Z2827⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4136 u20 20) u84 84),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R (R Z5058 u20 20) u84 84),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2226,Z5715,Z2226,Z2226⟩,⟨(R u57 Z3021 57),Z7258,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3471,Z7482,(R u71 (R u65 Z115 65) 71)⟩,⟨Z797,Z4596,Z797,Z797⟩,⟨(R u100 Z1741 100),(R (R Z5178 u20 20) u84 84),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2432,Z6497,Z2432,Z2432⟩⟩,⟨⟨(R u7 Z337 7),Z3716,Z7788,(R u7 Z337 7)⟩,⟨Z1060,Z4798,Z1060,Z1060⟩,⟨Z1921,Z5316,Z1921,Z1921⟩,⟨Z2632,Z6937,Z2632,Z2632⟩⟩,⟨⟨Z499,Z3877,Z499,Z499⟩,⟨(R u57 Z1239 57),Z4934,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),Z5462,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2862,Z7140,Z2862,Z2862⟩⟩,⟨⟨Z631,(R (R Z4178 u20 20) u84 84),Z631,Z631⟩,⟨(R u94 Z1479 94),(R (R Z5079 u20 20) u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2246,Z5759,Z2246,Z2246⟩,⟨(R u121 Z3059 121),Z7294,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3261 u125 125) u128 128),Z7346,(R u1 Z16 1)⟩,⟨(R u94 Z681 94),Z4278,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1579,(R (R Z5101 u20 20) u84 84),Z1579,Z1579⟩,⟨(R u100 Z2279 100),Z5799,(R u100 Z2279 100),(R u100 Z2279 100)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3547,Z7640,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z854 65),Z4714,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1790 u36 36),Z5212,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2461,Z6757,Z2461,Z2461⟩⟩,⟨⟨(R u1 Z389 1),Z3762,Z7836,(R u1 Z389 1)⟩,⟨(R u94 Z1107 94),Z4866,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u7 Z1984 7),Z5373,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2665,Z7023,Z2665,Z2665⟩⟩,⟨⟨Z546,Z3990,Z546,Z546⟩,⟨Z1322,Z4977,Z1322,Z1322⟩,⟨Z2164,Z5490,Z2164,Z2164⟩,⟨Z2914,Z7183,Z2914,Z2914⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3357,Z7407,(R u65 Z33 65)⟩,⟨(R u71 Z733 71),Z4349,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u32 Z1614 32),(R (R Z5148 u20 20) u84 84),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5830,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),Z3617,Z7701,(R u7 Z304 7)⟩,⟨(R Z914 u84 84),(R (R Z4752 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5273,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6885,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨Z446,Z3818,Z446,Z446⟩,⟨(R u7 Z1146 7),Z4886,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z5393,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7056,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u28 Z565 28),Z4084,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1386,Z5038,Z1386,Z1386⟩,⟨Z2207,Z5550,Z2207,Z2207⟩,⟨(R u121 Z2957 121),Z7224,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3428,Z7457,(R u65 Z66 65)⟩,⟨Z771,Z4564,Z771,Z771⟩,⟨(R u65 Z1704 65),(R (R Z5165 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2411,Z5862,Z2411,Z2411⟩⟩,⟨⟨(R u71 Z325 71),Z3670,Z7731,(R u71 Z325 71)⟩,⟨(R Z968 u84 84),Z4777,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1894,Z5298,Z1894,Z1894⟩,⟨(R (R Z2581 u52 52) u54 54),Z6913,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨Z479,Z3858,Z479,Z479⟩,⟨(R u32 Z1196 32),(R (R Z4914 u20 20) u84 84),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u100 Z2067 100),Z5414,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2838,Z7081,Z2838,Z2838⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z4152 u20 20) u84 84),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1447,(R (R Z5064 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2233,Z5736,Z2233,Z2233⟩,⟨(R u57 Z3031 57),Z7264,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨Z141,Z3500,Z7503,Z141⟩,⟨Z806,Z4616,Z806,Z806⟩,⟨(R u100 Z1749 100),(R (R Z5182 u20 20) u84 84),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2437,Z6715,Z2437,Z2437⟩⟩,⟨⟨(R u7 Z341 7),Z3729,Z7795,(R u7 Z341 7)⟩,⟨Z1072,Z4809,Z1072,Z1072⟩,⟨Z1925,Z5321,Z1925,Z1925⟩,⟨(R u116 Z2640 116),Z6950,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z515,Z3881,Z515,Z515⟩,⟨(R u57 Z1248 57),Z4941,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2115 121),Z5466,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2866,Z7148,Z2866,Z2866⟩⟩,⟨⟨Z644,(R (R Z4182 u20 20) u84 84),Z644,Z644⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5083 u20 20) u84 84),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2254,Z5768,Z2254,Z2254⟩,⟨(R u28 Z3081 28),Z7299,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3321,Z7363,(R u65 Z20 65)⟩,⟨(R Z700 u110 110),Z4290,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1594,(R (R Z5109 u20 20) u84 84),Z1594,Z1594⟩,⟨(R u100 Z2283 100),Z5805,(R u100 Z2283 100),(R u100 Z2283 100)⟩⟩,⟨⟨Z270,Z3581,Z7659,Z270⟩,⟨Z871,Z4732,Z871,Z871⟩,⟨(R u100 Z1796 100),Z5220,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6763,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z3776,Z7845,(R u65 Z415 65)⟩,⟨Z1114,Z4871,Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z5377,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z7037,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨Z551,Z4012,Z551,Z551⟩,⟨(R u28 Z1343 28),Z5011,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5497,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 Z2935 57),Z7193,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,Z7423,(R u1 Z37 1)⟩,⟨(R u71 Z742 71),Z4408,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R (R Z5152 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2336,Z5841,Z2336,Z2336⟩⟩,⟨⟨(R u7 Z309 7),Z3633,Z7707,(R u7 Z309 7)⟩,⟨Z935,(R (R Z4758 u20 20) u84 84),Z935,Z935⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5278,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u57 Z2518 57),Z6889,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z456,Z3824,Z456,Z456⟩,⟨(R u71 Z1161 71),Z4896,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2038,Z5398,Z2038,Z2038⟩,⟨Z2764,Z7061,Z2764,Z2764⟩⟩,⟨⟨Z574,Z4113,Z574,Z574⟩,⟨(R Z1390 u92 92),Z5045,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2216,Z5570,Z2216,Z2216⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7239,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3445,Z7464,(R u65 Z70 65)⟩,⟨(R u32 Z775 32),Z4580,(R u32 Z775 32),(R u32 Z775 32)⟩,⟨Z1729,(R (R Z5170 u20 20) u84 84),Z1729,Z1729⟩,⟨Z2424,Z5869,Z2424,Z2424⟩⟩,⟨⟨(R u71 Z329 71),Z3690,Z7776,(R u71 Z329 71)⟩,⟨Z1032,Z4784,Z1032,Z1032⟩,⟨Z1902,Z5303,Z1902,Z1902⟩,⟨(R u116 Z2589 116),Z6921,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z486,Z3862,Z486,Z486⟩,⟨Z1212,(R (R Z4919 u20 20) u84 84),Z1212,Z1212⟩,⟨Z2071,Z5424,Z2071,Z2071⟩,⟨Z2851,Z7091,Z2851,Z2851⟩⟩,⟨⟨Z605,(R (R Z4162 u20 20) u84 84),Z605,Z605⟩,⟨Z1464,(R (R Z5068 u20 20) u84 84),Z1464,Z1464⟩,⟨Z2237,Z5742,Z2237,Z2237⟩,⟨(R u121 Z3045 121),Z7274,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3506,Z7521,(R (R Z165 u20 20) u36 36)⟩,⟨(R Z810 u96 96),Z4635,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u100 Z1753 100),(R (R Z5187 u20 20) u84 84),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2441,Z6732,Z2441,Z2441⟩⟩,⟨⟨(R u71 Z361 71),Z3738,Z7811,(R u71 Z361 71)⟩,⟨Z1076,Z4817,Z1076,Z1076⟩,⟨(R (R Z1948 u46 46) u54 54),Z5326,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u116 Z2645 116),Z6976,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z522,Z3885,Z522,Z522⟩,⟨(R u121 Z1271 121),Z4946,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),Z5470,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2873,Z7157,Z2873,Z2873⟩⟩,⟨⟨Z650,Z4215,Z650,Z650⟩,⟨(R u126 (R u94 Z1545 94) 126),(R (R Z5087 u20 20) u84 84),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R Z2264 u36 36),Z5773,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3211,Z7304,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3235 u61 61) u64 64),Z7328,(R u1 Z5 1)⟩,⟨Z657,Z4248,Z657,Z657⟩,⟨(R u32 Z1555 32),(R (R Z5094 u20 20) u84 84),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2272,Z5782,Z2272,Z2272⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3524,Z7601,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z840 65),Z4652,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,(R (R Z5192 u20 20) u84 84),Z1758,Z1758⟩,⟨Z2449,Z6743,Z2449,Z2449⟩⟩,⟨⟨(R u71 Z366 71),Z3754,Z7823,(R u71 Z366 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4859,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5339,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2651,Z6985,Z2651,Z2651⟩⟩,⟨⟨Z535,Z3976,Z535,Z535⟩,⟨Z1288,Z4955,Z1288,Z1288⟩,⟨Z2138,Z5476,Z2138,Z2138⟩,⟨Z2878,Z7166,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3328,Z7379,(R u65 Z26 65)⟩,⟨(R u7 Z714 7),Z4308,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1601 u96 96),(R (R Z5138 u20 20) u84 84),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u100 Z2288 100),Z5812,(R u100 Z2288 100),(R u100 Z2288 100)⟩⟩,⟨⟨Z293,Z3595,Z7674,Z293⟩,⟨Z899,Z4744,Z899,Z899⟩,⟨(R u100 Z1845 100),Z5265,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2489,Z6789,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z427 65),Z3784,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1132 7),Z4876,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),Z5384,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 (R u100 Z2709 100) 116),Z7046,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u28 Z556 28),Z4042,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1358,Z5019,Z1358,Z1358⟩,⟨Z2189,Z5504,Z2189,Z2189⟩,⟨(R u57 Z2941 57),Z7199,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3388,Z7438,(R u1 Z42 1)⟩,⟨(R u71 Z751 71),Z4516,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),(R (R Z5158 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2347 u125 125),Z5848,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z3647,Z7715,(R u7 Z317 7)⟩,⟨Z943,(R (R Z4763 u20 20) u84 84),Z943,Z943⟩,⟨(R u100 Z1862 100),Z5284,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2544 121),Z6895,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z467,Z3830,Z467,Z467⟩,⟨(R u71 Z1171 71),(R (R Z4904 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2053 u36 36),Z5404,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2771 u125 125),Z7070,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z583,(R (R Z4128 u20 20) u84 84),Z583,Z583⟩,⟨(R u28 Z1397 28),Z5054,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2223,Z5582,Z2223,Z2223⟩,⟨Z3018,Z7245,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3454,Z7473,(R u7 (R u1 Z99 1) 7)⟩,⟨Z788,Z4590,Z788,Z788⟩,⟨(R Z1738 u36 36),(R (R Z5175 u20 20) u84 84),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2429,Z6057,Z2429,Z2429⟩⟩,⟨⟨Z334,Z3710,Z7782,Z334⟩,⟨Z1053,Z4793,Z1053,Z1053⟩,⟨Z1914,Z5310,Z1914,Z1914⟩,⟨Z2613,Z6933,Z2613,Z2613⟩⟩,⟨⟨Z491,Z3874,Z491,Z491⟩,⟨(R (R Z1233 u84 84) u96 96),Z4927,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2076,Z5456,Z2076,Z2076⟩,⟨Z2856,Z7121,Z2856,Z2856⟩⟩,⟨⟨Z621,(R (R Z4172 u20 20) u84 84),Z621,Z621⟩,⟨(R u94 Z1474 94),(R (R Z5074 u20 20) u84 84),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2242,Z5755,Z2242,Z2242⟩,⟨(R u121 Z3056 121),Z7287,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3258 u125 125) u128 128),Z7339,(R u1 Z13 1)⟩,⟨(R (R Z677 u30 30) u46 46),Z4260,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u32 Z1562 32),(R (R Z5098 u20 20) u84 84),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u100 Z2276 100),Z5791,(R u100 Z2276 100),(R u100 Z2276 100)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3534,Z7634,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z849 65),Z4670,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1787 u36 36),Z5204,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2453,Z6753,Z2453,Z2453⟩⟩,⟨⟨(R u71 Z370 71),Z3759,Z7829,(R u71 Z370 71)⟩,⟨Z1103,Z4863,Z1103,Z1103⟩,⟨(R (R Z1976 u110 110) u118 118),Z5369,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2657,Z7005,Z2657,Z2657⟩⟩,⟨⟨Z543,Z3984,Z543,Z543⟩,⟨(R Z1313 u30 30),Z4962,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2159 u46 46),Z5483,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7179,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3352,Z7388,(R u65 Z30 65)⟩,⟨(R u7 Z722 7),Z4316,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1605,(R (R Z5145 u20 20) u84 84),Z1605,Z1605⟩,⟨Z2313,Z5821,Z2313,Z2313⟩⟩,⟨⟨Z297,Z3613,Z7697,Z297⟩,⟨(R Z911 u84 84),Z4749,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1849 100),Z5270,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6866,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨Z436,Z3803,Z436,Z436⟩,⟨(R u7 Z1141 7),Z4883,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z5389,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2738,Z7050,Z2738,Z2738⟩⟩,⟨⟨(R u28 Z562 28),Z4058,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1381,Z5032,Z1381,Z1381⟩,⟨Z2200,Z5542,Z2200,Z2200⟩,⟨(R (R u57 Z2948 57) u61 61),Z7220,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3424,Z7443,(R u65 Z62 65)⟩,⟨(R u32 Z761 32),Z4556,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u65 Z1700 65),(R (R Z5162 u20 20) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2405,Z5855,Z2405,Z2405⟩⟩,⟨⟨(R u71 Z321 71),Z3663,Z7723,(R u71 Z321 71)⟩,⟨(R Z964 u84 84),(R (R Z4767 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,Z5294,Z1871,Z1871⟩,⟨(R u121 Z2551 121),Z6900,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z476,Z3839,Z476,Z476⟩,⟨Z1177,(R (R Z4910 u20 20) u84 84),Z1177,Z1177⟩,⟨Z2059,Z5410,Z2059,Z2059⟩,⟨Z2830,Z7077,Z2830,Z2830⟩⟩,⟨⟨Z594,(R (R Z4146 u20 20) u84 84),Z594,Z594⟩,⟨(R u32 (R u28 Z1407 28) 32),(R (R Z5059 u20 20) u84 84),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2228,Z5723,Z2228,Z2228⟩,⟨(R u57 Z3022 57),Z7260,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3489,Z7483,(R u71 (R u65 Z125 65) 71)⟩,⟨Z799,Z4611,Z799,Z799⟩,⟨Z1743,(R (R Z5179 u20 20) u84 84),Z1743,Z1743⟩,⟨Z2433,Z6521,Z2433,Z2433⟩⟩,⟨⟨(R u7 Z338 7),Z3718,Z7790,(R u7 Z338 7)⟩,⟨Z1062,Z4799,Z1062,Z1062⟩,⟨Z1922,Z5317,Z1922,Z1922⟩,⟨Z2633,Z6939,Z2633,Z2633⟩⟩,⟨⟨Z503,Z3878,Z503,Z503⟩,⟨(R u57 Z1242 57),Z4935,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),Z5463,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2863,Z7141,Z2863,Z2863⟩⟩,⟨⟨Z632,(R (R Z4179 u20 20) u84 84),Z632,Z632⟩,⟨Z1485,(R (R Z5080 u20 20) u84 84),Z1485,Z1485⟩,⟨Z2248,Z5760,Z2248,Z2248⟩,⟨(R u121 Z3060 121),Z7295,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3263 u125 125),Z7349,(R u1 Z17 1)⟩,⟨(R u94 Z684 94),Z4282,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1590,(R (R Z5105 u20 20) u84 84),Z1590,Z1590⟩,⟨Z2280,Z5800,Z2280,Z2280⟩⟩,⟨⟨Z247,Z3550,Z7642,Z247⟩,⟨(R u65 Z856 65),Z4716,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,Z5215,Z1791,Z1791⟩,⟨Z2463,Z6759,Z2463,Z2463⟩⟩,⟨⟨(R u1 Z392 1),Z3763,Z7837,(R u1 Z392 1)⟩,⟨Z1108,Z4867,Z1108,Z1108⟩,⟨(R u7 Z1986 7),Z5374,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z2693 116),Z7030,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z547,Z3996,Z547,Z547⟩,⟨(R u94 Z1331 94),Z5007,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2166,Z5492,Z2166,Z2166⟩,⟨(R u116 Z2923 116),Z7184,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,Z7414,(R u65 Z34 65)⟩,⟨(R u71 Z736 71),Z4362,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R (R Z5149 u20 20) u84 84),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5833,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),Z3619,Z7702,(R u7 Z305 7)⟩,⟨Z915,(R (R Z4753 u20 20) u84 84),Z915,Z915⟩,⟨(R u100 Z1853 100),Z5274,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2507,Z6886,Z2507,Z2507⟩⟩,⟨⟨Z447,Z3821,Z447,Z447⟩,⟨(R u7 Z1148 7),Z4887,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z5395,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2757,Z7057,Z2757,Z2757⟩⟩,⟨⟨(R u28 Z566 28),Z4086,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1387,Z5040,Z1387,Z1387⟩,⟨Z2208,Z5556,Z2208,Z2208⟩,⟨(R u121 Z2961 121),Z7233,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3430,Z7458,(R u65 Z67 65)⟩,⟨(R u32 Z772 32),Z4567,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1706,(R (R Z5166 u20 20) u84 84),Z1706,Z1706⟩,⟨Z2413,Z5864,Z2413,Z2413⟩⟩,⟨⟨(R u71 Z326 71),Z3674,Z7769,(R u71 Z326 71)⟩,⟨Z969,Z4781,Z969,Z969⟩,⟨Z1897,Z5299,Z1897,Z1897⟩,⟨(R (R Z2582 u52 52) u54 54),Z6918,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨Z480,Z3859,Z480,Z480⟩,⟨(R u32 Z1197 32),(R (R Z4915 u20 20) u84 84),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u100 Z2068 100),Z5417,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2839,Z7087,Z2839,Z2839⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4154 u20 20) u84 84),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1458,(R (R Z5065 u20 20) u84 84),Z1458,Z1458⟩,⟨Z2234,Z5738,Z2234,Z2234⟩,⟨(R u57 Z3032 57),Z7265,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3501,Z7508,(R Z162 u20 20)⟩,⟨(R Z807 u96 96),Z4618,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u100 Z1750 100),(R (R Z5183 u20 20) u84 84),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2438,Z6716,Z2438,Z2438⟩⟩,⟨⟨(R u7 Z342 7),Z3732,Z7798,(R u7 Z342 7)⟩,⟨Z1073,Z4811,Z1073,Z1073⟩,⟨Z1928,Z5322,Z1928,Z1928⟩,⟨(R u116 Z2642 116),Z6955,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z517,Z3882,Z517,Z517⟩,⟨(R u121 Z1265 121),Z4942,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2117 121),Z5467,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2868,Z7153,Z2868,Z2868⟩⟩,⟨⟨Z646,(R (R Z4183 u20 20) u84 84),Z646,Z646⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5084 u20 20) u84 84),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2255,Z5769,Z2255,Z2255⟩,⟨(R (R Z3092 u52 52) u64 64),Z7300,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3322,Z7366,(R u65 Z21 65)⟩,⟨Z705,Z4294,Z705,Z705⟩,⟨Z1595,(R (R Z5110 u20 20) u84 84),Z1595,Z1595⟩,⟨Z2284,Z5806,Z2284,Z2284⟩⟩,⟨⟨Z286,Z3585,Z7660,Z286⟩,⟨Z882,(R (R Z4733 u20 20) u84 84),Z882,Z882⟩,⟨(R u100 Z1797 100),Z5232,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6764,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z3778,Z7847,(R u65 Z418 65)⟩,⟨(R u94 Z1116 94),Z4872,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u7 Z1993 7),Z5378,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z7038,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u28 Z552 28),Z4014,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1346 28),Z5013,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5498,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u57 Z2936 57),Z7194,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3382,Z7430,(R u1 Z38 1)⟩,⟨(R u71 Z745 71),Z4412,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),(R (R Z5153 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5842,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z312 7),Z3635,Z7708,(R u7 Z312 7)⟩,⟨(R Z938 u20 20),(R (R Z4759 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1857 100),Z5279,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2535 121),Z6890,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z458,Z3825,Z458,Z458⟩,⟨(R u71 Z1163 71),Z4899,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2044,Z5399,Z2044,Z2044⟩,⟨(R (R Z2766 u118 118) u125 125),Z7063,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z576,Z4114,Z576,Z576⟩,⟨(R Z1391 u92 92),Z5046,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2217,Z5575,Z2217,Z2217⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7240,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3446,Z7465,(R u65 Z71 65)⟩,⟨(R u32 Z777 32),Z4581,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1732,(R (R Z5171 u20 20) u84 84),Z1732,Z1732⟩,⟨Z2425,Z5871,Z2425,Z2425⟩⟩,⟨⟨(R u71 Z330 71),Z3691,Z7777,(R u71 Z330 71)⟩,⟨Z1044,Z4785,Z1044,Z1044⟩,⟨Z1903,Z5304,Z1903,Z1903⟩,⟨(R u116 Z2590 116),Z6923,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z487,Z3863,Z487,Z487⟩,⟨Z1224,(R (R Z4920 u20 20) u84 84),Z1224,Z1224⟩,⟨Z2072,Z5425,Z2072,Z2072⟩,⟨Z2852,Z7092,Z2852,Z2852⟩⟩,⟨⟨Z609,(R (R Z4166 u20 20) u84 84),Z609,Z609⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5070 u20 20) u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2238,Z5746,Z2238,Z2238⟩,⟨(R u121 Z3046 121),Z7279,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3517,Z7535,(R (R Z166 u20 20) u36 36)⟩,⟨Z811,Z4636,Z811,Z811⟩,⟨(R u100 Z1754 100),(R (R Z5188 u20 20) u84 84),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2443,Z6733,Z2443,Z2443⟩⟩,⟨⟨(R u71 Z362 71),Z3739,Z7812,(R u71 Z362 71)⟩,⟨Z1077,Z4822,Z1077,Z1077⟩,⟨(R (R Z1949 u46 46) u54 54),Z5330,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u116 Z2646 116),Z6978,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z523,Z3886,Z523,Z523⟩,⟨(R u121 Z1274 121),Z4947,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2125 121),Z5471,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2874,Z7158,Z2874,Z2874⟩⟩,⟨⟨Z651,Z4216,Z651,Z651⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5088 u20 20) u84 84),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R Z2267 u36 36),Z5774,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3231,Z7306,Z3231,Z3231⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3254,Z7332,(R u1 Z6 1)⟩,⟨Z663,Z4254,Z663,Z663⟩,⟨(R u32 Z1556 32),(R (R Z5095 u20 20) u84 84),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u100 Z2273 100),Z5784,(R u100 Z2273 100),(R u100 Z2273 100)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3525,Z7602,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z843 65),Z4660,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,Z5197,Z1763,Z1763⟩,⟨Z2450,Z6744,Z2450,Z2450⟩⟩,⟨⟨(R u71 Z367 71),Z3756,Z7824,(R u71 Z367 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4860,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1973 u118 118),Z5366,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2652,Z6988,Z2652,Z2652⟩⟩,⟨⟨Z538,(R (R Z3978 u20 20) u84 84),Z538,Z538⟩,⟨(R u28 Z1290 28),Z4959,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2145,Z5477,Z2145,Z2145⟩,⟨Z2888,Z7167,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3335,Z7380,(R u65 Z27 65)⟩,⟨(R u7 Z716 7),Z4310,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1602 u96 96),(R (R Z5139 u20 20) u84 84),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2291,Z5814,Z2291,Z2291⟩⟩,⟨⟨Z294,Z3596,Z7678,Z294⟩,⟨Z908,Z4745,Z908,Z908⟩,⟨(R u100 Z1846 100),Z5266,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2498,Z6798,Z2498,Z2498⟩⟩,⟨⟨(R u65 Z428 65),Z3786,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1135 7),Z4879,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),Z5385,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7047,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u28 Z558 28),Z4044,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1359,Z5020,Z1359,Z1359⟩,⟨Z2194,Z5506,Z2194,Z2194⟩,⟨(R u57 Z2945 57),Z7211,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3390,Z7439,(R u1 Z43 1)⟩,⟨Z754,Z4528,Z754,Z754⟩,⟨(R u65 Z1694 65),(R (R Z5159 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2401,Z5850,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z318 71),Z3649,Z7717,(R u71 Z318 71)⟩,⟨Z954,(R (R Z4764 u20 20) u84 84),Z954,Z954⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5288,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u121 Z2547 121),Z6896,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z469,Z3831,Z469,Z469⟩,⟨(R u71 Z1172 71),(R (R Z4905 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2055 u36 36),Z5406,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2825,Z7071,Z2825,Z2825⟩⟩,⟨⟨Z585,(R (R Z4130 u20 20) u84 84),Z585,Z585⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5056,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2224,Z5584,Z2224,Z2224⟩,⟨(R u57 Z3019 57),Z7247,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3456,Z7475,(R u7 (R u1 Z100 1) 7)⟩,⟨Z791,Z4594,Z791,Z791⟩,⟨(R u100 Z1739 100),(R (R Z5176 u20 20) u84 84),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2430,Z6257,Z2430,Z2430⟩⟩,⟨⟨(R u7 Z335 7),Z3712,Z7783,(R u7 Z335 7)⟩,⟨Z1056,Z4795,Z1056,Z1056⟩,⟨Z1919,Z5312,Z1919,Z1919⟩,⟨Z2625,Z6934,Z2625,Z2625⟩⟩,⟨⟨Z492,Z3875,Z492,Z492⟩,⟨(R (R Z1234 u84 84) u96 96),Z4931,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2080,Z5457,Z2080,Z2080⟩,⟨Z2859,Z7124,Z2859,Z2859⟩⟩,⟨⟨Z625,(R (R Z4175 u20 20) u84 84),Z625,Z625⟩,⟨(R u94 Z1475 94),(R (R Z5077 u20 20) u84 84),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2243,Z5756,Z2243,Z2243⟩,⟨(R u121 Z3057 121),Z7289,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3259 u125 125) u128 128),Z7340,(R u1 Z14 1)⟩,⟨(R (R Z678 u30 30) u46 46),Z4274,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u32 Z1563 32),(R (R Z5099 u20 20) u84 84),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u100 Z2277 100),Z5794,(R u100 Z2277 100),(R u100 Z2277 100)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3545,Z7636,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z851 65),Z4702,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1788 u36 36),Z5206,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2454,Z6755,Z2454,Z2454⟩⟩,⟨⟨Z386,Z3760,Z7831,Z386⟩,⟨(R u94 Z1104 94),Z4864,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1977,Z5371,Z1977,Z1977⟩,⟨Z2658,Z7010,Z2658,Z2658⟩⟩,⟨⟨Z544,Z3986,Z544,Z544⟩,⟨(R u94 Z1319 94),Z4964,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R Z2161 u46 46),Z5486,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u116 Z2910 116),Z7180,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3353,Z7392,(R u65 Z31 65)⟩,⟨(R u7 Z723 7),Z4330,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R (R Z5146 u20 20) u84 84),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5826,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨Z298,Z3614,Z7698,Z298⟩,⟨(R Z912 u84 84),Z4750,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5271,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6878,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨Z440,Z3805,Z440,Z440⟩,⟨(R u7 Z1143 7),Z4884,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z5390,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7053,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u28 Z563 28),Z4060,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1384,Z5034,Z1384,Z1384⟩,⟨Z2204,Z5546,Z2204,Z2204⟩,⟨(R u121 Z2955 121),Z7222,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3425,Z7454,(R u65 Z63 65)⟩,⟨(R u32 Z768 32),Z4560,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u65 Z1701 65),(R (R Z5163 u20 20) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2407,Z5858,Z2407,Z2407⟩⟩,⟨⟨(R u71 Z322 71),Z3665,Z7727,(R u71 Z322 71)⟩,⟨(R Z966 u84 84),Z4774,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1879,Z5295,Z1879,Z1879⟩,⟨Z2556,Z6901,Z2556,Z2556⟩⟩,⟨⟨Z477,Z3841,Z477,Z477⟩,⟨Z1182,(R (R Z4911 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u100 Z2061 100),Z5411,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2834,Z7078,Z2834,Z2834⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4147 u20 20) u84 84),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R (R Z5062 u20 20) u84 84),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2230,Z5730,Z2230,Z2230⟩,⟨(R u57 Z3029 57),Z7261,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3495,Z7485,(R u71 (R u65 Z126 65) 71)⟩,⟨Z802,Z4612,Z802,Z802⟩,⟨Z1744,(R (R Z5180 u20 20) u84 84),Z1744,Z1744⟩,⟨Z2434,Z6589,Z2434,Z2434⟩⟩,⟨⟨(R u7 Z339 7),Z3719,Z7791,(R u7 Z339 7)⟩,⟨Z1067,Z4804,Z1067,Z1067⟩,⟨Z1923,Z5319,Z1923,Z1923⟩,⟨(R Z2634 u52 52),Z6942,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z506,Z3879,Z506,Z506⟩,⟨(R u57 Z1244 57),Z4937,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2095 57),Z5464,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2864,Z7144,Z2864,Z2864⟩⟩,⟨⟨Z635,(R (R Z4180 u20 20) u84 84),Z635,Z635⟩,⟨Z1487,(R (R Z5081 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2249,Z5763,Z2249,Z2249⟩,⟨Z3069,Z7296,Z3069,Z3069⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3318,Z7350,(R u1 Z18 1)⟩,⟨Z689,Z4284,Z689,Z689⟩,⟨Z1591,(R (R Z5106 u20 20) u84 84),Z1591,Z1591⟩,⟨Z2281,Z5801,Z2281,Z2281⟩⟩,⟨⟨Z267,Z3566,Z7653,Z267⟩,⟨Z859,Z4724,Z859,Z859⟩,⟨(R u100 Z1793 100),Z5217,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2472,Z6760,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z398 1),Z3764,Z7839,(R u1 Z398 1)⟩,⟨(R u94 Z1110 94),Z4869,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u7 Z1987 7),Z5375,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z7031,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨Z548,Z4008,Z548,Z548⟩,⟨(R (R Z1338 u92 92) u122 122),Z5008,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2171,Z5494,Z2171,Z2171⟩,⟨(R (R Z2928 u118 118) u128 128),Z7185,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3372,Z7419,Z35⟩,⟨(R u71 Z739 71),Z4364,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z5150 u20 20) u84 84),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2332,Z5835,Z2332,Z2332⟩⟩,⟨⟨(R u7 Z306 7),Z3620,Z7704,(R u7 Z306 7)⟩,⟨(R Z916 u84 84),(R (R Z4754 u20 20) u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5275,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u57 Z2509 57),Z6887,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z452,Z3822,Z452,Z452⟩,⟨(R u7 Z1149 7),Z4889,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z5396,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2758,Z7059,Z2758,Z2758⟩⟩,⟨⟨Z568,Z4107,Z568,Z568⟩,⟨(R Z1388 u92 92),Z5042,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2210,Z5557,Z2210,Z2210⟩,⟨(R u121 Z2962 121),Z7234,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3439,Z7460,(R u65 Z68 65)⟩,⟨Z773,Z4575,Z773,Z773⟩,⟨Z1712,(R (R Z5167 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2422,Z5866,Z2422,Z2422⟩⟩,⟨⟨(R u71 Z327 71),Z3677,Z7772,(R u71 Z327 71)⟩,⟨Z1023,Z4782,Z1023,Z1023⟩,⟨Z1898,Z5301,Z1898,Z1898⟩,⟨(R Z2585 u54 54),Z6919,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z481,Z3860,Z481,Z481⟩,⟨(R u32 Z1202 32),(R (R Z4917 u20 20) u84 84),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u100 Z2069 100),Z5420,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2848,Z7088,Z2848,Z2848⟩⟩,⟨⟨Z599,(R (R Z4156 u20 20) u84 84),Z599,Z599⟩,⟨Z1459,(R (R Z5066 u20 20) u84 84),Z1459,Z1459⟩,⟨Z2235,Z5739,Z2235,Z2235⟩,⟨(R u57 Z3033 57),Z7267,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3503,Z7513,(R Z163 u36 36)⟩,⟨(R Z808 u96 96),Z4619,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1751 100),(R (R Z5184 u20 20) u84 84),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2439,Z6720,Z2439,Z2439⟩⟩,⟨⟨(R u7 Z343 7),Z3733,Z7802,(R u7 Z343 7)⟩,⟨Z1074,Z4812,Z1074,Z1074⟩,⟨Z1931,Z5323,Z1931,Z1931⟩,⟨(R u116 Z2643 116),Z6971,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z518,Z3883,Z518,Z518⟩,⟨(R u121 Z1268 121),Z4944,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),Z5468,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2869,Z7154,Z2869,Z2869⟩⟩,⟨⟨Z647,(R (R Z4184 u20 20) u84 84),Z647,Z647⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5085 u20 20) u84 84),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2258,Z5771,Z2258,Z2258⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7302,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,Z7367,(R u65 Z22 65)⟩,⟨(R u7 Z707 7),Z4298,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1597,(R (R Z5112 u20 20) u84 84),Z1597,Z1597⟩,⟨(R u100 Z2285 100),Z5808,(R u100 Z2285 100),(R u100 Z2285 100)⟩⟩,⟨⟨Z289,Z3589,Z7666,Z289⟩,⟨(R Z885 u20 20),Z4735,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1799 100),Z5233,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6775,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z3780,Z7850,(R u65 Z421 65)⟩,⟨(R u94 Z1119 94),Z4873,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u7 Z1995 7),Z5380,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z2703 116),Z7042,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z553,Z4020,Z553,Z553⟩,⟨(R u28 Z1347 28),Z5015,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2186 u122 122),Z5499,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2937 57),Z7195,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3384,Z7433,(R u1 Z39 1)⟩,⟨(R u71 Z746 71),Z4414,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R (R Z5154 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5844,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z3642,Z7709,(R u7 Z314 7)⟩,⟨(R Z940 u20 20),(R (R Z4760 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5280,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u121 Z2538 121),Z6892,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z459,Z3826,Z459,Z459⟩,⟨(R u71 Z1165 71),Z4900,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2046,Z5401,Z2046,Z2046⟩,⟨(R (R Z2767 u118 118) u125 125),Z7064,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z577,Z4116,Z577,Z577⟩,⟨(R Z1392 u92 92),Z5049,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2219,Z5576,Z2219,Z2219⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7241,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨Z87,Z3449,Z7467,Z87⟩,⟨(R u32 Z778 32),Z4582,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1734 u36 36),(R (R Z5172 u20 20) u84 84),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2426,Z5872,Z2426,Z2426⟩⟩,⟨⟨(R u71 Z331 71),Z3696,Z7778,(R u71 Z331 71)⟩,⟨Z1046,Z4789,Z1046,Z1046⟩,⟨Z1905,Z5305,Z1905,Z1905⟩,⟨Z2596,Z6925,Z2596,Z2596⟩⟩,⟨⟨Z488,Z3866,Z488,Z488⟩,⟨(R (R Z1229 u84 84) u96 96),Z4921,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u100 Z2073 100),Z5427,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2853,Z7103,Z2853,Z2853⟩⟩,⟨⟨Z612,(R (R Z4168 u20 20) u84 84),Z612,Z612⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5071 u20 20) u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2239,Z5748,Z2239,Z2239⟩,⟨(R u121 Z3047 121),Z7283,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3519,Z7553,(R u100 Z182 100)⟩,⟨(R u1 Z814 1),Z4642,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,(R (R Z5189 u20 20) u84 84),Z1755,Z1755⟩,⟨Z2444,Z6735,Z2444,Z2444⟩⟩,⟨⟨(R u71 Z363 71),Z3741,Z7814,(R u71 Z363 71)⟩,⟨Z1079,Z4824,Z1079,Z1079⟩,⟨Z1951,Z5332,Z1951,Z1951⟩,⟨(R u116 Z2647 116),Z6981,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z525,(R (R Z3903 u20 20) u84 84),Z525,Z525⟩,⟨(R u121 Z1276 121),Z4948,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z5472,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2875,Z7159,Z2875,Z2875⟩⟩,⟨⟨Z652,Z4236,Z652,Z652⟩,⟨(R (R u94 Z1547 94) u96 96),(R (R Z5091 u20 20) u84 84),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2269,Z5777,Z2269,Z2269⟩,⟨(R (R Z3232 u61 61) u64 64),Z7308,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3255,Z7336,(R u1 Z7 1)⟩,⟨(R (R Z675 u30 30) u46 46),Z4256,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u32 Z1557 32),(R (R Z5096 u20 20) u84 84),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2274,Z5786,Z2274,Z2274⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3527,Z7604,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z845 65),Z4666,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5201,Z1765,Z1765⟩,⟨Z2451,Z6749,Z2451,Z2451⟩⟩,⟨⟨(R u71 Z368 71),Z3757,Z7826,(R u71 Z368 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4861,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5367,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2655,Z6991,Z2655,Z2655⟩⟩,⟨⟨Z540,(R (R Z3979 u20 20) u84 84),Z540,Z540⟩,⟨(R u28 Z1291 28),Z4960,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2151,Z5479,Z2151,Z2151⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7169,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3341,Z7382,(R u65 Z28 65)⟩,⟨(R u7 Z719 7),Z4311,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1603 u96 96),(R (R Z5141 u20 20) u84 84),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2295,Z5815,Z2295,Z2295⟩⟩,⟨⟨Z295,Z3606,Z7682,Z295⟩,⟨Z909,Z4746,Z909,Z909⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5267,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6835,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z3789,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1137 7),Z4881,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),Z5386,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2719,Z7048,Z2719,Z2719⟩⟩,⟨⟨(R u28 Z560 28),Z4046,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1378,Z5022,Z1378,Z1378⟩,⟨Z2196,Z5508,Z2196,Z2196⟩,⟨(R u57 Z2946 57),Z7218,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3413,Z7440,(R u1 Z44 1)⟩,⟨Z758,Z4548,Z758,Z758⟩,⟨(R u65 Z1695 65),(R (R Z5160 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2402,Z5851,Z2402,Z2402⟩⟩,⟨⟨(R u71 Z319 71),Z3651,Z7719,(R u71 Z319 71)⟩,⟨Z958,(R (R Z4765 u20 20) u84 84),Z958,Z958⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5289,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u121 Z2548 121),Z6897,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z470,Z3833,Z470,Z470⟩,⟨(R u71 Z1174 71),(R (R Z4906 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2057 100),Z5407,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2826,Z7073,Z2826,Z2826⟩⟩,⟨⟨Z590,(R (R Z4132 u20 20) u84 84),Z590,Z590⟩,⟨(R u32 (R u28 Z1401 28) 32),(R (R Z5057 u20 20) u84 84),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2225,Z5586,Z2225,Z2225⟩,⟨(R u57 Z3020 57),Z7257,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3458,Z7479,(R u7 (R u1 Z101 1) 7)⟩,⟨Z795,Z4595,Z795,Z795⟩,⟨(R u100 Z1740 100),(R (R Z5177 u20 20) u84 84),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2431,Z6305,Z2431,Z2431⟩⟩,⟨⟨(R u7 Z336 7),Z3713,Z7787,(R u7 Z336 7)⟩,⟨Z1058,Z4797,Z1058,Z1058⟩,⟨Z1920,Z5313,Z1920,Z1920⟩,⟨Z2629,Z6935,Z2629,Z2629⟩⟩,⟨⟨Z493,Z3876,Z493,Z493⟩,⟨Z1235,Z4933,Z1235,Z1235⟩,⟨Z2083,Z5460,Z2083,Z2083⟩,⟨Z2860,Z7138,Z2860,Z2860⟩⟩,⟨⟨Z629,(R (R Z4176 u20 20) u84 84),Z629,Z629⟩,⟨(R u94 Z1476 94),(R (R Z5078 u20 20) u84 84),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2245,Z5758,Z2245,Z2245⟩,⟨(R u121 Z3058 121),Z7291,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3260 u125 125) u128 128),Z7342,(R u1 Z15 1)⟩,⟨Z679,Z4276,Z679,Z679⟩,⟨Z1566,(R (R Z5100 u20 20) u84 84),Z1566,Z1566⟩,⟨Z2278,Z5796,Z2278,Z2278⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3546,Z7639,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z853 65),Z4712,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1789 u36 36),Z5211,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2459,Z6756,Z2459,Z2459⟩⟩,⟨⟨Z387,Z3761,Z7834,Z387⟩,⟨Z1105,Z4865,Z1105,Z1105⟩,⟨(R u7 Z1981 7),Z5372,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2659,Z7021,Z2659,Z2659⟩⟩,⟨⟨Z545,Z3988,Z545,Z545⟩,⟨(R u94 Z1320 94),Z4969,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R Z2162 u46 46),Z5489,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u116 Z2911 116),Z7181,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3355,Z7394,(R u65 Z32 65)⟩,⟨(R u7 Z725 7),Z4334,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R (R Z5147 u20 20) u84 84),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5827,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),Z3615,Z7700,(R u7 Z302 7)⟩,⟨(R Z913 u84 84),(R (R Z4751 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1851 100),Z5272,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2505 u128 128),Z6884,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z441,Z3806,Z441,Z441⟩,⟨(R u7 Z1145 7),Z4885,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z5391,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7055,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z564,Z4082,Z564,Z564⟩,⟨Z1385,Z5037,Z1385,Z1385⟩,⟨Z2206,Z5549,Z2206,Z2206⟩,⟨(R u121 Z2956 121),Z7223,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3427,Z7456,(R u65 Z64 65)⟩,⟨(R u32 Z770 32),Z4562,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u65 Z1703 65),(R (R Z5164 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2408,Z5860,Z2408,Z2408⟩⟩,⟨⟨(R u71 Z324 71),Z3666,Z7729,(R u71 Z324 71)⟩,⟨(R Z967 u84 84),Z4775,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,Z5296,Z1893,Z1893⟩,⟨Z2560,Z6909,Z2560,Z2560⟩⟩,⟨⟨Z478,Z3854,Z478,Z478⟩,⟨(R u32 Z1184 32),(R (R Z4912 u20 20) u84 84),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u100 Z2062 100),Z5413,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2836,Z7079,Z2836,Z2836⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4150 u20 20) u84 84),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 (R Z1418 u20 20) 28),(R (R Z5063 u20 20) u84 84),(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨Z2232,Z5734,Z2232,Z2232⟩,⟨(R u57 Z3030 57),Z7262,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3498,Z7487,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z805 u96 96),Z4614,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1746,(R (R Z5181 u20 20) u84 84),Z1746,Z1746⟩,⟨Z2435,Z6713,Z2435,Z2435⟩⟩,⟨⟨(R u7 Z340 7),Z3722,Z7793,(R u7 Z340 7)⟩,⟨Z1070,Z4806,Z1070,Z1070⟩,⟨Z1924,Z5320,Z1924,Z1924⟩,⟨(R Z2635 u52 52),Z6945,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z514,Z3880,Z514,Z514⟩,⟨(R u57 Z1245 57),Z4938,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2112 121),Z5465,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2865,Z7145,Z2865,Z2865⟩⟩,⟨⟨Z641,(R (R Z4181 u20 20) u84 84),Z641,Z641⟩,⟨(R Z1499 u125 125),(R (R Z5082 u20 20) u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2252,Z5766,Z2252,Z2252⟩,⟨Z3071,Z7298,Z3071,Z3071⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,Z7362,(R u65 Z19 65)⟩,⟨(R u94 Z692 94),Z4288,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1592,(R (R Z5108 u20 20) u84 84),Z1592,Z1592⟩,⟨(R u100 Z2282 100),Z5804,(R u100 Z2282 100),(R u100 Z2282 100)⟩⟩,⟨⟨Z268,Z3569,Z7656,Z268⟩,⟨Z864,Z4730,Z864,Z864⟩,⟨(R u100 Z1794 100),Z5218,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6761,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z3775,Z7843,(R u1 Z402 1)⟩,⟨(R u94 Z1113 94),Z4870,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u7 Z1990 7),Z5376,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z2697 116),Z7033,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u28 Z549 28),Z4010,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1341,Z5010,Z1341,Z1341⟩,⟨Z2177,Z5495,Z2177,Z2177⟩,⟨(R u57 Z2933 57),Z7191,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,Z7420,(R u1 Z36 1)⟩,⟨(R u71 Z740 71),Z4366,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,(R (R Z5151 u20 20) u84 84),Z1659,Z1659⟩,⟨Z2334,Z5837,Z2334,Z2334⟩⟩,⟨⟨(R u7 Z308 7),Z3632,Z7705,(R u7 Z308 7)⟩,⟨Z917,(R (R Z4757 u20 20) u84 84),Z917,Z917⟩,⟨(R u100 Z1855 100),Z5276,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u57 Z2512 57),Z6888,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z453,Z3823,Z453,Z453⟩,⟨(R u71 Z1158 71),Z4892,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z5397,Z2030,Z2030⟩,⟨Z2761,Z7060,Z2761,Z2761⟩⟩,⟨⟨Z573,Z4112,Z573,Z573⟩,⟨(R Z1389 u92 92),Z5043,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2212,Z5565,Z2212,Z2212⟩,⟨(R u121 Z2963 121),Z7237,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3443,Z7463,(R u65 Z69 65)⟩,⟨(R u32 Z774 32),Z4576,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1720,(R (R Z5169 u20 20) u84 84),Z1720,Z1720⟩,⟨Z2423,Z5868,Z2423,Z2423⟩⟩,⟨⟨(R u71 Z328 71),Z3689,Z7775,(R u71 Z328 71)⟩,⟨Z1027,Z4783,Z1027,Z1027⟩,⟨Z1900,Z5302,Z1900,Z1900⟩,⟨(R (R Z2586 u52 52) u54 54),Z6920,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨Z482,Z3861,Z482,Z482⟩,⟨(R Z1205 u20 20),(R (R Z4918 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2070,Z5421,Z2070,Z2070⟩,⟨Z2850,Z7090,Z2850,Z2850⟩⟩,⟨⟨Z602,(R (R Z4159 u20 20) u84 84),Z602,Z602⟩,⟨Z1461,(R (R Z5067 u20 20) u84 84),Z1461,Z1461⟩,⟨Z2236,Z5741,Z2236,Z2236⟩,⟨(R u57 Z3034 57),Z7273,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3505,Z7518,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z809 u96 96),Z4624,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u100 Z1752 100),(R (R Z5185 u20 20) u84 84),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2440,Z6731,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z344 7),Z3735,Z7809,(R u7 Z344 7)⟩,⟨Z1075,Z4816,Z1075,Z1075⟩,⟨Z1937,Z5325,Z1937,Z1937⟩,⟨(R u116 Z2644 116),Z6973,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z519,Z3884,Z519,Z519⟩,⟨(R u121 Z1270 121),Z4945,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2121 121),Z5469,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2872,Z7155,Z2872,Z2872⟩⟩,⟨⟨Z649,(R (R Z4186 u20 20) u84 84),Z649,Z649⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5086 u20 20) u84 84),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2261,Z5772,Z2261,Z2261⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7303,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,Z7372,(R u65 Z23 65)⟩,⟨(R u7 Z710 7),Z4299,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1598,(R (R Z5113 u20 20) u84 84),Z1598,Z1598⟩,⟨(R u100 Z2286 100),Z5809,(R u100 Z2286 100),(R u100 Z2286 100)⟩⟩,⟨⟨Z291,Z3591,Z7668,Z291⟩,⟨(R Z888 u20 20),Z4736,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1805,Z5263,Z1805,Z1805⟩,⟨Z2485,Z6784,Z2485,Z2485⟩⟩,⟨⟨(R u65 Z422 65),Z3782,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1125 u118 118),Z4874,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1996 7),Z5381,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 (R u100 Z2704 100) 116),Z7044,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u28 Z554 28),Z4036,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1349 28),Z5016,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5500,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z2939 57),Z7197,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3385,Z7436,(R u1 Z40 1)⟩,⟨(R u71 Z748 71),Z4416,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1674 1),(R (R Z5155 u20 20) u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5845,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z3644,Z7711,(R u7 Z315 7)⟩,⟨(R Z941 u20 20),(R (R Z4761 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5281,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u121 Z2541 121),Z6893,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z460,Z3827,Z460,Z460⟩,⟨(R u71 Z1167 71),Z4901,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2050,Z5402,Z2050,Z2050⟩,⟨(R (R Z2769 u118 118) u125 125),Z7067,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z579,(R (R Z4124 u20 20) u84 84),Z579,Z579⟩,⟨Z1393,Z5052,Z1393,Z1393⟩,⟨Z2220,Z5578,Z2220,Z2220⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7243,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨Z88,Z3451,Z7469,Z88⟩,⟨Z780,Z4584,Z780,Z780⟩,⟨(R Z1735 u36 36),(R (R Z5173 u20 20) u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2427,Z6029,Z2427,Z2427⟩⟩,⟨⟨(R u71 Z332 71),Z3707,Z7779,(R u71 Z332 71)⟩,⟨Z1049,Z4791,Z1049,Z1049⟩,⟨Z1909,Z5307,Z1909,Z1909⟩,⟨(R u116 Z2602 116),Z6928,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z489,Z3868,Z489,Z489⟩,⟨(R (R Z1230 u84 84) u96 96),Z4922,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u100 Z2074 100),Z5429,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2854,Z7114,Z2854,Z2854⟩⟩,⟨⟨Z615,(R (R Z4170 u20 20) u84 84),Z615,Z615⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5072 u20 20) u84 84),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2240,Z5750,Z2240,Z2240⟩,⟨(R u121 Z3048 121),Z7284,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3521,Z7561,(R u100 Z185 100)⟩,⟨(R u1 Z817 1),Z4644,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,(R (R Z5190 u20 20) u84 84),Z1756,Z1756⟩,⟨Z2446,Z6739,Z2446,Z2446⟩⟩,⟨⟨(R u71 Z364 71),Z3750,Z7818,(R u71 Z364 71)⟩,⟨Z1082,Z4825,Z1082,Z1082⟩,⟨Z1954,Z5333,Z1954,Z1954⟩,⟨(R u116 Z2648 116),Z6983,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z526,Z3967,Z526,Z526⟩,⟨(R u121 Z1277 121),Z4950,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z5473,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2876,Z7163,Z2876,Z2876⟩⟩,⟨⟨Z653,Z4240,Z653,Z653⟩,⟨Z1553,(R (R Z5092 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u100 Z2270 100),Z5778,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7309,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40509 ok40509)
