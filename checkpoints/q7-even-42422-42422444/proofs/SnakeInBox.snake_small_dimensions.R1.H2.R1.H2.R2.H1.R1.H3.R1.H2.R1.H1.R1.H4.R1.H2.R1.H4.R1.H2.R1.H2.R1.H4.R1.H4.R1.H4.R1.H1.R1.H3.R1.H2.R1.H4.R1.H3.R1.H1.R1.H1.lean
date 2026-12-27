import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s30237 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119856096297000) (lf 8191246185913173721150) (lf 90117)) (node (lf 31339370061833) (lf 100061329932316) (lf 31339370061833) (lf 31339370061833)) (node (lf 101553310987325458780586000) (lf 8265060179407863906358) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140204310388927) (lf 6789095450437302304780) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1155085) (lf 1026937272333533268) (lf 1155085) (lf 1155085)) (node (lf 1387139475112755220) (lf 954863182198259752) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 136354006204616) (lf 9150539933640156676168) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195179) (lf 7305649324896429572116) (lf 3195179) (lf 3195179))) (node (node (lf 14161240211) (lf 475180) (lf 14161240211) (lf 14161240211)) (node (lf 104465954111648) (lf 123151745187884) (lf 104465954111648) (lf 104465954111648)) (node (lf 15772442787) (lf 9150593986731289870426) (lf 15772442787) (lf 15772442787)) (node (lf 3359063) (lf 6125039693076896153626) (lf 3359063) (lf 3359063))) (node (node (lf 12819095703) (lf 128657088397396) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852101) (lf 112155286782004) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438324327) (lf 891802890870751240) (lf 69826438324327) (lf 69826438324327)) (node (lf 1105964) (lf 7969885242734605287460) (lf 1105964) (lf 1105964)))) (node (node (node (lf 1204359) (lf 9060401196) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 1117002666804314140) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 9150620988537844842550) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 6789140486433576091660) (lf 3318163) (lf 3318163))) (node (node (lf 385055) (lf 1026943867054456843) (lf 385055) (lf 385055)) (node (lf 105015642841239) (lf 981894675969933352) (lf 105015642841239) (lf 105015642841239)) (node (lf 999919527894007962) (lf 8634085142770878251080) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3473717) (lf 7231952420594004721684) (lf 3473717) (lf 3473717))) (node (node (lf 47830836371475) (lf 14630469684) (lf 47830836371475) (lf 47830836371475)) (node (lf 46734412161093) (lf 123151745237036) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012121219110) (lf 720652908340805640) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3514795) (lf 828746999200677914) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 128657893703776) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 1117002666804314164) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203773485263) (lf 999895880608120840) (lf 140203773485263) (lf 140203773485263)) (node (lf 14228217940) (lf 7969822193439333613606) (lf 14228217940) (lf 14228217940)))) (node (node (node (lf 2483134469) (lf 139646432870411) (lf 2483134469) (lf 2483134469)) (node (lf 7449468967) (lf 1117015860944044060) (lf 7449468967) (lf 7449468967)) (node (lf 118761551593620) (lf 1008922871206674490) (lf 118761551593620) (lf 118761551593620)) (node (lf 3211535) (lf 828739302619283468) (lf 3211535) (lf 3211535))) (node (node (lf 1695919) (lf 327708) (lf 1695919) (lf 1695919)) (node (lf 66524279119913) (lf 1117009263874179112) (lf 66524279119913) (lf 66524279119913)) (node (lf 140202699612367) (lf 9372062994310682837068) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178821) (lf 999880487445594132) (lf 3178821) (lf 3178821))) (node (node (lf 85232590831888008332066826) (lf 139650191573046) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377247941) (lf 1026937269984591916) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941351) (lf 855765297221763080) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162479) (lf 7305739403486046912544) (lf 3162479) (lf 3162479))) (node (node (lf 55528894341157) (lf 109955994943516) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 119852807929908) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 1071964470836232200) (lf 2023603) (lf 2023603)) (node (lf 15704612970) (lf 7969822195638356869162) (lf 15704612970) (lf 15704612970)))) (node (node (node (lf 1368199) (lf 139647305891898) (lf 1368199) (lf 1368199)) (node (lf 11215841098488869093392) (lf 136347495268392) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287348809) (lf 1144050653250650170) (lf 53332287348809) (lf 53332287348809)) (node (lf 3440925) (lf 7010456383720266088468) (lf 3440925) (lf 3440925))) (node (node (lf 96767761850508) (lf 426024) (lf 96767761850508) (lf 96767761850508)) (node (lf 17114325175) (lf 1144037459110920232) (lf 17114325175) (lf 17114325175)) (node (lf 15101313240) (lf 1026940568519524438) (lf 15101313240) (lf 15101313240)) (node (lf 3342667) (lf 7305703369191469744150) (lf 3342667) (lf 3342667))) (node (node (lf 2214846487) (lf 126457259802696) (lf 2214846487) (lf 2214846487)) (node (lf 98530627489893313900199942) (lf 1144037459110920236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 58830516477995) (lf 972859988789870600) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539321) (lf 8191120070829955956772) (lf 3539321) (lf 3539321))) (node (node (lf 88859811120685952352403462) (lf 128649974349852) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 1144039658134208564) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 6789068428839538032652) (lf 16712130791) (lf 16712130791)) (node (lf 136348770959388) (lf 7305793459875714990136) (lf 136348770959388) (lf 136348770959388))))) (node (node (node (node (lf 155659) (lf 125353654517800) (lf 7969885260326791331908) (lf 155659)) (node (lf 32438747504683) (lf 109955995090972) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 8486457137089800208438) (lf 1728595) (lf 1728595)) (node (lf 140204243271870) (lf 7969687071156861091852) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 80999653353768227677749252) (lf 1117009263874179083) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 31339772698647) (lf 109955995090984) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232909840411) (lf 1035937872303800392) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375405) (lf 6494001592850987663380) (lf 3375405) (lf 3375405))) (node (node (lf 29139004465157) (lf 15033172012) (lf 29139004465157) (lf 29139004465157)) (node (lf 5033746499) (lf 139646432870444) (lf 5033746499) (lf 5033746499)) (node (lf 195719848542244) (lf 9372063002007264231514) (lf 195719848542244) (lf 195719848542244)) (node (lf 3178841) (lf 7305631313796454940698) (lf 3178841) (lf 3178841))) (node (node (lf 1297054836638056464) (lf 15033172054) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12101460473106039095364) (lf 123151745237044) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 13503584176538449985582) (lf 792724797103849480) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 1138740) (lf 8191327236412815376420) (lf 1138740) (lf 1138740)))) (node (node (node (lf 1335435) (lf 136347495268363) (lf 1335435) (lf 1335435)) (node (lf 1351106279510458380) (lf 981901273039798300) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1531272257522516036) (lf 954873077803057210) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3383707) (lf 6789149493632830849036) (lf 3383707) (lf 3383707))) (node (node (lf 1187979) (lf 1117015862219309152) (lf 1187979) (lf 1187979)) (node (lf 135802505322647) (lf 1053952271081603112) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701911) (lf 8634103157169387765832) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408183) (lf 8191183112428646236180) (lf 3408183) (lf 3408183))) (node (node (lf 10256777044239291965446) (lf 15704342580) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 55530505150469) (lf 954873077803057196) (lf 55530505150469) (lf 55530505150469)) (node (lf 15504007367) (lf 792710503452475400) (lf 15504007367) (lf 15504007367)) (node (lf 3457381) (lf 6125057710773940551712) (lf 3457381) (lf 3457381))) (node (node (lf 11476983971) (lf 128658162139236) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 1008918473160097844) (lf 120410282221763) (lf 120410282221763)) (node (lf 9372022478413690945710) (lf 909828284765110280) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 14630838362) (lf 7305793449980110340134) (lf 14630838362) (lf 14630838362)))) (node (node (node (lf 11074117765) (lf 1008906381149601846) (lf 11074117765) (lf 11074117765)) (node (lf 12819243183) (lf 3490021416) (lf 12819243183) (lf 12819243183)) (node (lf 48934106488855) (lf 125351037157434) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326223) (lf 882782498147827724) (lf 3326223) (lf 3326223))) (node (node (lf 2214731789) (lf 475164) (lf 2214731789) (lf 2214731789)) (node (lf 34638576115755) (lf 125351037157416) (lf 34638576115755) (lf 34638576115755)) (node (lf 1144037465621479582) (lf 1117009263874195540) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162439) (lf 6125012669280108625942) (lf 3162439) (lf 3162439))) (node (node (lf 119857371897994) (lf 14630469690) (lf 119857371897994) (lf 119857371897994)) (node (lf 8412670172896167502018) (lf 123151745466412) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 81369229328392) (lf 1892581) (lf 1892581)) (node (lf 3342703) (lf 882793493264105504) (lf 3342703) (lf 3342703))) (node (node (lf 125355399856260) (lf 125351036780572) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713566560397) (lf 136347495612468) (lf 112713566560397) (lf 112713566560397)) (node (lf 135255098540210) (lf 1071965570347876360) (lf 135255098540210) (lf 135255098540210)) (node (lf 17046683659) (lf 7305739412282139934768) (lf 17046683659) (lf 17046683659)))) (node (node (node (lf 9740205138888510980100) (lf 954873081494143048) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450129) (lf 109955995041832) (lf 1450129) (lf 1450129)) (node (lf 66526963769429) (lf 8265060189303468556360) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244321) (lf 6051252713483388846100) (lf 3244321) (lf 3244321))) (node (node (lf 3422724115) (lf 13690830888) (lf 3422724115) (lf 3422724115)) (node (lf 140200551833759) (lf 1053968763756265512) (lf 140200551833759) (lf 140200551833759)) (node (lf 1859683) (lf 1053965465221333078) (lf 1859683) (lf 1859683)) (node (lf 3178833) (lf 828744800177422358) (lf 3178833) (lf 3178833))) (node (node (lf 4228112411) (lf 116561923440716) (lf 4228112411) (lf 4228112411)) (node (lf 927851487757353094) (lf 1144042956669141036) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1630361895557480490) (lf 828746997589819400) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3383707) (lf 8191147092427720228900) (lf 3383707) (lf 3383707))) (node (node (lf 1035927981061849222) (lf 109955995041820) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731143) (lf 900819985864540214) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 7453151215494289850380) (lf 16577781943) (lf 16577781943)) (node (lf 3489988619) (lf 891813886658396216) (lf 3489988619) (lf 3489988619))))) (node (node (node (node (lf 548883) (lf 136347495235595) (lf 1071965570347958342) (lf 548883)) (node (lf 90068884478223274941366282) (lf 918844280247222300) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 1116992771199778870) (lf 6107619411) (lf 6107619411)) (node (lf 1040505) (lf 6272613637970259607564) (lf 1040505) (lf 1040505))) (node (node (lf 112709673787525) (lf 125353386082390) (lf 112709673787525) (lf 112709673787525)) (node (lf 93696104703966975552176150) (lf 123151745237032) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1558295504352788506) (lf 8265123239698251857992) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178801) (lf 747678907372978196) (lf 3178801) (lf 3178801))) (node (node (lf 10182981059645083369476) (lf 16643981356) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 15235326147) (lf 100061329932332) (lf 15235326147) (lf 15235326147)) (node (lf 15369789637) (lf 9371981940512506298464) (lf 15369789637) (lf 15369789637)) (node (lf 3440987) (lf 6493992588950267789338) (lf 3440987) (lf 3440987))) (node (node (lf 1297089471455658000) (lf 16643981398) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 14564270279) (lf 139646432919604) (lf 14564270279) (lf 14564270279)) (node (lf 17114718443) (lf 91264834125832) (lf 17114718443) (lf 17114718443)) (node (lf 475147) (lf 6789194543922755797030) (lf 475147) (lf 475147)))) (node (node (node (lf 1597603) (lf 100064886702132) (lf 1597603) (lf 1597603)) (node (lf 3288719403) (lf 123151745466396) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530437) (lf 1026930672914726970) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260681) (lf 7453250294686092181516) (lf 3260681) (lf 3260681))) (node (node (lf 1695889) (lf 1053967664244621323) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651925142) (lf 1008918473160097832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105784551419033653416149022) (lf 9371981927318366765128) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440955) (lf 7305793440084505690132) (lf 3440955) (lf 3440955))) (node (node (lf 86871553228934) (lf 109963377180726) (lf 86871553228934) (lf 86871553228934)) (node (lf 117111478853827) (lf 1026930672914726956) (lf 117111478853827) (lf 117111478853827)) (node (lf 16040911015) (lf 675621309442588680) (lf 16040911015) (lf 16040911015)) (node (lf 3408231) (lf 8191093047033168429088) (lf 3408231) (lf 3408231))) (node (node (lf 15235113123) (lf 136354877866086) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 1144026463994478644) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974931) (lf 1071957873766367240) (lf 974931) (lf 974931)) (node (lf 15033171979) (lf 7969885243834116915238) (lf 15033171979) (lf 15033171979)))) (node (node (node (lf 13221798021) (lf 1053942377691824182) (lf 13221798021) (lf 13221798021)) (node (lf 16040452267) (lf 112155286667304) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 1026943867054456890) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 7305586274501646270484) (lf 3227927) (lf 3227927))) (node (node (lf 3288473609) (lf 14630469660) (lf 3288473609) (lf 3288473609)) (node (lf 1414162721943142426) (lf 1035947767908483112) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1843297) (lf 8486511196778003169364) (lf 1843297) (lf 1843297)) (node (lf 3293511) (lf 6493992586751244533782) (lf 3293511) (lf 3293511))) (node (node (lf 18143888236557) (lf 15704342586) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670172895966150788) (lf 139646433148972) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16711999689) (lf 693636807732150280) (lf 16711999689) (lf 16711999689)) (node (lf 3424627) (lf 6789149506826970382372) (lf 3424627) (lf 3424627))) (node (node (lf 1368103) (lf 3490021404) (lf 1368103) (lf 1368103)) (node (lf 13758972044) (lf 1035947767908483124) (lf 13758972044) (lf 13758972044)) (node (lf 8121147479) (lf 1071975465952673800) (lf 8121147479) (lf 8121147479)) (node (lf 109960491499548) (lf 891809488611885104) (lf 109960491499548) (lf 109960491499548)))) (node (node (node (lf 106507) (lf 981896878281670732) (lf 106507) (lf 106507)) (node (lf 3557187603) (lf 119852807651368) (lf 3557187603) (lf 3557187603)) (node (lf 12691900407449987498056) (lf 9150503904843137646664) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3162407) (lf 7010483405318030360596) (lf 3162407) (lf 3162407))) (node (node (lf 10134659219) (lf 15033172008) (lf 10134659219) (lf 10134659219)) (node (lf 1564833) (lf 1144050653250650152) (lf 1564833) (lf 1564833)) (node (lf 6913024035) (lf 1053968763756265558) (lf 6913024035) (lf 6913024035)) (node (lf 3293521) (lf 7969849206241004863510) (lf 3293521) (lf 3293521))) (node (node (lf 6375858207) (lf 126457528238156) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177349128326) (lf 918834384642424884) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411765419) (lf 792721498568917000) (lf 131407411765419) (lf 131407411765419)) (node (lf 112159246352395) (lf 828752496758816804) (lf 112159246352395) (lf 112159246352395))) (node (node (lf 31338833174565) (lf 123151745187868) (lf 31338833174565) (lf 31338833174565)) (node (lf 16040714443) (lf 7822320307239519846454) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988264353848) (lf 8781316788803793485836) (lf 1693419988264353848) (lf 1693419988264353848)) (node (lf 100064886702120) (lf 909828285167910968) (lf 100064886702120) (lf 100064886702120))))) (node (node (node (node (lf 1138821) (lf 109960491499564) (lf 1138821) (lf 1138821)) (node (lf 1053937981793255562) (lf 1008916274136809500) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698586323) (lf 8486511180285328752694) (lf 14698586323) (lf 14698586323)) (node (lf 3187075) (lf 720652911562194956) (lf 3187075) (lf 3187075))) (node (node (lf 112159649513604) (lf 1053962168901124186) (lf 112159649513604) (lf 112159649513604)) (node (lf 101717107859607) (lf 139646432919592) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060489244874) (lf 9150566955237920948296) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326257) (lf 7010555462912068419604) (lf 3326257) (lf 3326257))) (node (node (lf 14228299922) (lf 13422362676) (lf 14228299922) (lf 14228299922)) (node (lf 14161633475) (lf 109955995090988) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 9372063008604333998182) (lf 1892455) (lf 1892455)) (node (lf 3162463) (lf 7969741122048971030554) (lf 3162463) (lf 3162463))) (node (node (lf 1335331) (lf 136354072559706) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 981894675969933364) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911023) (lf 828759092217905160) (lf 16040911023) (lf 16040911023)) (node (lf 13691314252) (lf 7231952430489609371686) (lf 13691314252) (lf 13691314252)))) (node (node (node (lf 1409359877) (lf 119852807651339) (lf 1409359877) (lf 1409359877)) (node (lf 3154468903) (lf 1117012562409111580) (lf 3154468903) (lf 3154468903)) (node (lf 118761551708356) (lf 1144024264971190330) (lf 118761551708356) (lf 118761551708356)) (node (lf 3195149) (lf 7010591487311040937996) (lf 3195149) (lf 3195149))) (node (node (lf 1302663) (lf 1117019160485757030) (lf 1302663) (lf 1302663)) (node (lf 1515577) (lf 981901273039798312) (lf 1515577) (lf 1515577)) (node (lf 140202833862875) (lf 1008918473160179788) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277119) (lf 7969885233938512265236) (lf 3277119) (lf 3277119))) (node (node (lf 1269787) (lf 123157516910646) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 1117004865827602476) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143526599) (lf 747678904554258440) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391851) (lf 747685504442744864) (lf 3391851) (lf 3391851))) (node (node (lf 29140078370853) (lf 139654620758136) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634058124478159274122) (lf 1026937269984591924) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 679987) (lf 891820483057057800) (lf 679987) (lf 679987)) (node (lf 15301959780) (lf 6789194546121779052586) (lf 15301959780) (lf 15301959780)))) (node (node (node (lf 188423) (lf 128649974464523) (lf 188423) (lf 188423)) (node (lf 8781505959783715651750) (lf 123151745122344) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777753) (lf 1053967664244621370) (lf 1777753) (lf 1777753)) (node (lf 3162395) (lf 6125012668180596998164) (lf 3162395) (lf 3162395))) (node (node (lf 5436219409) (lf 15704342556) (lf 5436219409) (lf 5436219409)) (node (lf 11732696719070832476190) (lf 1026943867054456872) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 53332689952801) (lf 9371972926716181774420) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490121) (lf 6789149499130388987926) (lf 3490121) (lf 3490121))) (node (node (lf 1279039888305635340) (lf 116561655005256) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 56629748359235) (lf 1144034160575987756) (lf 56629748359235) (lf 56629748359235)) (node (lf 2040009) (lf 828744798566531080) (lf 2040009) (lf 2040009)) (node (lf 3375481) (lf 8191102056431446442020) (lf 3375481) (lf 3375481))) (node (node (lf 56628540203047) (lf 116553870049308) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465227) (lf 1035951066443415604) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 6051198665889813790732) (lf 7986798679) (lf 7986798679)) (node (lf 123154631229468) (lf 8191327243009885143088) (lf 123154631229468) (lf 123154631229468)))) (node (node (node (lf 1155211) (lf 1117004867103031372) (lf 1155211) (lf 1155211)) (node (lf 100067571941522) (lf 128649974415400) (lf 100067571941522) (lf 100067571941522)) (node (lf 136904298930377) (lf 8265096218100487585864) (lf 136904298930377) (lf 136904298930377)) (node (lf 3309863) (lf 6125057704176870785044) (lf 3309863) (lf 3309863))) (node (node (lf 10403111059) (lf 16643981352) (lf 10403111059) (lf 10403111059)) (node (lf 1515697) (lf 112155286732844) (lf 1515697) (lf 1515697)) (node (lf 15369789603) (lf 1144042956669141078) (lf 15369789603) (lf 15369789603)) (node (lf 3424597) (lf 7969885235038023893014) (lf 3424597) (lf 3424597))) (node (node (lf 14966595743) (lf 119860995244116) (lf 14966595743) (lf 14966595743)) (node (lf 40136939708425) (lf 1026920777309929524) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857655943338) (lf 747687700647411720) (lf 130857655943338) (lf 130857655943338)) (node (lf 229387) (lf 8191210142822503530532) (lf 229387) (lf 229387))) (node (node (lf 31338833174537) (lf 100059450884124) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750412361) (lf 8412616117599299239990) (lf 53331750412361) (lf 53331750412361)) (node (lf 2089087) (lf 6051225687487578062860) (lf 2089087) (lf 2089087)) (node (lf 109960491499560) (lf 8191327247407931654200) (lf 109960491499560) (lf 109960491499560)))))) (node (node (node (node (node (lf 155653) (lf 123154362794024) (lf 972881979022901310) (lf 155653)) (node (lf 10920724719606218145828) (lf 1008906378532012060) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12396576851988690042896) (lf 954863182332723254) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140204310257855) (lf 7010456379322219577356) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 42334217707533) (lf 1026937272601968724) (lf 42334217707533) (lf 42334217707533)) (node (lf 1499191) (lf 1008906378532012072) (lf 1499191) (lf 1499191)) (node (lf 136354476007624) (lf 9371900862525073948744) (lf 136354476007624) (lf 136354476007624)) (node (lf 3244331) (lf 738671708118220820) (lf 3244331) (lf 3244331))) (node (node (lf 7748434236364146507923) (lf 13422362668) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1597507) (lf 125351036878892) (lf 1597507) (lf 1597507)) (node (lf 8634112179769926238370) (lf 9371954915616207143002) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408215) (lf 6272613645666841002010) (lf 3408215) (lf 3408215))) (node (node (lf 14966579351) (lf 136353669906516) (lf 14966579351) (lf 14966579351)) (node (lf 44535120437257) (lf 116553870164020) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076833871) (lf 90165322481672) (lf 61030076833871) (lf 61030076833871)) (node (lf 360459) (lf 8191246171619522560036) (lf 360459) (lf 360459)))) (node (node (node (lf 1335431) (lf 123151745122315) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 1144024264971190300) (lf 24741897609229) (lf 24741897609229)) (node (lf 981901281160872082) (lf 9371981917422762115126) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326211) (lf 7231862344203410636812) (lf 3326211) (lf 3326211))) (node (node (lf 647199) (lf 1035951068658057312) (lf 647199) (lf 647199)) (node (lf 100617327796375) (lf 1008916274136809512) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 9150593976835685220424) (lf 1826911) (lf 1826911)) (node (lf 3506485) (lf 7305739396888977145876) (lf 3506485) (lf 3506485))) (node (node (lf 47832447049751) (lf 15033172020) (lf 47832447049751) (lf 47832447049751)) (node (lf 55530505183301) (lf 128649974464556) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400238163494748198) (lf 738667307118723080) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375461) (lf 8191183115727181119514) (lf 3375461) (lf 3375461))) (node (node (lf 11476967587) (lf 136354475212896) (lf 11476967587) (lf 11476967587)) (node (lf 113813212455107) (lf 1144024264971190324) (lf 113813212455107) (lf 113813212455107)) (node (lf 140203773485231) (lf 855785088431357960) (lf 140203773485231) (lf 140203773485231)) (node (lf 1106006) (lf 8191183122324250886182) (lf 1106006) (lf 1106006)))) (node (node (node (lf 4630618117) (lf 918834388870463542) (lf 4630618117) (lf 4630618117)) (node (lf 7449600047) (lf 1144037459110920220) (lf 7449600047) (lf 7449600047)) (node (lf 48934106587207) (lf 1026937269984591930) (lf 48934106587207) (lf 48934106587207)) (node (lf 3244303) (lf 8781478918390379118604) (lf 3244303) (lf 3244303))) (node (node (lf 7600842271574581133446) (lf 360476) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1405189058262908968) (lf 1144030862041055272) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 140202699612319) (lf 1008922871206690900) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195205) (lf 1071938082557263892) (lf 3195205) (lf 3195205))) (node (node (lf 85232590957989897410068490) (lf 13422362682) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747289221) (lf 1035944469373550636) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143297191) (lf 882786895388639240) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244399) (lf 828750297735561248) (lf 3244399) (lf 3244399))) (node (node (lf 88255274414894044026257412) (lf 112155286634524) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535388872717) (lf 123151745466420) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 108857020432392) (lf 1859795) (lf 1859795)) (node (lf 16644104312) (lf 882798990822244394) (lf 16644104312) (lf 16644104312)))) (node (node (node (lf 1630343) (lf 918844284475113544) (lf 1630343) (lf 1630343)) (node (lf 1369121227842879504) (lf 139646432804904) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 66526963769431) (lf 7822338331533634011208) (lf 66526963769431) (lf 66526963769431)) (node (lf 3490077) (lf 7305604288900155785236) (lf 3490077) (lf 3490077))) (node (node (lf 1204243) (lf 12214255656) (lf 1204243) (lf 1204243)) (node (lf 17114325167) (lf 1035953265466703912) (lf 17114325167) (lf 17114325167)) (node (lf 123709958062240) (lf 1117012562409111638) (lf 123709958062240) (lf 123709958062240)) (node (lf 3391821) (lf 792716003158392854) (lf 3391821) (lf 3391821))) (node (node (lf 4228128799) (lf 128656283091016) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 1144039658134208556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545429098570) (lf 999881586956746760) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3187075) (lf 6789194542823244169252) (lf 3187075) (lf 3187075))) (node (node (lf 127005875298467) (lf 139646432804892) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 1144040757645852724) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 7010429357724455305228) (lf 16712130743) (lf 16712130743)) (node (lf 139647305891868) (lf 7453367412465659838520) (lf 139647305891868) (lf 139647305891868))))) (node (node (node (node (lf 286731) (lf 126452897726504) (lf 7969903274725300846660) (lf 286731)) (node (lf 32438613270563) (lf 123151745237020) (lf 32438613270563) (lf 32438613270563)) (node (lf 5839167571) (lf 1008906378532274230) (lf 5839167571) (lf 5839167571)) (node (lf 140204243140798) (lf 8781343810401557757964) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 81000833945388945089052676) (lf 1117009265149542484) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638307581975) (lf 112155286781992) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275530) (lf 1053952271081717832) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391789) (lf 6789149498030877360148) (lf 3391789) (lf 3391789))) (node (node (lf 46732801187861) (lf 15301640236) (lf 46732801187861) (lf 46732801187861)) (node (lf 13356277955) (lf 100059450884140) (lf 13356277955) (lf 13356277955)) (node (lf 1603336999258325028) (lf 8486529217773582450784) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277145) (lf 720660608143589402) (lf 3277145) (lf 3277145))) (node (node (lf 10625756950164884652048) (lf 15301640278) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12101460469257547055112) (lf 125351036928052) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13503584176538181550126) (lf 828753594659684360) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 12214919222) (lf 8781650068370359042084) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 1597579) (lf 136348770959404) (lf 1597579) (lf 1597579)) (node (lf 1351104630041640972) (lf 1008922871206674460) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1531272257522515988) (lf 109956934729786) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3178761) (lf 7969741114352389636108) (lf 3178761) (lf 3178761))) (node (node (lf 1187975) (lf 1144037459715145824) (lf 1187975) (lf 1187975)) (node (lf 135801968320663) (lf 1117002666804314152) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690001951) (lf 9150611991234194735176) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277113) (lf 7305766418486741418004) (lf 3277113) (lf 3277113))) (node (node (lf 84023517546408279781031942) (lf 16643981364) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 97926090784102505085681668) (lf 109956934729772) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007335) (lf 828739301008310280) (lf 15504007335) (lf 15504007335)) (node (lf 3506533) (lf 6493992592248802672672) (lf 3506533) (lf 3506533))) (node (node (lf 12013854883) (lf 136354743648356) (lf 12013854883) (lf 12013854883)) (node (lf 129206375243971) (lf 1026932871938015284) (lf 129206375243971) (lf 129206375243971)) (node (lf 1958065) (lf 101160438923272) (lf 1958065) (lf 1958065)) (node (lf 14630469643) (lf 882796791798988838) (lf 14630469643) (lf 14630469643)))) (node (node (node (lf 13221601413) (lf 1008906381418037302) (lf 13221601413) (lf 13221601413)) (node (lf 16040468655) (lf 100059182366760) (lf 16040468655) (lf 16040468655)) (node (lf 52232641470535) (lf 136347495612474) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195157) (lf 7969876222341210996748) (lf 3195157) (lf 3195157))) (node (node (lf 3288473613) (lf 13422362652) (lf 3288473613) (lf 3288473613)) (node (lf 34638576050203) (lf 136347495612456) (lf 34638576050203) (lf 34638576050203)) (node (lf 9371954918371161129118) (lf 1144030862041071700) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211591) (lf 8191048005539336503318) (lf 3211591) (lf 3211591))) (node (node (lf 119857170497674) (lf 15033172026) (lf 119857170497674) (lf 119857170497674)) (node (lf 7822338331541218279556) (lf 125351037157420) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16711999717) (lf 972858889278226440) (lf 16711999717) (lf 16711999717)) (node (lf 3482023) (lf 891800692518862880) (lf 3482023) (lf 3482023))) (node (node (lf 125355399856260) (lf 126450682626076) (lf 125355399856260) (lf 125355399856260)) (node (lf 13758972100) (lf 139646433148980) (lf 13758972100) (lf 13758972100)) (node (lf 2023543) (lf 118753162035208) (lf 2023543) (lf 2023543)) (node (lf 17046790270) (lf 7969822198936891752496) (lf 17046790270) (lf 17046790270)))) (node (node (node (lf 79791760605864921497911300) (lf 1026930675532202056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 112155286732840) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 8412634141893413404744) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277089) (lf 6125039689778361270292) (lf 3277089) (lf 3277089))) (node (node (lf 5570207763) (lf 14227767336) (lf 5570207763) (lf 5570207763)) (node (lf 1144019320927797406) (lf 1117019159478976552) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6913040483) (lf 1117015860944044118) (lf 6913040483) (lf 6913040483)) (node (lf 3211601) (lf 7969822184643240591382) (lf 3211601) (lf 3211601))) (node (node (lf 6375596059) (lf 13690912844) (lf 6375596059) (lf 6375596059)) (node (lf 8486430125394151096454) (lf 1144050653250650156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13355938164155175485482) (lf 855768595756695560) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 1105931) (lf 7010591500505180471332) (lf 1105931) (lf 1105931))) (node (node (lf 1035927981531652230) (lf 112155286732828) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449862223) (lf 954863182198292534) (lf 7449862223) (lf 7449862223)) (node (lf 1144050661371723958) (lf 666609716033650700) (lf 1144050661371723958) (lf 1144050661371723958)) (node (lf 9328558120) (lf 7969885253729721565240) (lf 9328558120) (lf 9328558120))))) (node (node (node (node (lf 548899) (lf 136348770959400) (lf 8191327255104513048646) (lf 548899)) (node (lf 90068884532267570048622602) (lf 954873077803057180) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5839151171) (lf 1144014369366655030) (lf 5839151171) (lf 5839151171)) (node (lf 1040481) (lf 6789122472035066576908) (lf 1040481) (lf 1040481))) (node (node (lf 79174300680324) (lf 126452897726550) (lf 79174300680324) (lf 79174300680324)) (node (lf 101717107957927) (lf 125351036928040) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066955) (lf 8412697192288196706376) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211569) (lf 7969741118750436147220) (lf 3211569) (lf 3211569))) (node (node (lf 10182981059645553156100) (lf 17046683692) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 13624729795) (lf 981884780365135916) (lf 13624729795) (lf 13624729795)) (node (lf 15369789605) (lf 9371999954911015813216) (lf 15369789605) (lf 15369789605)) (node (lf 3473755) (lf 8191093043734633545754) (lf 3473755) (lf 3473755))) (node (node (lf 15100813471) (lf 17046683734) (lf 15100813471) (lf 15100813471)) (node (lf 14564270277) (lf 918844280247222324) (lf 14564270277) (lf 14564270277)) (node (lf 16040943823) (lf 972868784883023880) (lf 16040943823) (lf 16040943823)) (node (lf 1138746) (lf 7305703377987562766374) (lf 1138746) (lf 1138746)))) (node (node (node (lf 7158066364012550996100) (lf 3892740107) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719399) (lf 125351037157404) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530389) (lf 1035937872303685690) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293449) (lf 765688907835981836) (lf 3293449) (lf 3293449))) (node (node (lf 1302667) (lf 1117018059967332363) (lf 1302667) (lf 1302667)) (node (lf 9076626847213796245654) (lf 1026932871938015272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 105785658228184424664121374) (lf 9150639012831959007304) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3473723) (lf 882786896194338836) (lf 3473723) (lf 3473723))) (node (node (lf 100065692762246) (lf 116560447045686) (lf 100065692762246) (lf 100065692762246)) (node (lf 117111747289283) (lf 1035937872303685676) (lf 117111747289283) (lf 117111747289283)) (node (lf 16577781959) (lf 693635708220506120) (lf 16577781959) (lf 16577781959)) (node (lf 3424615) (lf 6494001599448057430048) (lf 3424615) (lf 3424615))) (node (node (lf 8338730055520019054755) (lf 139653412798566) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634004080183119200394) (lf 116554004594740) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974899) (lf 891817184522125320) (lf 974899) (lf 974899)) (node (lf 15033524320) (lf 8191246172719034187814) (lf 15033524320) (lf 15033524320)))) (node (node (node (lf 882795696851353733) (lf 1144014370239397942) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12819226791) (lf 116553870049320) (lf 12819226791) (lf 12819226791)) (node (lf 65426780905495) (lf 1053965465221333050) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277079) (lf 675621313334919188) (lf 3277079) (lf 3277079))) (node (node (lf 5435957257) (lf 15033171996) (lf 5435957257) (lf 5435957257)) (node (lf 1564735) (lf 1053962166686400552) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 8634085149367948017748) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342663) (lf 7231862349700968775702) (lf 3342663) (lf 3342663))) (node (node (lf 15944730714125) (lf 16643981370) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172896167501956) (lf 1008926169741606956) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2040037) (lf 738672804676943880) (lf 2040037) (lf 2040037)) (node (lf 3506547) (lf 7231871364596804927524) (lf 3506547) (lf 3506547))) (node (node (lf 30239724216359) (lf 100059182366748) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713499443340) (lf 1117012562409111604) (lf 112713499443340) (lf 112713499443340)) (node (lf 8121147447) (lf 5534689831825006821388) (lf 8121147447) (lf 8121147447)) (node (lf 112159514787868) (lf 7969885249331675054128) (lf 112159514787868) (lf 112159514787868)))) (node (node (node (lf 221195) (lf 1026932874555457612) (lf 221195) (lf 221195)) (node (lf 3959873587) (lf 123151745187880) (lf 3959873587) (lf 3959873587)) (node (lf 123709622493385) (lf 9371864833728054919240) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211559) (lf 7305631310497920057364) (lf 3211559) (lf 3211559))) (node (node (lf 10403094675) (lf 15301640232) (lf 10403094675) (lf 10403094675)) (node (lf 12819308721) (lf 100059182432300) (lf 12819308721) (lf 12819308721)) (node (lf 15504023779) (lf 1117019159478976598) (lf 15504023779) (lf 15504023779)) (node (lf 3342673) (lf 8191210135125922136086) (lf 3342673) (lf 3342673))) (node (node (lf 10805829787) (lf 136353133035596) (lf 10805829787) (lf 10805829787)) (node (lf 1646665) (lf 954863182198259764) (lf 1646665) (lf 1646665)) (node (lf 129207851638955) (lf 828750296124751880) (lf 129207851638955) (lf 129207851638955)) (node (lf 9060401163) (lf 7969822192339821985828) (lf 9060401163) (lf 9060401163))) (node (node (lf 22542605918217) (lf 125351036878876) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972615) (lf 900819986804178998) (lf 14966972615) (lf 14966972615)) (node (lf 16712130745) (lf 5682272791614206427148) (lf 16712130745) (lf 16712130745)) (node (lf 3892641803) (lf 8781560007372927746104) (lf 3892641803) (lf 3892641803))))) (node (node (node (node (lf 1204357) (lf 112159514787884) (lf 1204357) (lf 1204357)) (node (lf 128654538793098) (lf 1026930672914726940) (lf 128654538793098) (lf 128654538793098)) (node (lf 14295916739) (lf 8634085132875273601078) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 7969714092754625363980) (lf 3195139) (lf 3195139))) (node (node (lf 253969) (lf 1117012563684425818) (lf 253969) (lf 253969)) (node (lf 135802102669479) (lf 918844280247222312) (lf 135802102669479) (lf 135802102669479)) (node (lf 122060489244826) (lf 9371927884122838220872) (lf 122060489244826) (lf 122060489244826)) (node (lf 3375413) (lf 7305703368091958116372) (lf 3375413) (lf 3375413))) (node (node (lf 116558232961156) (lf 13690830900) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235375299) (lf 112155286781996) (lf 15235375299) (lf 15235375299)) (node (lf 61029808365639) (lf 9372063010803357253738) (lf 61029808365639) (lf 61029808365639)) (node (lf 3277151) (lf 8191102050933888303130) (lf 3277151) (lf 3277151))) (node (node (lf 2617548835) (lf 139652607492186) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 1008916274136809524) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114718415) (lf 882802288551657480) (lf 17114718415) (lf 17114718415)) (node (lf 13691347020) (lf 7305739406784581795878) (lf 13691347020) (lf 13691347020)))) (node (node (node (lf 2483101701) (lf 123154631229492) (lf 2483101701) (lf 2483101701)) (node (lf 4228243499) (lf 1026943867054456860) (lf 4228243499) (lf 4228243499)) (node (lf 118761551708308) (lf 1026932871938015290) (lf 118761551708308) (lf 118761551708308)) (node (lf 3244301) (lf 7231952416195958210572) (lf 3244301) (lf 3244301))) (node (node (lf 1695879) (lf 1117021358502264843) (lf 1695879) (lf 1695879)) (node (lf 31339772813353) (lf 1008922871206674472) (lf 31339772813353) (lf 31339772813353)) (node (lf 123710025195679) (lf 8412724216084984234060) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309887) (lf 8781541973183208931348) (lf 3309887) (lf 3309887))) (node (node (lf 50031738724379) (lf 125356540198966) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840344261) (lf 116554004594732) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526567) (lf 765693303332175880) (lf 131407143526567) (lf 131407143526567)) (node (lf 3441003) (lf 7969741125347505913888) (lf 3441003) (lf 3441003))) (node (node (lf 55528357437477) (lf 2953117724) (lf 55528357437477) (lf 55528357437477)) (node (lf 1679437) (lf 1035944469373550644) (lf 1679437) (lf 1679437)) (node (lf 1666396739890462770) (lf 107757508788232) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 15436144742) (lf 7969786166841337839658) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 319495) (lf 128652189450298) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 125351036813352) (lf 1450033) (lf 1450033)) (node (lf 53332287348821) (lf 1144039658134208570) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195163) (lf 6272586620770541846548) (lf 3195163) (lf 3195163))) (node (node (lf 10805715085) (lf 16643981340) (lf 10805715085) (lf 10805715085)) (node (lf 11732696719070564040734) (lf 1035951066443415592) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332287299617) (lf 9371981933915436531796) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162443) (lf 747680006884605974) (lf 3162443) (lf 3162443))) (node (node (lf 1279038238836817932) (lf 13422477384) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 47834058006599) (lf 1026943867054456876) (lf 47834058006599) (lf 47834058006599)) (node (lf 136354878750920) (lf 882787994900283400) (lf 136354878750920) (lf 136354878750920)) (node (lf 3408249) (lf 6789167521225479897124) (lf 3408249) (lf 3408249))) (node (node (lf 88858040197222780681601030) (lf 5771722780) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465223) (lf 1117015860944044084) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 6124985642184786214924) (lf 7986798647) (lf 7986798647)) (node (lf 128652189450268) (lf 7305766438277950718008) (lf 128652189450268) (lf 128652189450268)))) (node (node (node (lf 1269899) (lf 1144026464867303500) (lf 1269899) (lf 1269899)) (node (lf 1387139475112869924) (lf 139646432870440) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1117015867454554312) (lf 8412670170690432434248) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326247) (lf 6493992585651732906004) (lf 3326247) (lf 3326247))) (node (node (lf 12013723795) (lf 17046683688) (lf 12013723795) (lf 12013723795)) (node (lf 1515681) (lf 116553870114860) (lf 1515681) (lf 1515681)) (node (lf 15772475619) (lf 1144050653250650198) (lf 15772475619) (lf 15772475619)) (node (lf 3473749) (lf 8191246163922941165590) (lf 3473749) (lf 3473749))) (node (node (lf 10671579287) (lf 123159530176596) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852103) (lf 1035927976698888244) (lf 48933703852103) (lf 48933703852103)) (node (lf 129207784521898) (lf 765702099425329160) (lf 129207784521898) (lf 129207784521898)) (node (lf 1138716) (lf 7969876235535350530084) (lf 1138716) (lf 1138716))) (node (node (lf 31339370061861) (lf 900819985864507420) (lf 31339370061861) (lf 31339370061861)) (node (lf 53331750395977) (lf 8486403093894271664182) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735103) (lf 6125012663782550487052) (lf 8523735103) (lf 8523735103)) (node (lf 112159514787880) (lf 8781623057767711047736) (lf 112159514787880) (lf 112159514787880)))))) (node (node (node (node (node (lf 286725) (lf 123151745089547) (lf 8191327250706466537534) (lf 286725)) (node (lf 10920724715757726105608) (lf 1026920777309929500) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12396644407632502292496) (lf 8265096208204882935862) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140203773386943) (lf 7305604284502109274124) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 42334217674757) (lf 1035944471588290644) (lf 42334217674757) (lf 42334217674757)) (node (lf 34638441930791) (lf 1026920777309929512) (lf 34638441930791) (lf 34638441930791)) (node (lf 1117015867454554312) (lf 981894675970048072) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260715) (lf 7969732111551181389844) (lf 3260715) (lf 3260715))) (node (node (lf 1220629) (lf 14227767340) (lf 1220629) (lf 1220629)) (node (lf 4765294659) (lf 126450682724396) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 9150612001129799385178) (lf 1876069) (lf 1876069)) (node (lf 3424599) (lf 6789122479731647971354) (lf 3424599) (lf 3424599))) (node (node (lf 14966841503) (lf 139652204838996) (lf 14966841503) (lf 14966841503)) (node (lf 48933166948361) (lf 5771837492) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076833839) (lf 972867685371379720) (lf 61030076833839) (lf 61030076833839)) (node (lf 1138732) (lf 972867685371740196) (lf 1138732) (lf 1138732)))) (node (node (node (lf 1597575) (lf 125353654517804) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 1117004865827602460) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 9150639002936354357302) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 7305649320498383061004) (lf 3350935) (lf 3350935))) (node (node (lf 647215) (lf 1053965467436007520) (lf 647215) (lf 647215)) (node (lf 105015642742935) (lf 1026930672914726952) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034775) (lf 9371954905720602493000) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522869) (lf 828743700665794580) (lf 3522869) (lf 3522869))) (node (node (lf 10256632915856606773254) (lf 15301640244) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 55531042054213) (lf 139646432919596) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012120989734) (lf 747674506507681800) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3391845) (lf 882790194729222170) (lf 3391845) (lf 3391845))) (node (node (lf 12013838499) (lf 139653010145376) (lf 12013838499) (lf 12013838499)) (node (lf 120410416455883) (lf 954875276826345524) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203773452495) (lf 882806686598234120) (lf 140203773452495) (lf 140203773452495)) (node (lf 704523) (lf 8781478932684030279718) (lf 704523) (lf 704523)))) (node (node (node (lf 4630683653) (lf 100064618528822) (lf 4630683653) (lf 4630683653)) (node (lf 11879702699) (lf 1117021358502264860) (lf 11879702699) (lf 11879702699)) (node (lf 52232775721031) (lf 1144030862041055290) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260687) (lf 7231979437793722482700) (lf 3260687) (lf 3260687))) (node (node (lf 1187857) (lf 426012) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 119852807929896) (lf 16711622839) (lf 16711622839)) (node (lf 1144037465621479630) (lf 1035944469373567060) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3227973) (lf 5903651740395191353366) (lf 3227973) (lf 3227973))) (node (node (lf 86871821664394) (lf 14227767354) (lf 86871821664394) (lf 86871821664394)) (node (lf 125907840311429) (lf 1053958868151468076) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805189808295) (lf 891794094777597960) (lf 135805189808295) (lf 135805189808295)) (node (lf 3285391) (lf 7969849211738563002400) (lf 3285391) (lf 3285391))) (node (node (lf 11074289796) (lf 5771690012) (lf 11074289796) (lf 11074289796)) (node (lf 1495237412451287052) (lf 125351037157428) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859763) (lf 972886377069330440) (lf 1859763) (lf 1859763)) (node (lf 16644137080) (lf 7969885246033140170794) (lf 16644137080) (lf 16644137080)))) (node (node (node (lf 40134926016521) (lf 954873077803057159) (lf 40134926016521) (lf 40134926016521)) (node (lf 1369121227842846736) (lf 100059182432296) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 66526426882121) (lf 918844280918343752) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178785) (lf 693635711844433940) (lf 3178785) (lf 3178785))) (node (node (lf 1543675923) (lf 475176) (lf 1543675923) (lf 1543675923)) (node (lf 17114325151) (lf 1053967664244621352) (lf 17114325151) (lf 17114325151)) (node (lf 15101313184) (lf 1026943867054456918) (lf 15101313184) (lf 15101313184)) (node (lf 3457357) (lf 8191147084731138834454) (lf 3457357) (lf 3457357))) (node (node (lf 6375612447) (lf 136352864600136) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768226848774) (lf 1053968763756265516) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630363545429098538) (lf 720660604922314760) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3219847) (lf 7305703376888051138596) (lf 3219847) (lf 3219847))) (node (node (lf 819750800901554310) (lf 100059182432284) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731147) (lf 1117021358502264884) (lf 7449731147) (lf 7449731147)) (node (lf 17114783975) (lf 7231790286609372577804) (lf 17114783975) (lf 17114783975)) (node (lf 2953117707) (lf 882806687403638840) (lf 2953117707) (lf 2953117707))))) (node (node (node (node (lf 548875) (lf 126453166161960) (lf 972885277557784644) (lf 548875)) (node (lf 58827831877675) (lf 125351036928028) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 1026920777310191670) (lf 6107603027) (lf 6107603027)) (node (lf 140203706269886) (lf 6051252709085342334988) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 81000834017446539126980612) (lf 1144030862913814612) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 65424633159703) (lf 116553870164008) (lf 65424633159703) (lf 65424633159703)) (node (lf 1558297154224275482) (lf 1117002666804428872) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3457325) (lf 7010510426915794632724) (lf 3457325) (lf 3457325))) (node (node (lf 10182836931262867980292) (lf 15435874348) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 13624713411) (lf 900819985864507436) (lf 13624713411) (lf 13624713411)) (node (lf 1603336999258325028) (lf 8634103170363527299168) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359067) (lf 7969714100451206758426) (lf 3359067) (lf 3359067))) (node (node (lf 10625756950164884652048) (lf 15435874390) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 119310502125765) (lf 128649974464564) (lf 119310502125765) (lf 119310502125765)) (node (lf 110621361574202983892762670) (lf 882796790993436680) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 12214951990) (lf 6789167522324991524902) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 1335443) (lf 139647305891884) (lf 1335443) (lf 1335443)) (node (lf 1351106279510409228) (lf 1026937269984591900) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1531270608053633044) (lf 981894675969933370) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211529) (lf 6789167508031340363788) (lf 3211529) (lf 3211529))) (node (node (lf 1302673) (lf 1144037459110920203) (lf 1302673) (lf 1302673)) (node (lf 7010591510958326464662) (lf 1144024264971190312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701855) (lf 9371972920119112007752) (lf 69825498701855) (lf 69825498701855)) (node (lf 3359035) (lf 855765298430066708) (lf 3359035) (lf 3359035))) (node (node (lf 100615985488019) (lf 17046683700) (lf 100615985488019) (lf 100615985488019)) (node (lf 97926681079912863791333380) (lf 981894675969933356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 891789696731021320) (lf 16577847527) (lf 16577847527)) (node (lf 3539301) (lf 6789140497428692369440) (lf 3539301) (lf 3539301))) (node (node (lf 15235080355) (lf 139653278580836) (lf 15235080355) (lf 15235080355)) (node (lf 129207314784459) (lf 1035940071326974004) (lf 129207314784459) (lf 129207314784459)) (node (lf 1949872) (lf 972878680487821320) (lf 1949872) (lf 1949872)) (node (lf 14630871130) (lf 7969876236634862157862) (lf 14630871130) (lf 14630871130)))) (node (node (node (lf 11074183301) (lf 1026920777309929483) (lf 11074183301) (lf 11074183301)) (node (lf 11745452199) (lf 3892674600) (lf 11745452199) (lf 11745452199)) (node (lf 47834326425623) (lf 1026940568519524410) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227925) (lf 7969885229540465754124) (lf 3227925) (lf 3227925))) (node (node (lf 5435957261) (lf 14227767324) (lf 5435957261) (lf 5435957261)) (node (lf 1414164371814629418) (lf 139646433148968) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1144037465621381278) (lf 9150566961834990714964) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3227975) (lf 7305631311597431685142) (lf 3227975) (lf 3227975))) (node (node (lf 981871590588432522) (lf 15301640250) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412634141899923931268) (lf 126450683002924) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2040039) (lf 999880487445102600) (lf 2040039) (lf 2040039)) (node (lf 3359091) (lf 7969885240535582031904) (lf 3359091) (lf 3359091))) (node (node (lf 125355399856260) (lf 136347495235612) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713499443340) (lf 1008926169741606964) (lf 112713499443340) (lf 112713499443340)) (node (lf 8523817079) (lf 130849266335752) (lf 8523817079) (lf 8523817079)) (node (lf 9328459804) (lf 8781478938181588418608) (lf 9328459804) (lf 9328459804)))) (node (node (node (lf 9740205152083120300038) (lf 1117002668079775816) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3691421747) (lf 116553870114856) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769417) (lf 8486421118188385828936) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326241) (lf 6272613642368306118676) (lf 3326241) (lf 3326241))) (node (node (lf 1812127763) (lf 704552) (lf 1812127763) (lf 1812127763)) (node (lf 1564857) (lf 1144040757645852712) (lf 1564857) (lf 1564857)) (node (lf 7181475939) (lf 1035953265466703958) (lf 7181475939) (lf 7181475939)) (node (lf 3244369) (lf 8191183113528157863958) (lf 3244369) (lf 3244369))) (node (node (lf 4228112407) (lf 123158993305676) (lf 4228112407) (lf 4228112407)) (node (lf 1035937878814244998) (lf 100059450884148) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407411962059) (lf 738678302235164680) (lf 131407411962059) (lf 131407411962059)) (node (lf 9060024331) (lf 7231952429390097743908) (lf 9060024331) (lf 9060024331))) (node (node (lf 8486322024707295297670) (lf 116553870114844) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198023) (lf 1008906378532044854) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 7969660049559096819724) (lf 2039929) (lf 2039929)) (node (lf 100064618266664) (lf 8191246182614638837816) (lf 100064618266664) (lf 100064618266664))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646432772107) (lf 1071975465952673872) (lf 77978150488493595035746308)) (node (lf 90068884532267569981440010) (lf 109956934729756) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839151123) (lf 9150566945342316298294) (lf 5839151123) (lf 5839151123)) (node (lf 991329) (lf 7010483400919983849484) (lf 991329) (lf 991329))) (node (node (lf 918813498284261508) (lf 136348770959446) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015777091751) (lf 126450682773544) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066907) (lf 8486484168583169130568) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244337) (lf 6789167512429386874900) (lf 3244337) (lf 3244337))) (node (node (lf 10000416900) (lf 12214255668) (lf 10000416900) (lf 10000416900)) (node (lf 14161600707) (lf 1008906378532012076) (lf 14161600707) (lf 14161600707)) (node (lf 15369543845) (lf 9372063005305799114848) (lf 15369543845) (lf 15369543845)) (node (lf 3490139) (lf 6789149501329412243482) (lf 3490139) (lf 3490139))) (node (node (lf 15100813457) (lf 123159932829786) (lf 15100813457) (lf 15100813457)) (node (lf 118760746303684) (lf 954873077803057204) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943791) (lf 999890383049900040) (lf 16040943791) (lf 16040943791)) (node (lf 13422878792) (lf 7969786164642314584102) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 1089541) (lf 112159514787892) (lf 1089541) (lf 1089541)) (node (lf 4228259887) (lf 136347495612444) (lf 4228259887) (lf 4228259887)) (node (lf 117112149942421) (lf 1053952271081603130) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326217) (lf 7969759128750899150860) (lf 3326217) (lf 3326217))) (node (node (lf 1433739) (lf 1117018061242564708) (lf 1433739) (lf 1433739)) (node (lf 9076653869361651826838) (lf 1117004865827602472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105785658228184424395685918) (lf 9371999941716876279880) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3506491) (lf 7453376399873705295892) (lf 3506491) (lf 3506491))) (node (node (lf 100066162565254) (lf 12214517814) (lf 100066162565254) (lf 100066162565254)) (node (lf 125907840311491) (lf 1053952271081603116) (lf 125907840311491) (lf 125907840311491)) (node (lf 16577781927) (lf 720657306387382280) (lf 16577781927) (lf 16577781927)) (node (lf 3457383) (lf 6789149504627947126816) (lf 3457383) (lf 3457383))) (node (node (lf 1351717) (lf 136355146301546) (lf 1351717) (lf 1351717)) (node (lf 8634058124478226456714) (lf 981901273039798324) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 811091) (lf 104458973855752) (lf 811091) (lf 811091)) (node (lf 15301927012) (lf 972868784883367974) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 1105927) (lf 109960491499578) (lf 1105927) (lf 1105927)) (node (lf 16040452263) (lf 5771722792) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151174) (lf 1144037459110920250) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293463) (lf 7969669061156398088212) (lf 3293463) (lf 3293463))) (node (node (lf 3288604689) (lf 15301640220) (lf 3288604689) (lf 3288604689)) (node (lf 69823216705591) (lf 1117012562409111592) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018337) (lf 9150593983432754987092) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408201) (lf 8191093041535610290198) (lf 3408201) (lf 3408201))) (node (node (lf 18143888187405) (lf 17046683706) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 1035947767908483116) (lf 1630279) (lf 1630279)) (node (lf 1876169) (lf 747680004065902600) (lf 1876169) (lf 1876169)) (node (lf 3539315) (lf 7305658340891777351716) (lf 3539315) (lf 3539315))) (node (node (lf 56628003282983) (lf 109955994976284) (lf 56628003282983) (lf 56628003282983)) (node (lf 13758922892) (lf 1144034160575987764) (lf 13758922892) (lf 13758922892)) (node (lf 8523800679) (lf 5682263784414951669772) (lf 8523800679) (lf 8523800679)) (node (lf 116557561364508) (lf 8191246178216592326704) (lf 116557561364508) (lf 116557561364508)))) (node (node (node (lf 352267) (lf 1053954472319729740) (lf 352267) (lf 352267)) (node (lf 12282388643) (lf 125351036878888) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930389) (lf 954873077937373256) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227943) (lf 720657309608706068) (lf 3227943) (lf 3227943))) (node (node (lf 12013707411) (lf 15435874344) (lf 12013707411) (lf 12013707411)) (node (lf 12819308705) (lf 3892740140) (lf 12819308705) (lf 12819308705)) (node (lf 15772459235) (lf 1144040757645852758) (lf 15772459235) (lf 15772459235)) (node (lf 3375445) (lf 882787995705966614) (lf 3375445) (lf 3375445))) (node (node (lf 10805829783) (lf 139651667968076) (lf 10805829783) (lf 10805829783)) (node (lf 44535120453701) (lf 100061329932340) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857656139978) (lf 891800691847462920) (lf 130857656139978) (lf 130857656139978)) (node (lf 123154362793995) (lf 8191183121224739258404) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 31339370061863) (lf 136347495333916) (lf 31339370061863) (lf 31339370061863)) (node (lf 16040714439) (lf 8043681236124437119030) (lf 16040714439) (lf 16040714439)) (node (lf 16711884985) (lf 6272568601973985820684) (lf 16711884985) (lf 16711884985)) (node (lf 9328607272) (lf 972878680488017976) (lf 9328607272) (lf 9328607272))))) (node (node (node (node (lf 1335429) (lf 116557292929068) (lf 1335429) (lf 1335429)) (node (lf 128654337392778) (lf 1035937872303685660) (lf 128654337392778) (lf 128654337392778)) (node (lf 14295916691) (lf 9371954895824997842998) (lf 14295916691) (lf 14295916691)) (node (lf 3252619) (lf 6125057699778824273932) (lf 3252619) (lf 3252619))) (node (node (lf 385041) (lf 1144034161448697946) (lf 385041) (lf 385041)) (node (lf 135802102669463) (lf 954873077803057192) (lf 135802102669463) (lf 135802102669463)) (node (lf 122060489179290) (lf 8412724213885960978504) (lf 122060489179290) (lf 122060489179290)) (node (lf 3391797) (lf 792714903646765076) (lf 3391797) (lf 3391797))) (node (node (lf 116558232961156) (lf 14227767348) (lf 116558232961156) (lf 116558232961156)) (node (lf 1613893) (lf 116553870164012) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 666609712007053320) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 6789167515727921758234) (lf 3318163) (lf 3318163))) (node (node (lf 2885984291) (lf 125359358771296) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 1026930672914726964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114718383) (lf 891809487940616200) (lf 17114718383) (lf 17114718383)) (node (lf 14228185172) (lf 7453313359374526644262) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 4630585349) (lf 125351036878859) (lf 4630585349) (lf 4630585349)) (node (lf 7449468971) (lf 1035951066443415580) (lf 7449468971) (lf 7449468971)) (node (lf 972894631594852500) (lf 1117004865827602490) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326221) (lf 7305739392490930634764) (lf 3326221) (lf 3326221))) (node (node (lf 1433759) (lf 1117021359777448042) (lf 1433759) (lf 1433759)) (node (lf 66524279136309) (lf 1026937269984591912) (lf 66524279136309) (lf 66524279136309)) (node (lf 140202833862863) (lf 8486511192379956658252) (lf 140202833862863) (lf 140202833862863)) (node (lf 3350935) (lf 909808493958610964) (lf 3350935) (lf 3350935))) (node (node (lf 50031738740763) (lf 128655075131446) (lf 50031738740763) (lf 50031738740763)) (node (lf 112713432342661) (lf 981901273039798316) (lf 112713432342661) (lf 112713432342661)) (node (lf 127008828350631) (lf 792714901499052040) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457387) (lf 7305703374689027883040) (lf 3457387) (lf 3457387))) (node (node (lf 29139809902597) (lf 3489988636) (lf 29139809902597) (lf 29139809902597)) (node (lf 44535388921925) (lf 1117009263874179124) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 972885277557686280) (lf 2023651) (lf 2023651)) (node (lf 15435874315) (lf 7010591503803715354666) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 581639) (lf 136347495383051) (lf 581639) (lf 581639)) (node (lf 26941055115281) (lf 126450682658856) (lf 26941055115281) (lf 26941055115281)) (node (lf 48934106603593) (lf 1117019159478976570) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277083) (lf 6493947549655459119124) (lf 3277083) (lf 3277083))) (node (node (lf 11879456909) (lf 17046683676) (lf 11879456909) (lf 11879456909)) (node (lf 12819292335) (lf 1053965465221333032) (lf 12819292335) (lf 12819292335)) (node (lf 6510223393) (lf 9371999948313946046548) (lf 6510223393) (lf 6510223393)) (node (lf 3195211) (lf 7969741119849947774998) (lf 3195211) (lf 3195211))) (node (node (lf 1302559) (lf 123158724870216) (lf 1302559) (lf 1302559)) (node (lf 56630151028807) (lf 1035951066443415596) (lf 56630151028807) (lf 56630151028807)) (node (lf 1925227) (lf 891795194289242120) (lf 1925227) (lf 1925227)) (node (lf 3449251) (lf 7231889378995314442276) (lf 3449251) (lf 3449251))) (node (node (lf 88859811084653856798556166) (lf 123151745122332) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6376005711) (lf 1144037459110920244) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 6272559594774731063308) (lf 7986667575) (lf 7986667575)) (node (lf 136348502523932) (lf 7969849224932702535736) (lf 136348502523932) (lf 136348502523932)))) (node (node (node (lf 1400971) (lf 981901276328181844) (lf 1400971) (lf 1400971)) (node (lf 1387139475112869908) (lf 100059450884136) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 123159866671304) (lf 8486457146985404858440) (lf 123159866671304) (lf 123159866671304)) (node (lf 3457321) (lf 6789140490831622602772) (lf 3457321) (lf 3457321))) (node (node (lf 14161207443) (lf 426028) (lf 14161207443) (lf 14161207443)) (node (lf 1450145) (lf 5771788332) (lf 1450145) (lf 1450145)) (node (lf 15504007331) (lf 8412724223781565628506) (lf 15504007331) (lf 15504007331)) (node (lf 3490133) (lf 972859988790345750) (lf 3490133) (lf 3490133))) (node (node (lf 12819095707) (lf 125358553464916) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453641) (lf 1144014369366392884) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071985919098699946) (lf 792723697592205320) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 1105960) (lf 8191237164420267802660) (lf 1105960) (lf 1105960))) (node (node (lf 26940786647049) (lf 918834384642424860) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388905489) (lf 8633977046484216512566) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826438225983) (lf 6272586616372495335436) (lf 69826438225983) (lf 69826438225983)) (node (lf 116557292929064) (lf 891817185193279550) (lf 116557292929064) (lf 116557292929064)))))) (node (node (node (node (node (lf 548869) (lf 125351036780555) (lf 891820483728162884) (lf 548869)) (node (lf 1400875) (lf 1035927976698888220) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502259728) (lf 8412670160794827784246) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140204243271902) (lf 693631313797922828) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 42334217805837) (lf 1053958870366240852) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638441930775) (lf 1035927976698888232) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794139) (lf 1008916274136924232) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 8191093040436098662420) (lf 3309867) (lf 3309867))) (node (node (lf 29139004465171) (lf 704556) (lf 29139004465171) (lf 29139004465171)) (node (lf 5033730115) (lf 136347495333932) (lf 5033730115) (lf 5033730115)) (node (lf 195719848542276) (lf 9150639022727563657306) (lf 195719848542276) (lf 195719848542276)) (node (lf 3490135) (lf 7010483408616565243930) (lf 3490135) (lf 3490135))) (node (node (lf 1318945) (lf 14630469718) (lf 1318945) (lf 1318945)) (node (lf 48933703852041) (lf 119852807700532) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503516619794991923246) (lf 999889283538255880) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 1105972) (lf 999889283538616356) (lf 1105972) (lf 1105972)))) (node (node (node (lf 1204363) (lf 126453166161964) (lf 1204363) (lf 1204363)) (node (lf 1351106279510458404) (lf 116554004594716) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48933972254741) (lf 918844280247222330) (lf 48933972254741) (lf 48933972254741)) (node (lf 3449251) (lf 7969732107153134878732) (lf 3449251) (lf 3449251))) (node (node (lf 81605370723245044590002182) (lf 1117015861950873696) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802505322663) (lf 1035937872303685672) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825498701915) (lf 8486529204579442917448) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359031) (lf 7969822183543728963604) (lf 3359031) (lf 3359031))) (node (node (lf 10256777031044682629126) (lf 15435874356) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 55531042086981) (lf 918844280247222316) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911075) (lf 765688905285599240) (lf 16040911075) (lf 16040911075)) (node (lf 3424613) (lf 891797393983979546) (lf 3424613) (lf 3424613))) (node (node (lf 15235063971) (lf 126459138850916) (lf 15235063971) (lf 15235063971)) (node (lf 129206509478091) (lf 112155958018100) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203773452463) (lf 891813885987192840) (lf 140203773452463) (lf 140203773452463)) (node (lf 1138774) (lf 7969849215037097885734) (lf 1138774) (lf 1138774)))) (node (node (node (lf 10000375941) (lf 981884783653765174) (lf 10000375941) (lf 10000375941)) (node (lf 11879702695) (lf 1144050653250650140) (lf 11879702695) (lf 11879702695)) (node (lf 52232775720983) (lf 123151745466426) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293455) (lf 7969849200743446724620) (lf 3293455) (lf 3293455))) (node (node (lf 1140957193) (lf 12214255644) (lf 1140957193) (lf 1140957193)) (node (lf 16644513974) (lf 123151745466408) (lf 16644513974) (lf 16644513974)) (node (lf 1008928926708908190) (lf 1053958868151484500) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342661) (lf 6051225692985136201750) (lf 3342661) (lf 3342661))) (node (node (lf 981871590588432522) (lf 704570) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182341) (lf 1144030862041055276) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870067985174806694) (lf 909808493555515400) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309935) (lf 7305793446681575456800) (lf 3309935) (lf 3309935))) (node (node (lf 15302172834) (lf 123151745089564) (lf 15302172834) (lf 15302172834)) (node (lf 1495239061920055308) (lf 126450683002932) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1728691) (lf 999907975236206600) (lf 1728691) (lf 1728691)) (node (lf 17046757502) (lf 7010591507102250238000) (lf 17046757502) (lf 17046757502)))) (node (node (node (lf 9740061023700435124228) (lf 954873077803057163) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1450159) (lf 3892740136) (lf 1450159) (lf 1450159)) (node (lf 53332287332425) (lf 8043699260418551283784) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211553) (lf 7969687075554907602964) (lf 3211553) (lf 3211553))) (node (node (lf 1812111379) (lf 13422362664) (lf 1812111379) (lf 1812111379)) (node (lf 140200551833775) (lf 1144039658134208552) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101264032) (lf 1035951066443415638) (lf 15101264032) (lf 15101264032)) (node (lf 3539277) (lf 7305739397988488773654) (lf 3539277) (lf 3539277))) (node (node (lf 2080595991) (lf 139651399532616) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 1117021358502264876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545428901930) (lf 747682203089190920) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3416479) (lf 7969786163542802956324) (lf 3416479) (lf 3416479))) (node (node (lf 1035923583015338118) (lf 3892740124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989319) (lf 1144050653250650164) (lf 6375989319) (lf 6375989319)) (node (lf 17114783927) (lf 7305577262904345001996) (lf 17114783927) (lf 17114783927)) (node (lf 9328492584) (lf 7453376419664914595896) (lf 9328492584) (lf 9328492584))))) (node (node (node (node (lf 286739) (lf 128652189450280) (lf 972886377069412422) (lf 286739)) (node (lf 90067113590792198824411146) (lf 139646432919580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5704933395) (lf 1035927976699150390) (lf 5704933395) (lf 5704933395)) (node (lf 1148553160883421374) (lf 6125039685380314759180) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 81000834017453136398098442) (lf 123154362794070) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 93696104730989123407855654) (lf 5771837480) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558297154224209946) (lf 1144024264971305032) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522861) (lf 7305658332095684329492) (lf 3522861) (lf 3522861))) (node (node (lf 10182981046450943836164) (lf 15704342572) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 14161584323) (lf 954863182198259756) (lf 14161584323) (lf 14161584323)) (node (lf 195719848296484) (lf 8634112177562782056544) (lf 195719848296484) (lf 195719848296484)) (node (lf 3391835) (lf 6272631660065350516762) (lf 3391835) (lf 3391835))) (node (node (lf 1297089471455674384) (lf 15704342614) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 13490512069) (lf 136347495383092) (lf 13490512069) (lf 13490512069)) (node (lf 16040943847) (lf 891803990382395400) (lf 16040943847) (lf 16040943847)) (node (lf 1105978) (lf 7010528451209908797478) (lf 1105978) (lf 1105978)))) (node (node (node (lf 1597587) (lf 100059182432267) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 119852807929884) (lf 1433647) (lf 1433647)) (node (lf 1531272257522401300) (lf 1008916274136809530) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3227913) (lf 7010528436916257636364) (lf 3227913) (lf 3227913))) (node (node (lf 1433745) (lf 1144037459983581280) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651925158) (lf 954875276826345512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364451415) (lf 8634112164368642523208) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391803) (lf 7969849205141493235732) (lf 3391803) (lf 3391803))) (node (node (lf 819742003734659206) (lf 12214288438) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 97926681115943860034904068) (lf 1008916274136809516) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16040911047) (lf 972854491231649800) (lf 16040911047) (lf 16040911047)) (node (lf 3359079) (lf 7969732118148251156512) (lf 3359079) (lf 3359079))) (node (node (lf 12013887651) (lf 128658296356966) (lf 12013887651) (lf 12013887651)) (node (lf 129207314800843) (lf 1117004865827602484) (lf 129207314800843) (lf 129207314800843)) (node (lf 974947) (lf 999900278654697480) (lf 974947) (lf 974947)) (node (lf 15033491552) (lf 891803991053746214) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 13221666949) (lf 1035927978913873974) (lf 13221666949) (lf 13221666949)) (node (lf 12819226795) (lf 109955994976296) (lf 12819226795) (lf 12819226795)) (node (lf 65427317907527) (lf 1117012562409111610) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162391) (lf 5682272796012252938260) (lf 3162391) (lf 3162391))) (node (node (lf 2214731785) (lf 704540) (lf 2214731785) (lf 2214731785)) (node (lf 1414164371814629402) (lf 1026940568519524392) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1144036915530023070) (lf 8412724220483030745172) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3260743) (lf 6125057705276382412822) (lf 3260743) (lf 3260743))) (node (node (lf 18143888236565) (lf 15435874362) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670170696942895236) (lf 136347495612460) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892553) (lf 1071938082556772360) (lf 1892553) (lf 1892553)) (node (lf 3391859) (lf 6494001601647080685604) (lf 3391859) (lf 3391859))) (node (node (lf 15302172804) (lf 139646432772124) (lf 15302172804) (lf 15302172804)) (node (lf 112713499443340) (lf 1026940568519524404) (lf 112713499443340) (lf 112713499443340)) (node (lf 8121147495) (lf 999917870841004040) (lf 8121147495) (lf 8121147495)) (node (lf 100064886702108) (lf 7969849220534656024624) (lf 100064886702108) (lf 100064886702108)))) (node (node (node (lf 1138699) (lf 954875280517398604) (lf 1138699) (lf 1138699)) (node (lf 3959857203) (lf 5771788328) (lf 3959857203) (lf 3959857203)) (node (lf 12691792317210438565960) (lf 8633995070778330677320) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3227941) (lf 6789122476433113088020) (lf 3227941) (lf 3227941))) (node (node (lf 3422740499) (lf 14630469672) (lf 3422740499) (lf 3422740499)) (node (lf 1564849) (lf 1117021358502264872) (lf 1564849) (lf 1564849)) (node (lf 7181492323) (lf 1053967664244621398) (lf 7181492323) (lf 7181492323)) (node (lf 3260753) (lf 7305766419586253045782) (lf 3260753) (lf 3260753))) (node (node (lf 6375596055) (lf 125358016593996) (lf 6375596055) (lf 6375596055)) (node (lf 1035941177416278150) (lf 900819985864507444) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407411962027) (lf 747685501624123400) (lf 131407411962027) (lf 131407411962027)) (node (lf 100064618266635) (lf 7305739405685070168100) (lf 100064618266635) (lf 100064618266635))) (node (node (lf 26940786663461) (lf 5771788316) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972619) (lf 7527172402059630149686) (lf 14966972619) (lf 14966972619)) (node (lf 8121147481) (lf 8191020978444014092300) (lf 8121147481) (lf 8121147481)) (node (lf 100059182333963) (lf 8781541992974418231352) (lf 100059182333963) (lf 100059182333963))))) (node (node (node (node (lf 1106053) (lf 3892674571) (lf 1106053) (lf 1106053)) (node (lf 95668988559498) (lf 981894675969933340) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107586579) (lf 8412724203990356328502) (lf 6107586579) (lf 6107586579)) (node (lf 3162371) (lf 7305631306099873546252) (lf 3162371) (lf 3162371))) (node (node (lf 112159850864778) (lf 1026940568519524363) (lf 112159850864778) (lf 112159850864778)) (node (lf 105015777091735) (lf 136347495383080) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 8634058121173113978952) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309873) (lf 7969759133148945661972) (lf 3309873) (lf 3309873))) (node (node (lf 116558232961156) (lf 475188) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235342531) (lf 1026920777309929516) (lf 15235342531) (lf 15235342531)) (node (lf 125909249589412) (lf 9371999958209550696550) (lf 125909249589412) (lf 125909249589412)) (node (lf 3539291) (lf 7305658335394219212826) (lf 3539291) (lf 3539291))) (node (node (lf 123156108132496) (lf 125358956118106) (lf 123156108132496) (lf 123156108132496)) (node (lf 1663051) (lf 109956934729780) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 792726996127137800) (lf 17114718439) (lf 17114718439)) (node (lf 13422911560) (lf 7010591501604692099110) (lf 13422911560) (lf 13422911560)))) (node (node (node (lf 872488965) (lf 5771788299) (lf 872488965) (lf 872488965)) (node (lf 7449485359) (lf 139646433148956) (lf 7449485359) (lf 7449485359)) (node (lf 119311307415701) (lf 1117002666804314170) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178765) (lf 7969786150348663422988) (lf 3178765) (lf 3178765))) (node (node (lf 1695883) (lf 1144039658134208523) (lf 1695883) (lf 1695883)) (node (lf 9076653868811560468630) (lf 116554004594728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195727) (lf 9372062992111659581512) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522875) (lf 891794095449096212) (lf 3522875) (lf 3522875))) (node (node (lf 819742003734659206) (lf 119858981978166) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 125908377182403) (lf 1117002666804314156) (lf 125908377182403) (lf 125908377182403)) (node (lf 15503777959) (lf 738671705165299720) (lf 15503777959) (lf 15503777959)) (node (lf 3359083) (lf 7305658338692754096160) (lf 3359083) (lf 3359083))) (node (node (lf 29139809902627) (lf 139653681234026) (lf 29139809902627) (lf 29139809902627)) (node (lf 8634058123378647646346) (lf 1008922871206674484) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 811059) (lf 972881979022753800) (lf 811059) (lf 811059)) (node (lf 15301640203) (lf 999890383050244134) (lf 15301640203) (lf 15301640203)))) (node (node (node (lf 73735) (lf 125351036928011) (lf 73735) (lf 73735)) (node (lf 16040583343) (lf 119852807585832) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151126) (lf 1035953265466703930) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326231) (lf 6051225691885624573972) (lf 3326231) (lf 3326231))) (node (node (lf 5436088337) (lf 15435874332) (lf 5436088337) (lf 5436088337)) (node (lf 11732412989545260630046) (lf 1144034160575987752) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510338129) (lf 9371954912317672259668) (lf 6510338129) (lf 6510338129)) (node (lf 3457353) (lf 6494001593950499291158) (lf 3457353) (lf 3457353))) (node (node (lf 1279039888305635348) (lf 112163608428616) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 47833655337027) (lf 1117012562409111596) (lf 47833655337027) (lf 47833655337027)) (node (lf 16711983305) (lf 792716001010696200) (lf 16711983305) (lf 16711983305)) (node (lf 3252619) (lf 7969741127546529169444) (lf 3252619) (lf 3252619))) (node (node (lf 56628540153895) (lf 112155286667292) (lf 56628540153895) (lf 56628540153895)) (node (lf 1695823) (lf 1026943867054456884) (lf 1695823) (lf 1695823)) (node (lf 8523800663) (lf 5903624713299868942348) (lf 8523800663) (lf 8523800663)) (node (lf 119856096296988) (lf 972874282441506864) (lf 119856096296988) (lf 119856096296988)))) (node (node (node (lf 614411) (lf 1117004865827602443) (lf 614411) (lf 614411)) (node (lf 12282388627) (lf 126450682724392) (lf 12282388627) (lf 12282388627)) (node (lf 136903762026697) (lf 8043735289215570313288) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260711) (lf 7969714097152671875092) (lf 3260711) (lf 3260711))) (node (node (lf 14161191059) (lf 15704342568) (lf 14161191059) (lf 14161191059)) (node (lf 12819243169) (lf 109955995041836) (lf 12819243169) (lf 12819243169)) (node (lf 15369789635) (lf 1117021358502264918) (lf 15369789635) (lf 15369789635)) (node (lf 3391829) (lf 891795194960723990) (lf 3391829) (lf 3391829))) (node (node (lf 12819112095) (lf 14227783764) (lf 12819112095) (lf 12819112095)) (node (lf 48933166964805) (lf 1008906378532012084) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857656139946) (lf 972865486348091400) (lf 130857656139946) (lf 130857656139946)) (node (lf 1105948) (lf 8781478931584518651940) (lf 1105948) (lf 1105948))) (node (node (lf 26940786663433) (lf 139646432870428) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040845519) (lf 8265042165009354391606) (lf 16040845519) (lf 16040845519)) (node (lf 136905708208312) (lf 7969669056758351577100) (lf 136905708208312) (lf 136905708208312)) (node (lf 109960223064104) (lf 1071957873766563896) (lf 109960223064104) (lf 109960223064104))))) (node (node (node (node (lf 1597573) (lf 116557561364524) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 1053952271081603100) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 8486529194683838267446) (lf 14698569923) (lf 14698569923)) (node (lf 3260675) (lf 6493992581253686394892) (lf 3260675) (lf 3260675))) (node (node (lf 647185) (lf 1026943869403299936) (lf 647185) (lf 647185)) (node (lf 105015642841255) (lf 109956934729768) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410617757850) (lf 8486511190180933402696) (lf 120410617757850) (lf 120410617757850)) (node (lf 3424565) (lf 7969786154746709934100) (lf 3424565) (lf 3424565))) (node (node (lf 14228299908) (lf 704564) (lf 14228299908) (lf 14228299908)) (node (lf 55530505150531) (lf 119852807700524) (lf 55530505150531) (lf 55530505150531)) (node (lf 13208400242012121219142) (lf 693631310173929480) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342687) (lf 8191120065332397817882) (lf 3342687) (lf 3342687))) (node (node (lf 2886000675) (lf 126458870415456) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 1035937872303685684) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203773485287) (lf 972874282441244680) (lf 140203773485287) (lf 140203773485287)) (node (lf 14227767307) (lf 828753596270444582) (lf 14227767307) (lf 14227767307)))) (node (node (node (lf 1409392645) (lf 136347495333899) (lf 1409392645) (lf 1409392645)) (node (lf 4228243495) (lf 1053965465221333020) (lf 4228243495) (lf 4228243495)) (node (lf 117112082825364) (lf 116554004594746) (lf 117112082825364) (lf 117112082825364)) (node (lf 3162383) (lf 7453313345080875483148) (lf 3162383) (lf 3162383))) (node (node (lf 1695903) (lf 1144050654123114616) (lf 1695903) (lf 1695903)) (node (lf 66524279136297) (lf 1035944469373550632) (lf 66524279136297) (lf 66524279136297)) (node (lf 140202833862815) (lf 9150639015030982262860) (lf 140202833862815) (lf 140202833862815)) (node (lf 3547567) (lf 972858889278717972) (lf 3547567) (lf 3547567))) (node (node (lf 85231410240267290920763402) (lf 136351656640566) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377215173) (lf 1008922871206674476) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805726941383) (lf 828743699054886920) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539307) (lf 7969786161343779700768) (lf 3539307) (lf 3539307))) (node (node (lf 55528894308389) (lf 100059182333980) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921869) (lf 1144030862041055284) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 999906875724562440) (lf 2023635) (lf 2023635)) (node (lf 15436177510) (lf 7453313361573549899818) (lf 15436177510) (lf 15436177510)))) (node (node (node (lf 1237127) (lf 139646432919563) (lf 1237127) (lf 1237127)) (node (lf 11215841098488869093392) (lf 128649974349864) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426882133) (lf 1117021358502264890) (lf 66526426882133) (lf 66526426882133)) (node (lf 3375389) (lf 6789095454835348815892) (lf 3375389) (lf 3375389))) (node (node (lf 11879587985) (lf 360488) (lf 11879587985) (lf 11879587985)) (node (lf 12819292319) (lf 1117015860944044072) (lf 12819292319) (lf 12819292319)) (node (lf 123710025179297) (lf 9372062998708729348180) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244363) (lf 7010528442413815775254) (lf 3244363) (lf 3244363))) (node (node (lf 2214846491) (lf 125357748158536) (lf 2214846491) (lf 2214846491)) (node (lf 56630687899719) (lf 1053965465221333036) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076604459) (lf 82468740972552) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473785) (lf 7969759141945038684196) (lf 3473785) (lf 3473785))) (node (node (lf 88859811120685952419553286) (lf 125351036813340) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449747535) (lf 1035953265466703924) (lf 7449747535) (lf 7449747535)) (node (lf 17114800375) (lf 6493920523659648335884) (lf 17114800375) (lf 17114800375)) (node (lf 136347495137291) (lf 8781505964177399201848) (lf 136347495137291) (lf 136347495137291)))) (node (node (node (lf 1663115) (lf 1008922874092453972) (lf 1663115) (lf 1663115)) (node (lf 1387137825643986964) (lf 900819985864507432) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136354476007636) (lf 8634031099575349706824) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162411) (lf 7231862348601457147924) (lf 3162411) (lf 3162411))) (node (node (lf 12013756563) (lf 12214255660) (lf 12013756563) (lf 12013756563)) (node (lf 12416589985) (lf 119852807651372) (lf 12416589985) (lf 12416589985)) (node (lf 15772442819) (lf 8634085152666482901082) (lf 15772442819) (lf 15772442819)) (node (lf 3539285) (lf 6051252716781923729434) (lf 3539285) (lf 3539285))) (node (node (lf 14966579355) (lf 126458065109076) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964745) (lf 109955995090996) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 828752495148040200) (lf 1957999) (lf 1957999)) (node (lf 1138728) (lf 891802891542118436) (lf 1138728) (lf 1138728))) (node (node (lf 31338833158153) (lf 954863182198259740) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750363153) (lf 9150485880549023481910) (lf 53331750363153) (lf 53331750363153)) (node (lf 140204310388959) (lf 6493947545257412608012) (lf 140204310388959) (lf 140204310388959)) (node (lf 9060401192) (lf 7969885257028256448574) (lf 9060401192) (lf 9060401192)))))))
set_option maxRecDepth 524288 in
private def p30237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x407a8aec18900cd456e03980e7029e04fa8acc4ff0065455e11586a10d1b1d2c346462f8c5e1d5c34a8264a1bf034486f4b8da1e62e32049c079012504be02f8175025d097e11a80d504bd45563748404a2a701248a8c07901b6024a8a7c5bd0af50dc60318370a29b05e426750cfa19e08428a5c5f5090545262c8860c8d771c7435d4679851219e2370c6bd0dc119663b18658a28f039409251438342447e12a902980c2450a58fc17501851a0634082148c8b01f481440a78c8a029a58dcb1f07322c6a328c6250119190e02b80a700ae190c3ab8651223e04928a2c37d0805450e29881e6a28301d487150b78d9218aa31fc0a7216e18fa310c05700ee1884894513f8a3e44f63a78730a1f743ec0c7512186124482861d0c3014d427611c909c8dbb1d9436e513b80fa091406143b580fe0ed289cc057014e18fc3b1862b00d6001488c44b389ae12ca89bc13b0ef5432605390c9024d1b36053863f0c861d8c3ab862b0d9a01a40038360877301fc1dc513580c2091c061513387061002897c16900e644ba898c28b0cf144be076828b21c5449e89383b8a25b00dc0464647814e191c38e87470b1544a61ec8057061244a2895c05722530df41b15125a24a029a893c0250185428e85180a6a24b190c872806a8c931924053512380ae049a890c55f0741447e14181e4a23b4394376461d80ae187288dc63f014d446684f81dc8e9f1d9c3a785baa22f13442035115809a0452889c05703e600ec0335111819e07dc1198678a1a3136420350af8bfa162a33cc05721a21c7433c81db001e001485750d180ae18cc32a90d0a187430c0ef46b98e8a1ae233bc0a70cee063a887c69104c942d600a80a7216a186a343c71d0d0d44360b1864b89b2192a885c05f030604c2362c7570d891b4e35e86d2a213420487546258c4a029a815c1a30389190632080a68c970f740538407205618fa086c03900ae033c0a780690c9604320c4d0e7031142fe0d090bea20f01340d081c4a20b015c063808900d2440e872863a841f0b2c10751018c2a329287fc411094a1232848c061212143f603a820e8d3b1d9c34e46af8ece1aba87dd0cb0cd143e616990e0a1ef1bcc35e863ca1ab01e406e90d4a1eb24a4879c98102162362878c24703c919f63a5867ca123091c848470f8ece1c3a877c647014d1bde3b386f6a1db09bc13e50eb84de09ea325c64b0eca18b2870c26f21c11a0605390b50d0119fe3b1867ea1d3067c28e81e08ceb1d5c33a50e78cd243963ab862ea1bf016c0fb90dea1c7016405390c90255438613d9077059d1ab63b486aca19f1a048678260a1bf00e4033469d8d3a09ea31cc7650c71437628490a58b76429439150d58092024a863c7650d01430e86386748ce3016c86a46258c7e1d8c31b46218da6029c31286488c3319c433c86190c4218ac36890c2a1b7190c053461d814e18fc32186190c3a18ac36690c3a18601aa86cc7570d99435e1f784cea1ab067c0ee50d381da4312868c06700060492867c7650d25433686480a6a18b431405350cb8eae1942864c651218f1d5c32150c58c8a410409246978c421a5a861c00706c5425e03c90968c9f1d8c32750c180b200ec067909980ce029c84c862aa17f094c030829503c919763a2865ca17b070457250aba15619c285dc167024942e63b186708cb71d9432d50b78c321ba420146c98ec61b2285ac7650c8142ce332818aa147428c32350b1814e19de84c8664829301ec0a446538ca61d1433b50af824a019c856c64f21571d8c31550a98cce429e3b2864aa14b1da43a641cf80fa073a81cc07f2071428e0ed90a18c4219e239cc7670e71427e33c80a70c42191a0e7c24f0435071e0e3801d039d053603d814ca13b067c0ed414d81f2053284dc0a70d2242663b1863ea12f011c04950958c22298a849c06104a642460d081e4a11f007c01881c4a11b07d4290508b80f60532844c3f3099d421e2cb8608a10b0ce421c5077a0ee1ab2841c1ab035a1722840c75b20ff1d9c34e507d8bb20d7c22a507b8bc60b142fb5079834e00ca353c7690d4d41de3b4869a8ea31034215470d8ea216ea37cc75d0df1197e38687690cbd41d62ef8608a0e7177c2cd86088c5318a4386848aa0e3123416787158e2a1c8435a506f8852122c37a906d8ed21c32835c13b05a1189e22a83990e0a122c3138710a0d31234833c5bb0e221d743a8506588aa1bd4380c7690e01418e82e85c8a0c3198434fc75d0d3d417e134826701854176016802f0a05416e1278216a0b3093410c505786820f2a360c32b002a1b043b18616a0ab0eb41e5505388ba41462058428a09f006c017834aa09b068c10b504b81ea0452264c3130991412603f83ed06260ee2823c115005a072a822c2610ce21d8c3485043816202fc0cb50418e8a194a81fc36b207b14a429985c8834f06940d385c8a077018c1f68368a0730fbc1dc50378bbe131281ac3f7018540ce0bc84c6a0630f64202502f82ea065a38cc7630e3140b62ef85f6a0571d8c37444c980fe0fb41d844c5899202fc262502984a2086a813c1a9042d159e1cc85668e4b1d9c392502587321242811c543203d051e0808146a043106c20e8032a03f06a412681eca03b129480dc4110915405e23083fb202d406680c8bf308da302a80cc46308ca2fda80bc35f0711) (ReplayFast.packedGroup 6 0xafc3e647f185821fc23f5c2bd057e1faa926c03700d2440c3a2524b8c22214a703c155029e381a924c5910b59398673081551c05491e0a781511bc549160a98e1aa48709340d481e6a48342b4092523f848e48da557cabd155e0c8c54e523d8b5e16d422a523b835e06c42e4523980ea08c487752378342079a91ac4df099948ce02d819b0c2d466e185919aa46301dc1f18720a45f08fc0b890daa45b157410c522b81be05dc061522981be489e0bc80c2a44b0fd41b75223848a4132910cf41243f3f2417b8fdaa43b13b4286521b877e0ef46f251b5a36a0d8290cc0db1bd5485e01b83bf011548562af8588a42701f412780c2a42303940768dd4a41f186c31650c980b24322906c0510065482e2f485c8a41308c40ce821f0421481e0bd80f9026d47ce1f691f2a19b05848668128a40b037404a4edd9f420a1c76e520389d61422900c40b08b610aa8ffc72f0e4547f627590dc823f03cc0a24119823e006c08c51fb867211028fcc419210947de20c8438a3eb094482651f386260daa8f8c1b9045547be28383538e4e1cea1a4c349003e0d4a8f6c6a504f547ae20c843aa3d316dc28351e7883210fa8f2c7370d11478e1a08516a3c313d42ba51df883212628eec17d0289476e2ce80c2a3b30bc427251d78216056a8eac68f0455474e127904ca3a309bc16851cf834608628e6c07700ea472e2768568a39301e406d80c2a38f006c0e251c586160e341b4513da27a14828e1c04b012947061da83b9061a0f528dfc04d039546f61b190b700d546ee0b98146a37313ec2ba51b7807a0de41b191b5a16e01a28d9c0f9025d46c60bd91af81f205120a3c495028d46b60b6828b024946ae28a834d06a20e4c21d51a982e605128d3c0cd00860f0c04651a5828a05240808498a2b301cc02d823f02d2428a280c50122b114fe01780f501ee0dc429cc5390a7e17228d1c5f9099d0c5e18b83150b911a0603a823b05961a02855d0ab03b9468638687110915467e2cd8606a33b066c88990ab03b53fce1f983709fcf0f7c1ed8ff31fce14bc8cdc38f06d546661ee8720a32f009c09b519580be06040614741809a1d048c9c02d0229464601b8383078601a48c7d103011546361c38069231718d43798406a313168430351878786100a8c2c5910af12c7e02f8b1ea06b061481a518389b610028c0c30506c145fe2c980c2a2fb19ec35e8586a06b095c81a517b87e60dba8bcc4f50af545de0788130a2eb0fcc1b4517384de0b328b8c3c3011545be01881caa2db0e3c1b4461fa082187a8b5c553038d45a61858368a2cf00c41a651658e42192431586d300d6001c1b0516388a204aa859c7212165458635b85baa2bf1c742c451558a320dc20e6c1a70399451e872806aa28b0fd4185836aa20b03441c39104a267188c34d512f8e424552896c30506c544ae185838f069d448e3748400a24314541a747078e0e1d3288dc297219f060409a4189831201a2188c075043e067486742b5856a18ca187c311061e172288cc16b0e41444603390ad217544161ef8402a1d31a9c34d42b58d2e0982156c2ad0b820ad2321c0610c8542be1f590aea19f08c4867465180e21942868c05b2231430e02d90c2a07f018c81f50c181b24512310c3e10c41186602e8618a08f0584860420f80ea083a3b4c0d322651d9e1ee90d08ecb01dc8904763847e44ba3aec05d21d10436073810c8eaf01c48824755809a411a3a9c161228d1d2e0b091228e930584888474787b644aa3a2c07122591d0602681c480d7015c035406780ae019a034c05700d101b602b806c827f01cc09f41db80b6076a046c0710119084603a8210828301cc0a0414380e6050a1b1c05d06c502260388088873b01dc1ce436180ba0d821b3c05d06cd0d9602e836483c3016c0f041dd80b607720efc05b03bd04ae02c812a824f0164093412980b204a2092c05902490e6e03b839a873f01dc1cf408b80e2022a047c071011d085603a8214874301dc1d0421380ea084a386c75d0e191cce3ae87328e0b1d7438247278eba1c9a371c7670dc51a2e3b3868a8cdf1d5c337464d8eae1932390c7632235185e3b186168db71d8c3a046bf8ec61b6a35bc6bf0d6d1a9635f86a48d1f1afc34747078e421c1a37ec7210df91b6639086d88cc71c84331473d8e961cf239ac74b0e691b963a586e48daf1d2c36b47298e961ca2311c7690c451cde3b487368e5f1da439746bd8d7a1d2238fc6bd0e3d1bce35e86f28d8f1af4363471d8e3a1d1a38dc7450e351c2e3a2870a8d571d14355466b8e8a19aa30dc7650c351b0e3b286c28b771d542dd474d8ea616ea311c74d0b75005631180148c3f187c00a461b8c36005230bc61700294576067805722b90b5e165816904760b5a84ec05b213942ee07680592175456e0af915aa1e30184878505980fa416282dc07d20b5413603e904c876301fc1d8409980f20262811c0612045079603081e4876701fc1d943b780fe0eda0f6c06103d907a603081e883cf01840f341eb80c207aa10bc07d042d086603e8218843701f410d502780fa409a10ec07d04390dae031836a826b017c09a413780be04da04ac0790129025e03c80968267017c099413180be04c20a3c07b028d051603d8144829701ec0a5436d80c60db21b7c06306dd0da60318368a0770c4c81d501f80c2)) (q (ReplayFast.packedGroup 6 0x9c06147fb80c2079c01480c28cbf09cc09d906882b3123432f81588ff3165c3f5c5e50c0d1f8627685068fb716c42d9925a8fb3179c170860a8faf0c8c28347d582ee484a3e5c4f522f247d42ba47ad875a0f4a3cdc4ed23de158a3c6c4ed0e461cdc2b14785809602621e6cf8d1f3a157c7d2428789da082e284811da3da1cb2042d0ab00d5020e3c9878d010604743c2877b0f7e02148cb820b027601ec03c8e99010e39b43cd420b8f7e02148cb820b050e08343e087ad0bee11d41e647ad80fe01f48a743cd804e006408b87ad232e02d4059807f00f6384424e82eb09be20c2105c2d50f960b4c0428e710bbe082c2fb84df0c150a1e0429197016a02cc03e828705d638443d642879f1e3b7c1448fbc823b020c3c6811d0f7e20ac3f08e6d232e02d4059807f00f201f4014807b10f2021c1e6820d117a45e43ea889b02763a647008df303da0a1c27d8e030afa167c17547d5916a21e405a80b300f200ac00c8e8d1c22222c1a882eb117e0c9c16a8e44879b465c05a80b300f201f403d8e2d1bfa37d409d8287113638bc70882ea8107047403f807900fa020c41583cd1d1a226c73688790faa22f410683991c62021c3f047d5823a020c3df878d079a39b4746889b10561f8443c9197016a02cc03c807b010e04ec6f98e01050e38541758e02879b39b41e647d385a61f462f29086879b465c3df811d0f1a020c3e880850aaa204c43c888b105600ac00c8029116a0d440e4832703760f323e8c879111622a405a802b003200a4436834b03ca0fec1908fab1dea0a247f243cd9eda3b4c1448f5286af06ec287408381061e9a105c027003204544184083816e02cc04184c70f1a1efc8cb808504161eb425287b2841701ec10591370f59082e7918ecb05123c6a042c0b500520792041c78d0f7e465c05b80b300fe01ec74687d70bee127426685f9010a1f6c2fb808500fe01e4015801900fa15641a580830faa21fc4378869010e0fec7198e49041a0c8c4414083810a020c3d9408580fe01e404283930799021603f8079005600642a9834f07a5020e0158019069601f4014808310c6154c3ec887303921fec10687d2810702dc03c806f0056006403e802900f60da41a580830fa2021c2a9886b03921fe419381bb1c45020e19083fb1e4a3bd47e190071c92059c07680590412082c1ab835b010a020c85a47db816e02d401580190052207c40d85530a9a1564412835103ca1f9c413837110320c9c0eb835f1f511f5e05b80b300fe01ec2df85df099a12823e9c32503763d723e7c55908f904763c28615023a1f3c42587d3108e384492547d3827601e403e807b0c22214c70a8851041a37f40438e6d108504763df87850c2a04743e98e8d0fae184403c807b1cda1f640438e6f0fd638023ecc8751c2a21ea3ebc07d00f6083440087d7057a3c7473688708faf39b441a411da32e1efc3c28615004e006403e87d70c221f6c3ec88af1c2a2294106811d1076042c15e8e948fb318443df91970fb21f2e70887ca8fb31844736887d113a21ec09d87d890fb385443e87d911320834400487d80fa01ec438925310ea083478e47d9816a01e4014807b010e1f623edc611016a01e4014807b10fe22347368e1110de21f4043813b0fb3079474c47d78f7e1f4e3ec86110fc639b470887d30fae3efc70a87da9f7f01fc03e820d0732493c7df5253857e1fea400c07f00f201f40438e311c5a0e6415f88009d3338046f982891bf539be09d88991c2a2272443c74d0dfa10a2441c88722f2220a6ffce6f1cbe05446f048319bfe20c41658e989e3311cc21c4f178a123c4639486a09d9309b413e4ec78e3a43ba762ce6902a2376274cc07900f63b1441848718fa604ec43847bf8f7e0b1a736c07f00f20f4272dc1bb1cc1393e1068dfe9c2301fc03d84b9093937fe03e8e5b1bfe05440a98e6c9bff396c03c807d1bba053c7084d6b80f201f403d813b010e3c446ff821f1bf9226644c87da9acf13b410685649a830e6424547bf816a00a40f291971a82393c3bd878d1d1a009c00c811501520ae405987890f261dfc3d6813b0f4e1efc6b38e991ad611d40cb92528f7f1dfc00c802900f63b246a881d703e61efc763854b03953a6615c80b7016600ac03d8d671ad63c64929844708920bd478d8f17099e0dc429790749ad70a2c0f990e09acf01e403d8d671a3e0a2c0aa8d6b05ea3592727c77b1a823a340138019022a02d401481e50572465c3c68e4f0f253a3603f807b24a935067468d410f193a363bd878902161e826a0c7a10ef61e4c0138019022a02d401481e50572465c6a08e4f84e601ec3c487ad04fa04ec34d8e4f1cb21ab414582ce9a83009c00c8115016a00a40f280b300fe01ec24e925d09720bac3bf87cb05aa3a344188d4103ee0bfc74c525d84e60ae43d9878904fa1a8c37e92010f4d496e215925984fa495e35286fe9e2301e403e807b1bf23c3c1108f10a4ab106424f4ec5a4a60a2c7278ec502aa37ca8cbc0b3232d149e29385c8a4a701e403d8f011cb205546fd5251841a0b442b292478e7a1aca783c7290a0d3c0e0dd92029cb701e403e807b1bfa3c0c0aa8e5a9ce3227416a88469cc313b428448998276226270ac07f00fa4612418c07900f61fc670a8e608fd71fac3f888309c2b491c73881531c2939867308f06a49f) (ReplayFast.packedGroup 6 0x3ae41c38eb6a26f0dfc1be8ebe9f1f018c7c78d44a2670be47b1c0631ec642ae855837f22430df47fa50ab9fd6428e1c38fe8a10f017c6bb8dcb1ac21364228888ea0d3067c868501385023f86788850e8ce308e43384fc383e646727dec25b03ee3c727b1c0631b4e36b41bd8daa86bb08cc0cd822506b91946055801701250d76328808d06ba18ec7a4c67503b922360f7888c9e8f15c410c4f439e860df47a04f099e8e0df47a44efb886e194a1adcd2106b53b0e83f8ec89d5b018c0308fb11df63eba22acf81070e3dfa209cf630f5d0d6e1ad80631a8a3adc1c3838301a6350c1b98d4d00c6351475c8ea30bea018474787c309021dac02a83410f461ed42e885f10eb61d643928701247a11542858413082a00ec0cd920f222535360318d451a8601847478373004a005c1a685151d0207cc3be435b9a9a3d8c1ad8eac9d8307dc4014ead86f20df47598ead1d0622be28a88ae9d5b018474881f310050d6e6a6837f06fa3d8c7608ea51d7e17d426f8e75019e0184748805f1ca601543d1876b0f860d6c7de8241047e3b0c7848eac9f7f15247194f938a2a34da6a6cd4d1ec60dcc7c987ed1ac6120c6a54f9380be34c405d80551f2634d46a48d4307b6035c6a78fbd00e201dc0398d1d1a8e34cc24b886a9a9f018469c82410466353c2d58d3c9f7b0584053866b02c2063a7d9c5f10c461d627c9c4df1f1f352c1bd8d48913f0c7427485110a0e227a7b1c4d110151b3e36790d92082436c00481269ebb08fc8984f558a2a46fa7a9c7c30c221f1a784c6110c0a1f1a763d07f05013a667f48e2f86f23f92702c025002e44826e3c515039136fe6df8f0902a6385a6dfc155029e38126d4c64f024935963b6872091730eb42ba480b8fda189630a87c287f30dd41be87ed017602e41fc8dbf0c4a131c20c8d21087d18961ba837d06f636f41b9848487f30dcc3f68625090a0fe21ffc0b90042422a1fcc025002e0dcc312834f0a2a15241be837b07f20ffc3f68dc71b0a38bc0308d93101635943028ec70c2a22e26b2c0611b26066c02f8d6100aa36dc304816d051608fc2d58d9f03de1db4851462586f602ec05c86251b8e131c8f58d218042005c08a480b80c2364c02f8d610bce17fc2f286031d8e202c6db4625886e18941be87ed0fbb02e40558021002e0bec04981450fba347e68f8d351a3a05446994d1f9a3e34840a98d649a3f05540a78d1e8fbb18543ee47718382143a312c37506fa0fe41fd83ff017202ac030805f00aa008400b8d8b1ab2369421b8d3f0ee23a6404981451a5635a401f81530116059c312477180e201dc3b88d2b079236a2792c76b21913a6612082331b6216ac6cc4e719b36369a381c7250e051fde009800523791fb63fb85f50fee018c030801700461fb423b854d0aa61df471987b50f0e072c0df8f6f1eaa07e46c04dc1807a01a419686c30c59365627585068fdb1fb46ca4d9b86fa0e0c7f047ed8fda15643be806300c2009400b879506fa0e0c2a9834f1f5207e47f04d958ab21e540318061004a005c3ce854d0aa61df43dd834f0f6a0c946d28db91b1a07d428e8d9b0b5637026a1c0631a860df41c18eb09a87018c6a283751a85213e379840290170a2c42747f790161e5483d8d950aae15443fb8e709b9f15643ca480b9b2a1fb403080170046371c74c8e2f1016364c3be8553039636140f78d9f05e616ac83a480ba0f6018c030837d10163ec26e3c0631b9e0df48094d95a0f6358c6ca8dc69d9f11247674f23860a46da78ec06300c2363c78dcf5503fa3e4a77dc06300c20dec1c38d8e9ddb44cc13d4edf84fa3c442834ed383de07cc6cf4ecb823a480a763c0631ba214746e24e2f817602e426647ed9c5e1fb46e385531ce31e1c3be8061002e008c0e587b5037e3d5a724c26d037e13ac90185db2149371e031806100be005c0118d630aae072c3d1877d0f0e1ed40df8ecf08923d526cac5510fed358e3d7879508c21e8a422c6c306551fb63f682c5101715343fbc77d1c921e2a3f6ce2f00c6018402f8e990fda373c6d78d631b2a371c1448449108a178c2fb47ed9c5e17dc7178e991d8e17842f185591d961ffc3fb87ed10160d7c7384ecb80c207e47db4ec780be018c0308ff91fda3bb47d184490bee17842f18893108a075c3ff4e99817602e42fb85df0999194e0108017022d04ae0f0865302553a5605c80ab032d39c6031806100be3fb477d82891f6538be7178e6f8f5e184c3e34e2f8bea38ba724c1d70f75391692b90ec9c5f37d42a98e2e9c671eec3ca835f0f4538be6d580611f3e005c011877d03e607247b84e0383ee07cc7b14dfd83ee1df26fac8a51be71e2c45fc77d05761e1a45ac0631b4e07dc7e448af802e008c0e548a98bb21c1c83e48a580c2017c17082ac913318c4367837d06c2001c034488d84664342445c61903b9220e0cd887f8482077243ec40110eb451c3764873803e00940158031204210f2438c3f506d521be29b923690db02c405786050b5121ae1e48869861a0ec2431c5e70c11214e84181e490a312240a1484b80b205bc877484786361722421c01d022920ee24b84c8906b08e40f04831a2fa0772415cec70b0d209e1a3804d0a2d20960ca84e48e271cf4389481fa3820f4240dc7370d35206635287610be1204e49288d5021625f2400c05f0262))) (q (q (ReplayFast.packedGroup 6 0x1f0a05dc35b00aa0d7405d810506e6018c03085ed1c66120421f85bf0b86151c30885970f8d0d6e02a80250bea1f0c22c835d0f46114c2f8875b0e4a1df418e835b0f6a0d5c3c0476b8a920d3a3a9c40d0851189631287ae8cef066c4464651a0ae1202209c49721150ffe0e28516851b43f4343923880ab0a341ae805506fa0dfc01284e707fe0bfc7eb43ff80c237f47da43f982aa053c704428d86ba202c209405586ba015422487a280ab01546bb8dcb1006139c3d741d389a2063a02ac2fb004b009405d805f1ab203946d5835d07b6074c0b78451051a366417e8054851b017c6ac80611b1608cc06c8f2483a70154012835d1b560dd46d28f6308b201846c5806300be36bc26f83f90fda229c0e98849055a184445586050c0636c4159851d0b8a151c45141d38fda229c6d7805f1ab201846c5806305160a346d186110be222ac3ad86050c061c946d8851d1146227c2a34055804a36ac1ae83db0176017c6ac80551ae61dac0b080d710060ffc86587530cee01846c581d30ef90ffe02f8d5902c201846c58055004219a486d818b047e053c4358da2804b0094032877c804b0d741be806300c2009474c8f9f222622bc7b840258c5a0ffc32880bb06ba0df402f8ee901ca0dcc8538639007202e40128021002e350c1a58d5b084a390469088b49a8702e401083bb079239040458153116b0514790465181760d741be805f1dd203940308f9f0c5600e41b98025002e3fc403b830924663dc428a834d0ca20f42405c4510f451dbe0b78451024d0ffe1ae837906fa3f921aec06306ba350c1ff8d9b1fd10ffe0318d4306ba01847cd801700463fa406983ff0c56444c6e38f6e87ff350c1ae80bb00be018c77380e507fe357c7f480d31016137c7f6816f07ba1dbc16981872442018c0308f9b00aa07dc1198d6490170d746a180630176017c7738fe901a601847cd805510163fb40b783dd1ac23f2445a823321be35943154d619a860d7405d805f00c63b9c07283ff1fd2034c4058fed02de0f7417b876f80be018c77380611f3601541568fdb047e0a2c3b790c49017350c03183ff00be3b9c0308f9b0946202c6b08d6305a60a2c15688489ac7018c90f4d6186ba018c6a184a3101601847608f9a9abf0d740318d432155356e05580170129350e17d83ff80c60ffc7a08d4305f23cf26a1c0bb00c60ffc1ae80b90042350c32881451b7d350e031805f1d9a03940308f3721be18b485386390072043c2128f4b00c603441b980ab004a005c1c18f0906960eec04580931c2d22d60318061116a3e6a401c4d11a850ffe05d80630156005c40184e509ce356c3bb83ff012636fa1ffc06307fe194425c8e3d0bea3d4a6adc0bb02aa1dda401cd5f111e0d7405d84551ac2350c40182f91ab5358601c806300c2017c7d78ef71e4e3dfc0b0814f03e645726afc0631fd2350c3d74d5b9f7a018c78e8d4f83e63d926a6c0cf031d350e26c880a9a6b0554064808a9a5b0bec2734d21807e054c087488f817200840a2435d86ba018c17d8da686bb02ec0318da706ba13446ba8dc301ae018c02f8d5d02c203940308d8f1a42062c33490cb235a223a690c06302aa1944696488f85da36ca1aec06306ba369a3bac5c3087d0d7603183731ac6452c6e240bb86ba02ec690877490d747746b447dd80be356c1ba8d5e8eeb350c6a44455802e008c0e2435d88aa0e0c1ae80631a423ada38cc28b0e91194e112808c88ab02ec1ae80631a423ac21aec37d06f202ec6908eb281770dcc012801701760d343ba835b86e63efa05dc4551df602ec3ba835b00be0d742288e5286bb02ec1ad877507ce194c030805f1a92394c748816f06ba37ac1e48ebd05f23a7403b8055228d0d761dd835d05f23a721aec0c7006e01847488055002e008c0fb835d1b8e3a0a05dc77506fa194c1ad805f1a6211441dd83e70fba353c02f8d3102de02ec02a82fb1a6a035c20286e90e3248c439084b11a8e01c4243886b1a391f7622a86530eea0df42fa87dc8eeb194c1ad80630eea3adc44784d109b23a54739488f80c635146b0805f1ca205bc1ee80d300c23a3c1b98055004a005c6a6888f21b6192433a86f31c0a0d341dd84049c0b145474081f30336411c0ed8e7305160bd47554d4d86e63534031805f1ca235146b0816f01a6018474784a300aa0eec7568de707923ad424c9231083218ac70291131d013ab6031805f1ca235146b0816f07ba034c02a8071225d3a6e1e480949ac301840318e8f0466090474d85ab1d75223e05d806300e201dc6f3886b1d691dd677d84548ee71bfc35282808ca711540318653086e34fc751837d1d49194e22a86531df63a92329c77306fa194c69f44b58cae1c7c25a477388aa018c77d8ea288ab0d6c251806100be008c8998f631f1e11543ba83e7111e367c6e58d611b260364119837508a236f43b98f5510963614850819b03de076c1458db709c20bd4843488f89460dcc2708d628eeb018c251805f1b8637146ae84d3088e1384447445580c6017c77e8ead08aa0e1c77b8fd1088e44da22ac0631d5a128c02f8023201e3f4c77c838307ba07dc11990091eaa11542708e951e9a13643ba90469dfb018402f837f06fa3ed477e8fd707ce01540b784510ee6451e06881f704661c84864862b0006019a89bc1f70ffd3e3e0318f8f226e) (ReplayFast.packedGroup 6 0xf2a96cc4af16914b5e251860ca583118c2348b3aa513128c944469f8e4e1a7c140827b020a16dc960843ea5ab128c1cb848aa5a7096c11352d1a14a480a967d0f708010a36118828ca59b1d642f84eed84da0af477652cb88be2622964d257085947be0e091ee8e0b1044382521d9e224872963c327258d1c16382848ca58f0c94634420b8bbe17dc15c820a8c5318a4391512780fe449a962c325110d295e0df8a56a58709b42ee870c8db31b6439551efa3de2c22960c31d0a194afe25384a9130d4af62768564a57708ac73092b98d1e1cb295bc1bb11c14ad60e08286a567075c29052b189820e9424e47058e0a115a957c3ef098d211e1f8884707714ab63898562a55700c421152a9838246f2953c31706e14a9619387531f1f3e3c2874d039a06184492f500b8642403480583bf1c954a8e023811aa5234a444ac5293a5262572950c0b109994a7e2bf84a323394a7606082512537131c30652998bca182294bc3ef07694a561cb831d07954a4e22e8988a52311844bb521f84da06e490f528f8946158c2bf919ca51b0fbc1d9528b8642414a944c57f0c0d4a1e00e80310695482e279920a9d77081c040822a9813174c2e78c0899af335c2368c8297b709b42e9828e977b3aec5d08bdb08ce2ef275dd2871d7611b45ca5287973611ac5db4ef587de1332675c0250f29330e6618ef524ea260a661ccc3250e33aa661ccc319aa119463c528788be11ac643528592ce18444b24ceb9946117467552838b9a174c2e78c22a50304c4156527f88c62e5a93ec3ef07e2467293dc5d30ba22dd293cc92308c6247a93bc3f7206549d6231846d12b549ce4ae8465131149c605884c6a4df030426350a9821e42a40c5526d857a24e2869c05921a53efe20485b91f7e10fa935c1b904f549a60d381c4a4cf0c341db47058e0a1c4208ec5b302394996345875aa4c7118c2368c8aa2fb07048be52618b6e09fa92fcd010c26342292ec02f003e045292dc4fd0b9149660df8a5ca4ab0af41608a8494af070452b5253817e422a927c04f0699492e20c8051009a10fa7b6c5f51ed949166678b3f1e062aea78ecf1d043148d62088b3aa46715fc917c25b0b5948ae2058ce2a44307942a34f1d89f23c7290fc2bb04f5430676690c0a32f0c9c8cb86fb0851483e15e8ecaa3eb496421750cda19a1caa8f7c1bf14c547b62f182c5055d47561938506a37f09b42ed8622a37b09b413d51b79e220a028d5c46b08d228628cec5df0c0d465e39487e0a323012404c48478632211a8bec1bf14b145c62a68559194d0ffe018801f07fd0f1604383c49d9b18547664a438c2a290a8a7c6a504fd452e1f880c29ac335848e543ff86360c341ff51378a2e15541a5513380920252874c28f21d23b2287ecf1104fd437e2dc842ca19b1bf42174edb9db6184c30a8cdea1832f9c3098bdaa16b3cdc1d950ab837e480a843c5e70c1541de193905099d3117c674505988da119467450278672045421f4fed8e2a0b427edc02f003e046a7e8c01f03953f26016908a9f7f041413e4fbd86360ee27c7c6fd0e553d8e38984909eab17942a3414d82f605327a6c75b20fe1bdc13e85b908553d2e08588dc9d8f3b1c3ad4f418bbe467a79ec0d90c7d3cde1f885ac9e4f0b0447b4f25a3a23c8683b90ea9e3b068c28b4f1b864a414a19ec33d07a93c3615e8ec89e1301648664efd8216234a77dc6b705a13be615e82c111c51dce3b9842e9def177c3054ef588ce11a422d8c8c9dd3119c22d895a9dcf118c4bb4ee38c2a24aa76dccd50c22335a521c61114853b363088bdc9d8318444964ebb88ce11a45d0487d81a621f275bc05123551a060b486808223011408848a381a6228a44cc0d3113119e60fc86789d6b03641324eb380b648ba29fc3f50a7d3ac61ef90c08c43034c31046538082194a701c1f91c0537d615c8df490a305ac4284ead819a45c2755c24924553a760bc92349d3303348c8420f8476083a3b3c0d70ecd1d961f087648ebb08f43ae4757806e1d5a690c1ab1a413a56028888c90930f6442444cb82fe132a748c17f082538ce06e835a9a6b00fc69a4e1782ea04c23a2c0c70e89114e2958452828f05fc0a34e09849a409a702c3b507661064186843e9bfb14744454daf80e601d48e84da3815e02c410c8031076535de1f991c49aeb07041154d6588e613826b1c1a103c935868ea873e9abf177c23a85f69ab715fc6acc2e110c5353e16988629a87091c0f54111884e0442366c6cd000200348da4d21852607a268cc1a103d12a6e068888a916b171c15948afa15a01a212fc21f04bd222e3fb888a906b067c41a43f987f2491478648ab8bb217442eb8d18914f0c9c1928a9a91470e1c26d8406913f066c11f81da911b14540d181c890ff106424d486b82fe047a424c307077a0e6a405c52f10e1200e0d490588fdb3c6c0fb8d4e89970fbc24b84ca8fbb13fc1d585748f031e043ee89d1037e277a3eec1b9037627ca3c0c9bb139207044de44538b7a170c841835d848e079a1adc04b012502ee03980ed02ce42d202ac51d10fd009602a835b00be0d7405d8025115e354a012c05f00aa0d6c01282f91aae01846aa81ef0ef90d6e02a835d00be0df4012835b05f23b8a1adc05500be0d741be80611bfa3b6a05dc05f0fba0de41be8ef480ab015401280bb0bea)) (q (ReplayFast.packedGroup 6 0x32403891b122164f34016801b005e038c0af818d0cce199432d86390e4204fc104808f01120eec0208f930699082611782091a7519b606487f1030e139c23988cb09ca35dc6a2835f1a920f6c2688161031a19b437988d7080a1dec3bb8d4909ca0eec1df8d47061a0fbc94688690b1e12ec9b853d787de21a29ead23b20b54f4e271814708754f4629585c8a7930d340178114a71300dc03450e7a1ce063a72fc5d30ba22fca3f8c18709ce11cc23a84370fe205540c384e709ca35dc0a8808112ca4f340bf8149092e0f444b98e5d810e2442699c37d1ca11fc60aa818709ce10dc23a847309ca35dc0a884d10c2239747318e651a664f343f883db006e246448182c1010e21f272ec081030e05fc0a4935f092e0f449e447f182aa0544064808100e2061c7318e651cbe01741ed82f905da39743f8823502c6029c35c938905b54f3e0a293c780364f1a9e6ce631cca0df469942cf84e60b3a69dc2171a754f2e0bf8144a137060c09a4eb5846e426c75a53c99226021c4ba53c581ca4f129e3c02f06994f160b08155007e42a287dc16121f6049287ed0fd0ee14f0e1188264a783356404146c78d8e18f29dfca03138e075c51e53bd835209340f253bb87da0c4c1b853b988a648fc28b518386f6460a9dbc30d25194ed61f5858c8c3f0a449d380590c3d4ece25c849aa76303c409953af84aa07aa9d6c4b709c14eae0858ec8823b16bc08e42b581a20ad403553a987b2100a9d3c28f052205b409353a587de0ec297dd2fb12214e8e79b85930ae94e862c98576a73f0b7c180471580a23d7a246c71509192a6e1198a9aa73b0364201512580ae44929cdd08303d14e6629b919aa6ab00e4073814f019e05049aa80689a4334841b892a700620a6c0f4539787c20c241b0539581ce057c0a041b18436085c0d88574a72703e4748516382de458a7eec4f50aed39be2c885769beb075c29246d58dee1b52312ce6f1bea18926e7c28b1fb918963128025804a373a9c8d0ed24ae480222bc0d100d51056072841508ad4e3e0ec8520a71b15c41d9538b827643fa0c4c0cf0311439e8738068a7130a0c16353878b8a16f4159538584de188a9c1d1ff0a454e061c9843ea6ff16448f0537d8eea145a9bdc54326253ad611b8eb48ca7032c32951b581e2385a857c243215d431602c90c49fcf0f647f346cf80b21b3a44cc383007a01a23a5c89906fa41043a58011000646d29bcc81921d94dde0278117a09e045a2d3c5e50b4e18229bac411027612329b9c10b21d94dc682f85aca6df013c1a5536d897e13929b5c19526c1476e2cd91daa6d316743065367874a12629b2c4bd233d4d8e1259228a6c30b9417180c2a6bf12e4272535d8aee38242a343d380f201fc1e9535b80f601fc24f4cdf99f632dc22e8cdea6b308348b953578b8a16f415853558cb618b2978c5cd25e14d362a085c8a603106420e908a8237013c08d513789f244da455c8ab26014d062ca934d0b59089e106822690370834990881b0ac93f261af8cfa9f730cdc20d843e9eb7163c2bb4e2d9f723d6c1128e2c9f773f2410b4f5f80fe4d0271ace351f7638dc1118f669c6b3d7c10f82251c693d7e71382211ebd4d4e122821aa6a30ffc1dc534f87fe0eca9a6c245049615da7e3c245042d3dae10682cc9c733f1c71c82251ed53ab60218eaca697068c10e53498c224cea9a3c4f50b5615da9a2c17d21154d0e1068f24a38f00b48e35341861a00ca99fc30d1e6e0ec299dd33b125949b69368922a67b0edc27b830d0a2d44de00e8031226d4cee16088faa673037498b533786320ec299ac2b3055e060409852e9815a4ba2978c8ab25e14cce24084e6a663094c0f34ef59dea127a98dc2570b513f3e1f9836a9e8b4c6c5b547499f4e3f3c6db8f450e923bc2997c2cb11c93d0e7a18d72a4574a3424f4cc9999248ac666532d8a3a2baa995caab15be0fec55a53298bd24c542e45327807201a2992c161219149d60dc8f249c07087498c91e09b3336646bf8e031ea149ce93a9272a64706e41015321837243aa98fc2b3263b03f42e44fc19f963dcc10f8fc097cb2e3c1068be4a637346c1068c60a63315ec2ca8216a62b09d498a53178b5a41f605780b10b512d665b08b59094a2d426ccd07d1b314c5613b8032a62709540f3514780b6451a95fcfa11ee607cc6d64c5d98be160462e507d83fa07bc6c54cd7882212bc83e446788ce4afc66b4d15988a43ac5df4467996e337c2338d14a57f11ac2348ca4a5234afc4ca84af13113ba67749290a623266c987c4a5132536667c88e031b314c3613c85c88d9b0174366530b8bc64c1a984c0f501ee1722983c277055d4c16137826d17d94c0e0bc91c88d03067c34053018b9e33d297fc41f07654bde4c0845f131d470697b898287470f448e083a320714bf62358976a5f7241422f8906998f331c235845f1915331e63f8465198d4be622e891ea5ef259422e8990a5eb3f8413d52f3857623e2978c5d519e54bbe185836ca5db13b42b14ac588162b12973c32725cd4bae0df8a52a5734ae411652e98162133a8cbc40b232d4b9e1928c70a5cb0c8c1ab5235864e48d2971c4bd0c1948d61928c66a04b103491a4cc9881a104466447138e26409292ad25512494b86231898aa5bf16e493552dd8ac6123e389848e823b047428452db8672) (ReplayFast.packedGroup 6 0x506e2288742a36705bc0b581651ba637548d98dd6a833193ca0c8283054a04a46e954198a62407aa0bc3df1bd550560c286050ae2127c26754138cf250461798de0a81f0df46f5540d82c608d4390540b828a37529e1c0750476436a91cc1ff03e6378414c8ddaa41b0c3c90642619bbe07f406c82372486098410f8ddc86230c442034743826e374a34cc0d300d5135e1be8d1c895750146ed81a101b21b6c37486bd0d321d0c86c871d07d201741be84070622146492192371bba094c91c8de302da374c25581e905323782255c20127850c461be83e90e8e44a41b284d71bd212ac1888deea8130fbc18c506980ea41a2a03cdeb280b3474a01c0d9048207dca00c37d1bf94ff61ed8dea8cef08cc8688677033e37648e98ddc810b00040058084a26344c46e944cb85e2378c0b4816d1baa4e4c6e9431187b6132c3a186db21b21ba41b1939d0606004c18283bb06223792265c15d046e03641ed85870b1615742fc93fd06c64364376939d080e0eec268928d099600bc6ea816902ce378c9ffcdd3054a04da9fec3032072125c6ea816902be378c1788dd6906317e42664311846e0f6c9eb928d092e124c2ae8dd51d6e05a40b38dd91bc6374c1888ddb0a3a07bc418431181b20a940978de11a3a080418893f9a77a377226bc3091bd20c146f28007001a0c0c11b80d907b6017432490ef0c7e1bcc35e86870776101c26b85870b12146428e8ddb27f237bc9eb84931d6e376490493fba48637729fcc0d9046e17f46f182531a3a48dc892852d83fa376226bc3bb061237a4181855d251a135c6f7412f8a5a375c09780f91baa05a4806c2f51bc514b60af92071ba9149e29685269bff0e3c4054dcba3b616b26decdcb1b7a0df48064dcb86ea0de46e54d3b9a7637fa9fbc4eb0a454fd630a8b60a7e739a44c253f1920a230c08588fca7df10446a34ebda7de3af41e08deaa7df0f0c1de8de890eb034c43a9214a30f0f6c8c3537b87ea4dec2a1803106e14fb61ed84db06f6101a56cc61515b14936063924ca7974ab420153a9877a48542af92ad8dd61b741ce475d85061d7290ac3bd2751463647088eb0216230287bc0d323193d2e87b84029dff08f490a4eeda1921b3c762c01106c139a67a5892c9caf03fc0a24e4f827641c2707c2bb11cd383613784ef027649426dfc4ed1a93174c77648098816117c21547cd8f9a1f9c727880887f30fe46a44809901e09c44044d6b88e6139a1e9c34107a5072e00c802903951f8e30887e29a8f0e64956848a878f021c1e34d279d8a395a44ece0d1dfe054c734487b816e02cc7468475098d21860a98e0e905b36fc6a342239a4e088c691821f1a51088e11082231af91f8e430889d10f620b46b587e29b2f01fc03e857a9af705440c54d279a4e35ec1128d9684f300c401782788eeb0d043ba91e2a4b7179492d441f805e107c24cc49f27961262138c07d00fe45e2083c271020e09f29f5d24308a615da9f4c61117454f9e26c8165031d4f9648a89330216231a9f1c2c111e54f8630a8922a7bf18545bb53dd8c2a23c29edc61112554f6624b9032a7a729cc5eb81bb160145be8b7834e8d5345f45ad81b915b116de2db827a8d3b1a7435450b783762bea4cfc61111b91ece3d9899e9cb342dc9cb489f847e396444f4507a14a141a9e6cc79021628629e2c0d311314d8e30989b8a62324ac0e089aaa523247c467810b12ed3d8e948931113493ad606c8eb48acf4b741cc85670b6a3d8a96ec39925b94ace137926b841a0b428b3c5db2565457613685db03ae0aec93585210e5e1a6a854c1bf057609b414348538a8e214c14f85c890a7094c42943198632124c1dc5081893e21ac24c4f7fa47608626c1cd8306fe3dfa832c01d22cd411602380989f270b843e847b392121f443fc81850b2e15244ce87b30f5e23c47c989a11ce64dc27c9c1bb1cc21c8c35682d31ab224e44a582731ed53d6e1a084389e0b0fdc9b14e778b3e4672739c3f707de46e2735c1d704e60a3a6aec05700b201746ae418d89b20632314c40d09da0c9c28383990c51399e02784389cc7414420590649a8310446a04e0189f63d6a69dce011a76054c7824e59844a032c8224e5381e603dc24d4e138b1e46e2700c1551a7537ee0aa814f1bf537f61f48dfc9aa34d843054d479a8e379a6a2cd451bb535266f68e6702a239da6a3ce7302a2398a6a2ce5902a239aa69dce13029e380258bcd3b16f206e458b4d3b837e06ec5794d33807601a2698c1eb03ce0a6c84147f1805a416a3bbc037011119b630889ac8ccf03b4093408f811e10dc0c34209a61204520c3c18709cd064691d821682270fbc24b8868811f03243f8808f007e109426893c5041219b40c388cf0322236c33486670c9a18e40878113011203a42738473119604fc460466d830e1344212847520f6138c9e9909b1aa2057c07390a88413109426880c9011e00fc0c387f1119e0644334866721ca193431c938900ce043c089808901d204fc46d847509cd04fe23285d1058217c4840926a811f061c3f884e708e611d4465808f030e13942738d77006e04fc0af8161279a46c46998e52827f061c2738459119e457446d85d1027e1d6c83f88c9118a0b04876413f8be20b04462408f8fe2061c273847311961394268808f1a6219b4467408f9a9235dc6a283db00ba)))) (q (q (q (ReplayFast.packedGroup 6 0x378c0b1875c88af07dc22b48af83fe37623e4c1d51bd23af41ec84008ebb0bfc6eb46cf819e01a21b2c3e900ba08f403a836502e218760b98de286cb0df40ea83e900ba08f403a80a70e421924820862b0da61b3c1b2851d1bb648fc6a18dd9050600ec035943b1ba61144762916286cb01d411e83e90d9e01740ea90ef21421924369837d00ca18741b28dd32876376c3ae81348d9f01740ea86490da60df403285190c3a0d946e98131026a00b400d827701fa48e490581c91bb105ce0ea82f71bae059485893e6825b1b3c1b040659a3a01946f581731bce02fc1c383831bda47146f240659bd607540b98de700ca376c09683df07ba0f646f88def1bd2060c0c2817f0626374c6f18dd50516347485d90410c6237fc0bdc8991bc904b668e8deb03aa01946ed812d00e600040048dd502f605f46e98de3115e46b2096c0651bb61f246f8812d046650da0aec6f3080104b63e48df11bd6075409680651bb6057489c81f7286d1f266f581d502e6379c0328ddb00b6057405f824121b6439444c8de505870c2c8b6425f9bbe07662d58df083ab034c68e412d9a3a097c0328ddb047e07640ea8de3058604b212fc51902e6379c05f825f2336379212fcdeb00ca376c02d815d007a226412f862b03ae193c390807300123754092817b1ba505ce6f580651bb6016c0ae81731ba606040bd818302ea378c6ea8def1bae08fc03980d71a3a0df432546ab86ea46020b9cdeb07b601946ed815d02e6375c06b86ab08a237bc0c2817f1bc63754908823f05161f22355cdeb02e6375c1ed80d709fb1d2c68e41739bd60f6c0328ddb02e605e40bb8d1d1baa37bc6f180d308a21d8a161d0ad00d9097e0328ddb00b6057484c80731baa05ec0be91311bc503460688d1c825b06040be84fd1ba502e67048ddc80cb347405c825f02ea375c0678057030637bc0c08de300ca0574033863121ca19ac355812d277a37749e182a387ba37aa096c25f02ea375c0c18def00ca0574141829911da3784161818f09521f6499d40b984be02f405c80b3007600f46ec8de50342079c0f285e9054604b490646438a6e079a12fcdd304be375c0bb8de302f237bc0b98dd5017a190c0f381e524b614641418df12176195438e90ae8c87375c0bb8de302e6375403281a9265e377212fcd1d00ca033c3218df124b606840d48dd91bba00ec033862b0c66193c34b904704be378a823c15d02fa513490881268c873474067806502ba505c32190470002000c01d90c51bb208dc11e8ddf24463772823c0650c86033c0ae904700ce0024920504780ae01940ae80cf0c86444484c8dd5048605f46f1412982fe182a076c3e91be101960ae80bd1a3a019491b924303d637648238ddd050648e40ff8df100ea08f46e98de1052a03b46f58dd72846034c0b992112189019668e805702ba146429885371be2379c1f480651ba606040bd818302ea378c6ea8def1bae090c2fe8073019e191a032c5311be214dc6f383e91a3a503c0328def030a05e4094540f817a07940d08dd91a3a07fc6f081fd1bbe0bfc179812981da375a032cde708a237c428c815d050604a432b86d306ca0d9c032800d0022431412182df1bc5496e05e902884bf097ca1b50479bb207f4a1b4f09862a10fa1b2c45106c9190e14193bd1bba08f403a80bd03ca06846ec81eb1a3a411c1f485371bcd03b668e80cf1bc6057405e805701da0a0c6b193bd03d637646ee85370a62379c6f883e927864394a078d3281db34740678de3017e03b46ec81fd03fe377c6f085ab1be2190c6f385371a41190e0ae824307d2190c2288def02fe375490887c980e64312321c6cf1e1201d430dc00d1bba0d9c28c924281db34740678de3017a06846b1886f246e379c2f485311be2090c1f480ed1baa05fc6f7860f0bfa11443e48f0889fb42ec6ea4319a77a01d46ee40ed81da01cc0ae80bd0c85078e14181e4824306a46ee8075034237646e9944904a611446f7818503321464a26861b03c637a40908dea83c702c40f181a90356094c0c284fd0632496c17543198aee0c6230dcdd91ba611446f781990052008c06183ef1bd637a468e81218612017401d91290c421b2c090861aa89b14c40d48ddd034237640188029004651146f38451089237bc6f683f7206a181488b944b9d3a0382a24c1a91bba06846ec80310052008c11e8df1288640d46f784511bce511e2a1944587ea0dc2a21c23d1be208c46ef8531222d04de0c08136a88300d401d803d1bb23794a1fc1a11b8d50f60a38dd4a877091c91f81eb2472376258fc0df163d4f9e06993e6a8730f64183839ca86f16ac6ef54358a3250ce6f5824d1bba01d41238ddf04aa37c402c822f018202f406c83df0c92190435e865b0b0e162c2af85f90bfa37a46f784cf090e125c6ea921128630b2c0a1542f82da0164145812b21b6438c33a800f03c104ae004800b025550b6129942ba80e376aa14c16102c6509e6e99425854a378a98ec0fb2639507e0ce823903e6077288bcdeb2846031468e80df1bae507c6ed80af222e379ca1281e6a22f037c6eb8d1d02c201d402b8deb018a02c4056837d0e9611446998def0c5618d487287210de64f0c11e8de31be2181488b84cca84b00c40588370a8470f641ed94219bd24eec6f3541f82c208e40f986791eba3784a0ec2f31bc5) (ReplayFast.packedGroup 6 0x14741f484a11bae057c30744a1818a486426b8dfd1a390bae1cf80270042019405380c3018a083c6f182ab1bb6016c07c8dd500e603f407d809d005e12cc340855d0ada37a432e84a1209217242b782eb1bba0a0c0cf909d0ce619d486386dd21b6085409e853a8943019410784a11bc5197603280fb01fa083c6f186810ada37a428c85390cba379a2b6c56d09421722340c4b3014e083c6f180fd01f6149c98d465d873e009c0108065014e030c062820f1bc60aac6ed80f91baa02741f0860f02be375c90c84d711163472307c07321860a0c86744b3873e009c0108065014e030c062820f1bc60aac6ed805b01f2375407e80fb013a00bc30086050b9237bc0b584b31bd248c4348905f04ca377a29dc55d09f64ed2259c56d2699128630082a905d5029e053839f8556376c1078de3052f34740fc81f7255a3782053c2ab1bb640a414b8ddd01f2375407e80a71bce0fcc1f683f51bde12846f48df102d612242af839f15a5029e6f582ab1bb640a414b8ddd07ae083c6f1805b01f23754039809d00ca14ec6f883f707e237bc6f4816b0912029c877871b2142427414182eb0bf212ca29dc19f07ae03e46ea809d00aa147433d90690da605ac3078def06120fbc6f4429787ae083c6f182ab1bb603e46ea809d0a7605ac6f783f707e637c46f38deb1a3a147426b888b03f2378414b812e8a770f5c1558ddb00b603e46ea8073013a43bc324871d0dc20b646f8853b07da379c28e865d0aba161a32ec02d0431183e3a38d1c8a7703e46ea8073013a0f5c1558ddb00b6192437082d9005a08641cfcde91be20f5c039809d00b6192437090ef0e3a15748f0839f091237bc1f98de70a3a161a1cfc3d7005e006c1d0839f06120c1c1dd8de71bca0e3c1a642d987ae00b41fa83f707e2379c6f78de909120c24699420f8556376c02d80f91baa01cc04e80e3005a05a410790290c1e197416c83d707ea0fdc1f886491bce37bc6f486e10912214418482cb0a760e8216cc20f01fa03ec293860f0cba083c81480f91baa05a41558ddb01c600bc016904926f60b646f4932f043240e46ee848728610b66017820f26f651146f3902901f23754039809d02d20aac6ed805b01f603f482486490dc2183c35c802d06121a0410c85a91bba17e416582d88d03016c032855d0742121c9f385c90ade1a029f3c5ff099d4dee107902901f23754039809d02d20aac6ed805b005e03f482486490dc2183c32e80e3005a37bc9bd8de9091221441658ddd043215749dac3a1061248b29bdcdd5265e4d3624d83b8a65f016c2ae85710d031a046ee522da88a379a824d4450d0b4ff46f3460f841e40a407c8dd502d20aac6ed805b00e603f407d809d014e37ac1ed83d91bce37a429c93ba841f40a4107453b8aba08646ee420f9be2083c07c8dd500e602740b482ab1bb6016c1f286490dc243bc38e90a1005e14ec6f7860f0a3a379c9dd836d1bd20e3c6f5848910923792307c5fd0556376c04e802d00ca4ed42ae82191bba20d429ec283026914ee1f2802f1fe6379c84d82ab1bb6147402d80f91baa01cc04e816921de4284141883503c237740cd94071bb2488c6ef43e587d20f94a10420f80ca083c2f48134841f14646f880f91baa05a416982ab1bb6016c03980fd01f60274071802f003600b42e484fb09e608646ee819f059614ec10782150abe37a4a0b80a720d219740a181c9090e376481c81bb1bde183c2fe8c5a8a7701cc04e80e30d0a431c32e864102860fa41f284871bce41246f442ab81f2375403980fd01f602749a6828305560a942e48de302d214f46f3805d0fe214ec27d8df110060fa46ee902905af43bc35d82d6a05307546f5453da69a03ec07e82ab0b9200b429e81e68a8b14f42a285c89a6748b41d0409d813a40a46f847f1805a079a04ec7f1045e00b40f2823d1bba090c6f1932f1bce1fc405280a1013a08bc071802d05060a946e981e70a32347479181251bca410474a86311bd637641be8d32a65f1fc49bd8df10486378c11787f1005a07946f593e71bd20fb4997823d1bba15cc3f880a501420274071802f050609dc15282a70b92374c1b48421024a0dcc26486570776213a9f3d32f0fe208bc016839726f646e40f3537b805e511a9a6c02d03c94cbe3f890291be208f44018ddca0531fc4117802d205114ee29d934c8fe3376c11f8de304721fc46ee52ad85e6377a92dc171025e0a5c6f15241807a484626983dd21ed3af603281308f930f7c6f48ebd0f92157c18392ac873b00c41b893bb288a0db41eb83f31bd237c46f7839d1bb606a46ee855f07220e3c6f68d1d1bca486c2698307255a1da21cec3f31bde0f5c1ce464b82ca192a1cec37307220e3c6f68d1d1bca486c2698307007a1da443e86eb03e61b746ec839d0346157c6ee51ad82da439402c81d52786377431580090e4208fc6ed8531248545660b6805903aa001c858862b21ca1b243278125001200448578df126f6379c1ed8747278614649fd50b183aa22646f2830f00d20dcc1be8de70a6e0db2003c16d00b207540008007000600ec0928dd90cae432c91f86d30a321d1c6f385431be242be1ef824321b53ace02d819f00ea07540fc828522b242746ea86751d664f0c6f7816d1ba603e488550ad80b6377403a8de30c5642e439090471bc207e4142909ca08f)) (q (ReplayFast.packedGroup 6 0x3440538dd300b2094c6f1816d0c921b8412a8df1018203f46f7809f1baa026c6f381e3089237b426f812b206637a4243876483c704041238ddf01a2029c6e982531bc605b41268ddd00ea0274071802d041d040604f8dd5020200bc00d8021004e00b40f281e70a564ca20bdc3f70c0a3a72095c3ef27b103f601680fd1bb604ac12981e301fa376c0958253014e374c0b7809b1bce114404f8dd5020203fc04e80e3005a458c32b86d32052438c03a8077001a37746f483670a32200c0f68573054e1722095cde30136379c07180a71ba604ac8b186570da6432c07e8ddb02de114402c809d2052438c9e1861a825703f46ed8283014e374c0b7802d03d250d40f240fd814e374c07e828b02f6378a07ec09b1bce03f46f8851d014e374c0b78451013a038c814812b21c505ee0bd8ddf014e374c144941081fb05ec6ef824b04ca03f2155c2f71bc50996016807500ee37747a38de881fb40a407e417b814e374c0b7809b1bce114404e80e301a2077c6f890c9005a05ea0efc09b280e379a0bdc07500ee37746f4814384a23d1a07ec0a71ba602740b7809b1bce114407190c8813f03f404f8ddb014e374c0b380730136379c04e80e3205234746f5867907b637840a190c481fb029c6e980fd013e376c1458de305120bb46f040fd8136379c9fe8ddf02f6378c06880fd1be2029c6e9816700e6026c6f3809d01c6008401390e308a211246f78ded07ee40d4302944a82f7099406880fd1be2027c6ed80a71ba6059c039809b1bce016404e8021004e00b403281df0c8243bc3b1817b0dba1aec2288ddd1bde0b6410c80c30aba15c46f483090742121c97485f905b5099606880fd1be2027c6ed80a71ba6026c6f3825704a2378c6ee828b27fa05ea07ed0290136379c04f8ddb01fa501c6ef40fd814e374c04f8ddb01fa0a246f081438516507207ec09b1bce0fa40a1409f805a027c07e80d106ba377a07ec09f03be00b4132824d04a637746f180fd02f5099604f87f083bf026c342409f8272026c6f380a70042009c0168065013e094c81481e5050609dc081842102860f5c1f483e7018637c46f7860525d1050e0538dd302ce01cc04e80e32189027e81480a71ba614646f185311be214ac04f809b1bce0fa40a1802d02f6085c6ee417b814e374c0398167013a016416b414382ce50ca04fc09b1bce37c41f480a71ba6059c0398059013a038c017802d00ca0a0c1f28ddf01a207949de864121de03046ee865b0e3a0b2c0a184870aee0ee46f4855f10a216348d18dee8137026c0538dd303be376c14582891bc6378404f816105ea375a04fc0a71ba6026c0ef8ddb051237841458de3255a02740bd809f0a3234740fb80a71ba6026c1458de301a219dc132800b1e921a520efc537013d05ee04f8deb07be14bc6f8409f805e0dc40538dd3013a038c1eb83f307da37bc6f48deb02de01dc0ea90c91bd607540538dd300b20f5c1f98def02de02741f68de900ee1c84315802f088e0db46f6838d1bca226468e409b81360fcc6f780a71ba60f5c0b78deb03aa038c04e83ed1bd201dc862409b805e0da404d90410c62347404f8ddb02f6377c6f580d111324e646f2417b805a0aac12384a0813f347404d90410c6219548508373013a0bac0bd8ddf013e0aaa0bdc38f02f637aa035c1df00d50bae0fb845703bf00140ed409b86e6029c6e982eb1bc614ec04d80a302de059c1558def1baa377c07f81011a3a12cc6ed81f71bd60274017806506e2146429c81df1be219ec37986bd080e162c26888308967094c259453b814e374c071812485d7029c6e980e302da0492155c0a71ba6016404e802f05d6091c12482451bb6378c6ee816d00ea0aac81490da85d7029c6e9809d01c600bc010802700ca030c06280df1a3a375c0b08125218a410403980010c62375403480ff02020baa259c0a71ba600b40b7816102ce37bc6eb8dd5237603fc2a281e68943505c6f8854303cd0f96123802d03c50aae33a91551069083e87180fd850607a2053c02f055637c407e922d014e0aac6f882551bb6083c1288ddd0496377c1cf909d0506019409a420f814e0aac6f882551bb6016c07c8dd504ae378c1288ddd0596067c1258ddf01a2083c0608073013a038c01786730cea431c32d90db042a050c1f0855d094103f61558df101fa03ec29342ab841e029c07c8dd500e603f407d809d0556377c12384b307ca14ec81e8de68a77376c02d83e90a750f9605382ab1bbe091c6ed805b041e03e46ea8073013a12cc1f2853ba0521902259c0f91baa029c1558ddf0492378c1228ddd0596091c6ed819f041e030404e80e3005e431c32d8215028615742af84a1890e0ee46f442ab814e030407e80fb005e0aac6ed84a11bce15141b844a181f237541558ddb041e01cc68e805707d200b407d80fd09423ad46f544a18402378414c81e90a6a4f42155c2ab073f07dc68e42eb86e640fa155d41701a2347410780f91baa01cc04e80a7018200bc03282ab1bce147429e90c285570dc41b4851906e644e2107c0a7018202bc07c8dd501fa03ec0178021004e05ac0af81691bde375c6f190351d56094c6f88d1d1bbe376c1558de7280637aa053c0fd01f600bc053820f1bce0aae81e8370841f0bac6f8839f004e008403280a7018603141078de30556376c07c8dd5013a) (ReplayFast.packedGroup 6 0x37c46f19047215d029e6f58ddf00aa018c68e8065014e376405c8ddd025e0b6c6f4807f0186092c1248df11bc60f7c75942db814e376405c8ddd1bbe00ac0978deb00aa018c68e8065072e0f647598de30492030c40681738a5214bc2be8df10abe203a097c23900ea37ac6ef80551a3a015c1eb83f31d6618746f740b99bd6377c02a80631a3a019489d8e9507da37946f4803d070621d2053cdeb1bbe0154031802b1a3a0194053862b2172507c4418ddd1be20fd489d40a79a3a0754889405580aa379c0158d1d00ca37ac0ea837d07b605cc6f4912921b21bb40538ddd00fa44d46ed85ab080637c490d824101723a540f98dd8814f379c0158d1d1bd605cc6f491290da242840538ddb047220d433882db0c420a0c0fc8dd3025e3782053c2071bce00ac68e8deb02e637a489486cb0dba01540328453014e44d42be8df100f608f42af87651baa188409e885a86070a0c175c28b0e850b6e1ed8d1d06fa075402b8239111607e46f082f31bc6411c14593c30cea20d20b9c05500ca01fc89a8ddb1bd6379c68e85ab1be2090405c81f31bb2115482f40b99a3a0754a0040559a3a015417c8de103fe07e46ec8ddb038e152491f40558b560f5c6f38d1d005637ac0ea837d0c321fdc6f880551bb605cc6f483ef1bde0d9405c417387ae379c0158d1d1bd60df40ea87f70c3237c402a8ddb2252436436986ed0c6a02ec20180350076486ca1f8dd881770df434c402b8176376c28c8d1d00ca16ac1338df11bd6090428e8de700c600ac1b98391071e37b46f2803d02e644ec0618ddd05d601fc3e482f709b6375a0b9c3f305b637ba015c1d500ca505c68e8057005647cc1f98de91bde01dc0b98de30bfa05c432486bd0b123bfc2ae93531bb90bae6ee8de31a3a0dcc6f581d507be42b475986cf0eba378216dc38f1bca0e446f692411a3900ae03180c300560daa05dcdeb0a32490c6ee80650b5637c411e82470ff60b6c6f38d1d07ae114c0ea837d06ca37bc1f7857b1bd20c242af8d1d247e376401d824703ce06646a1805705d648e40ff8dd31bc202eca1e8d3085d72aa453c8a5f0aaa42f216dc24705b237aa164d08303cd04b611b90da801b0f6c0b0837b089204b40068eec825b0dec0b0844902590a361ed8375225901ae6f38ddb046601740ea83d700420194a028df107e20fdc6f48def00ee0c2426b828d21de1c8486d90a10c5643641b0941b050601ac68e428d82de027c6e9421f9be20fc46f483f71bde135c1848077033201740ea83d7004201940e881a1035237646ee8231043e0b6c87790db051a1a1c86c920906c20d8c2b0941b089e112c228913d1ba60b24a1242dba36605bc0b8942685b30e7432142d787e60dc416b8ded070e0754018830306160c4c6f28de907b2490c9898ddd275237c216bc39122f50aae0ff8dd90a6248fa132c2d3060109366a1923f1bb200ec06f8dd71bd6015c0629429048a37840ff806721ca490ca118ddd2786445ca13424585060a6414a829b0526374c8ac8de2841f0084032844927fd078e0fb80d121ca01b20efcdd302da44c20e9c4f50a2d063e8ee8dd48203058c0c740fd861637fa053c2550a621fea04fc0211d790276123809d1bce079c28c85311be2505c8148f22813b091c321409b82ca48c2010c09b1bce4ff46f5802103c6375a010c0212052026c6f384d71a3a0274369863500d9027604d8de709ae077c6f880fd1bde008468e80a71ba6027402c809f03a640a41329165272e132c6f4402183be37c40808ddb01fa37bc010802703c6375c7828d1d03ee377a0f1c1d303be37c41329029013e029c6e9809d01c64c920efd029013e026c6f380a71ba637ac0ef84fd1bad077e0ef8ddf013e029c6e981011bb640a404e809b1bce1474a1782aa83bf026c6f381012855074e04f81011bb6026c6f380a71ba6027481481d31be21474a178de3049250b46ef41d3813e04046ed80a71ba60274071825704a2378c6ee816d0516450204fd0290136379c0538dd3089237b40808ddb01fa37bc04f816102da375c6f1817b1a3a37c46f5940305ee377a04fc1011bb6026c6f381df1bc6027c12482571bbe501c6f8409f83a6099404f8df083a7029c6e981011bb6074c1448de103be378c04d8de700b2027486d90e503c6083c1cf92ac841f04046ed809d005a41a482d8ddc83c7075c1af806d1a39074e0538dd3013a038c0e941df814e374c0808ddb013a038c14581d383a6077c6f882652189077e0e981011bb6026c6f380a71ba6016404e851d013e436c86c867503c2004c1b184d71bd5027e04d8de70202376c28e857f01fa37bc04f8dd5005e0084013806500ea01dc3de8ddd1bd20fbc24b83b901864ba42b98f5483a704046ed80fd1bde027c6ea809b1bce00bc03280c103a601d403b8ddd1bd2094424b83b91be2133c2b9851d1eaa1ef20e9c1d31bbe04046ed80a71ba6016404e90db0cea077c6f882511bba0e7c84e41d38202376c04d8de7014e374c02c809d049609146f88ddd0a3a01d484f88348203074c0538dd30202094c6f1816d2869074e07e8def020209346ee82551be201d404e82471bbe03440538dd300b2094c6f1816d0c921b8410787210cca030403281e31bae05b40e984c6841f027c6ea809b1bce121c24b87651bd1078e080824d1bba01d404e82471bbe))) (q (q (ReplayFast.packedGroup 6 0x150c811829f054e4a9a001c09f1ba600ac0628d1d0006028c0048085243201546ed867903be40346f0400980c6377c68e81f70012376a042c06300fb0384015400980c6377c0018d1d001214b2031c003282e076202ad3fd1bce34741ee83df1bde37c42a182d68013068401580af03ce21bc29880ed1bcd001601580af0342079c2f480ab015234740108295053e378490682011bca02746ef4003805602ac0548d1d004200240028ddb0006002c14a829f054e378410081ff1bbe37640d0800f80aa02746f2400b813e374c01580c5015e34740f281eb212637640fe8ddf01be14dc6f58dd71bce04843a540038006027c6e981671baa002401091dc800700240028ddb0016027c6e9802b018a347402b9099000600ec8628dd90506018a005c02100e6063a002c00b005603140078ddf0c5e002c01580c51a3a019c03e8001000901f6015809f1ba605846eb921902de37bc0628d1d113201b46f284d7070e379c6bb8dec800b003c6ef800b013e374c01580c50162347402b872121b642648a3862b0cea001403681dd06e60d7c28c836f1bcd003e004809f1ba600ac0628d1d01be375c0b0941280170a5c004c09f1ba600ac06280b11a3a015c6f1816d1bd6002c6ed828b1f8600246ec400b8016377c0078de300cb34748488dd9007600ac126809f1ba637ac0b680c500ae43c49de81ab1bba14d49e190e52161002e0078d1d001607f40fb807d1bb206846ed400b8056031468e809f1ba6378c0b6800b1eba376a005c00f1a3a002c01d8dd900c7068401580af03c9002e04f8dd31bc605b468e80570056031484c800f1bc6027c6e9802b015e01d4000800b1bba018c6ec81a300fa019431590b9010a358c6ed40858516076a03ec02b015e34740fb81e51bb5019601580c500ce3472031c00f013e374c6f18d1d03fa018c6ed828b0fdd018e18c800f801e378a02fc4df0255003e00780731baa0084032814480ab0684906400f8056031468e8057013e374c0b690db21960a0c01080652176502a004c0090e42436c862862b0cea000c007889900d207846f2837d0a32466c6f34009805637ac04f8dd3018a347403a80091bba049474a90411bca18c444c402b8042019402f8de700fa00ac1f98def02de029a015c05f1bce347401580551bb607dc03e809f1ba605b46f1806500c6484c6ee80850c5642e484e812311d902166f5805f1bce347401580551bb607dc06880b900da37941b9916880fb37ac03e805f1bce018c01580551bb608cc68e81f701a20084032813d1bba02146f2803d070602e4892862b00ee002c85c8de903b60fb4141921305b5021603e805f1bce00ac02a8ddb046634740fb80d100ae0c2c09790db00ee37a40b98519010a067e1b9903a82e7017c6f380771bd20fb48cd412f80be379c09783691a3a015c01580d100aa376c119805f1bce0fb46f481f707e637bc918910e827b37ac03e805f1bce00ac02a8ddb046634740fb80d100ae01d483490db0a32439405c8de5061604bc4388eb51be104be68e802b00aa376c1b981e2817300f41c1869880fb37ac1518def005601546ed823301a234740fb809f03be378c02f8de700c60f7c1ec8df11bd201fc81a406b8a5e489202fcdeb06aa00ac02a8ddb046634740fb80d100ca500c035837d07b637c405c8ddd00fa0944061805f1ba604f43b6812e827b05b40ea8de2817301546ed8d1d005607dc11983db01a20df44458519280637c41aa806b033e02e46f1825702e607546e9919500f601fc6ea8de902d60c246f786052636078c2ae86830dbe085409e83a083ab095c03281671baa01ec44780c282e701546ed807507b634741be802b046607dc068812f80ae1c84315806c817301546ed819f00ea0f6c68e802b046607dc06880570042019405c90db0cea0c0c0ed40b9804201940b680a78262374a02ac02b00aa095491740559bd600ac68e8065014e379c1ed80550a3214c429a852b1be208dc05c812f03fa08046ec8de1095642fc6b182990b16161c6f182931ba615742fe85c902da37bc3108de907de124c893412f9a3a510405d40b987b634741be80d10c5618d436486f3062101560538de70056096c68e8065246e376401d81fd017618cc34b826103ce087c3fd402b9bbe01546f5802b1bb6091c053c53705b100ae6f58ddf00aa018c032817300560f7c1ec8df11bd2092c03f80c28057377c0ec8ddf005602e46ee82391bd6075468e8057014e01d486d8675106a0a0c0b9805500c60084032812f1bd201fc061824905b70bac6f1412f9bbe00ac05c8ddd047237ac0ea8d1d00ae04bc053cd1d014e07e46f08ddf05e6411a0b9c0b91bba08e468e80a703f237846f581d51bbe0154015805707ae0fcc1f683f51bde37a46f8812f24b605bc6e9412f8abe01d441540b99a3a029c0fc8de103e637646f581d51bbe0154031805700ca44ec74a83f307da0fd417f82f31bca37bc6f48df11bae378c1c1807704824432053cdeb03aa377c02a8063005601940538de1025e44ec05c83d707e60fb41fa8dd91bde37a46f8819b00ee220c12090a105b64342097c0a71bc237ac0ea8ddf00aa018c0158d1d00ae01946ee8075047219c433a90a1025e05cc06183d707e643bc6f782dba4b6212c6e941739bba01fc40681731bd104be6ee807503aa347402b824b0492) (ReplayFast.packedGroup 6 0x1044727480f87e2181a406c5cf0ba62a1a2b6c24f0ad91fde139826f16ed0e2e275838a8fe34b045a4845f167d1f5e1df87448f93185455147ad9a1a083462847778d524f4a3b2c7651a4d1db63b6815302a239d23b6c003029e38623b2c89d02aa053c6fc42278d1e089a3b1c08700051d7616b810b0af91d3e03990d28e97124c1f793368e8f01d40398f1e8137136404d45638ba2158a3a1c449088e3f5238dc71b08a2111c7ff471ba0021124802471387be101a370c4e702f2138236fd14f043d0e2e39486d70e6a142c1c581f30a451b661af882c8dab0fc49c646d180e64462365c03b03e621f204dc3d901ae026c89146c786fa2a6a35ec4eb037e142a35dc4a7094a323a35cd1090be11aae88582b68d3347bc53d8697837606fc584469194b218545304685926624fc22f89348d030f7c79e467b896e127233cc6091e0a182a33bc0750462436a33ad27312c919ce0e08eca8ce30c9c86691d4828f051c435843a8ccf11142238eee86b70f441ad83ca8cbb4974702428b882204ec145465b9ce6131a1c4c45d20a61b541c4465589d61f5a326c5e70972182a323c1e10a8d190e20e81148c673d6c2e191e28c5f13ac9624627a4ae1d42310c17f0291167e2cf91b8891b13bc8b3415782764dcc830815684b3346412c42cf891a0b3a30ecb6d13f2042c5f5461b9722283c0858c448c33014428a912a8c1f25e408589208b1b163448b45fd9c8a1d422e6c98311b6042c49545b78b8a0a522cace5720c60512036c32500d91636464810b128908fe11f823b1f19162e2179257052d15f692b827e8ae705f472b456d8b82171c7bf413781f604da2b1c5d30b9a304a2b0c4110c4d115e0af845685571754155454582be4d52006c0d70019107e06b93ec87530ea420f454387be4e72295c0bd0a5515061de94388a7b0f6c355453b818e4e2229cc14f272914d62fc92f08a5317b4294453184ee4c7a296c3d71fcd14ae171929c8a53173445545038546470227ec2bd25e5135e15e8bda867b024419e44cb86163c22259cc85193612a464844aba0760f42250c0db2385029624b80a488b7013483c4457819235ea22ac1150232013c8fb445382ce199a227c2210eed09461288571239d112e2df88b482e305c42fe8646810b02146de837f06f60ddc6dd4085810a112c1c283811b85112e80383871b710216042900887d339c47f4418f8b7a17140c7425384a607aa175c4eb08be0baa1f2c6d9202d0e862ee835f09d6075c291439f8bb639aa1cec4a306be07721b3c4c1233d0bae175905086cb04e424f409f82f2027a1aec5dd06be37d21a7c47508750c6617e85ac86230b8c2d34303832a139a175cf070df50b6e275851e85b312fc25e905f0c0a476c0ca8300810b021480742d7821610ba0abc10b02ad0ace1a4834f00960f42157c5091e220a5a155c4ef0b021482153d1a509390a8e151846525f90a8e4ac845f12b50a66774929312f509e613c8316822f013c21b8116852f09bc13f429585620acc12982c88527094c0f6428b87321c4c2b1426189d6475212fc2730e9d095e1ed84028087010c19586c701150936930850884970704392907f0b6e1422123c5010af509161ed874a847305840c54233a4ba140c82e8842843f13ac2ec85ba842b09bc97a403588320eb4840843e805713d401a81d30f5a068c024802a841f14c49d741e38bca12f42d2860683bb176491e852283b7076c0ee8ab283c30c5c1b441df973a2e4c1938b9483bb2abc0ed83211549076e4538aae83b3235c4bf810b124d075606d8096835716446ac41a981b602560238094831f0c5c1b6417b8a9a120a0b9c2c115c104f60188217043a09443ee412f875a4612096c12d025e35c40f98f32825f07f40f78d6e825b3cac6b681f71e5104ae95c8508824b13140c287d082472f3c5388aff1e062f42090c5910c11043e2ca917e81db081c16640d180fe018412a914a815701fc1f79226814f016402e8e50814302844d1898308b62642052c17f255d028605092cb12f502862348ee6813f410c266409d8b7e171c15840859b7a0e0c6e2407d84de0704959820d1aea054c13f406d8216391421740658c9a043a031c45f20ed01560c284cc806b0eb42bd402b812602bc82a8218804317142de82ae801f0f740b88720801703cc845400981aa04b2003c0d7233100160258f5e80070014141800b1bb6027c6e980030056001c8488dd928864fe2003c00900f90016004802b01c2002c6ed8003013e374c01580ab01523474010824d000e378c0028ddd288608f46ec8df1212206842a0829f001d00160038de30016376c002809f1ba6347401580c5004206a48ee8dd5222200d401d81c51bb1001e0158deb0016376c002809f1ba6347400180a50142031412180071be2019c31591ad1b51002e0058002800b000c0028ddb001708cc120825e800b000c0528d1d000a378c11a82431bbe37ac6f88065048a0aac6f040058006029468e800b052a00144578de08013000c052802b1a3a037c6ef8233046a376c6f18009001607f40028dd88013000c01580df1bbe08d46f182311bba08dc6f882331bb6028404f8dd30012379c02a862b2832083c2288ded02f637ba02ac02b2432347406f8ddf0012379c1be80c500d9002600182351bc608c46ee82371be208cc6ed802b0162)) (q (ReplayFast.packedGroup 6 0x18c09782cd05b2093c3a58c8d194632cc5108ba10216480437d86f50dfe1a3435686a500fa2cda3a5c615190e32845cd840b0ba213b413793cd0e9a11ee37e8808849f005416687c2825f16441d6812f117206c42de824f0241018e00a806305d73204166889280c71e8c23d82d919861f0c0318c71191a465c65940638c2a31a49638c8719420bac20580630ba213b43a586f504e6188a3d1c2cd002911ee1a480150b220b34661847b0f861e3c3e3861518e21ea459b87a314411f1e63492c714322cbc3d1c0871c951e3e04b80dd0b59151e81d85468cf713ac3e3465f89d6176496842d9802a21546188c2905b22a2420b854d185e282458c8b7f1866042c781872b0dfa48046154417802e177c25c8ef7104a0b946a8927d234a19ea16cc015186e1eec166c4b90902138200ac015059a1e8c2a682d90f1e31dc63d8a9d14262fc463e84170cbd1e3e16c8015059a1e8c3c7895e85b30b6461447a3802e06ac16282e10fb23564839859d0b560c04981881e8f1f15343c78a1717322a8464a81bf021613ac157478f881a153449888e7123239244b042d9802e0b3442a8c31185a2a242a6840d18662dfc7248be9058a41ec3ec8d5905b211f232fc4eb04e6176c0eb865f253e44f2166c2cd18ee30a463d8c811652284c5ca813b03821e3c1608a9c8f1f09bc76590e10fa631f2166c50305991cce27482071cdd0b3639982cd192632645968a171732070408582970d461bf44048c84859b0b343994751857a1ae23a5cc9f1f262fda399cc31185a2c645048b7f049b0704085824d0ea11c3630a8c908c5335d48f291ca8c4f138427383a301b645441ad85b1803e40e22afc4fb26b90b36481891911961e8c0858627052d093637d86ff0e521a941264227840e15da0cdd03b26b903b61138e60802b03b40cd801518de309c6318c6b09da1ff4593401581da066c1668c77185231ec63f84ed0abe1f646ac854d094615fc63e8d470b6200522afca9d17e242a45ca42cd81da066c38682cd0abe325c276862920f61164338860f142d18a6166855f064e2fd42a68c950e6622422afc3270c522aa42af8bfd20f6116495281bb1669157e20688910abd1c366498c31195210341cc874b094645c4277870d1a8e356c5fc474b8ff21f646538bf90e1b13bc386419b8bbe1644090919d0e96066a113c2270e591d2e12781b10e964f52386c2730bb61c348d0873b251d157e2a68cae859b30b43148c34833746143c78e6e81db066c6338c71184e318c635840d104203b42cb87f90fa20c7c6ac84a305a631bc5f784ed0ba64684276870d0d620b343ff40ed904210346358c7118da13ac2e780ed18de188c3ff87590afe35644298bee859b157c166485398ca117c2f882bd172520861378b928fff1c3439d92bd041a2c9a076cc7118da173c63584eb081a06ac5f782730e1a1ac407684a30cbe2842076c1ab17de09cc2c891490c0e0b4c2de80ed1cdd0c7e3e885970bca13ec4298e1283371ffc4af855b0bca165c3fc87d11ab20b8c0cd831f192e31dc64c923517ea13b413985d30a0e1cce2058c84863f1fe425185971ab20c7c63f8c8117e20e6427682730ba6468420bc41118e90c7e18f8898865309cc2e9870c863f17944108cc7254a2cd40dd8aa8833713ec7098e730992223c1d8401598fe13b41cc886510ce15fc44292ed063e0ca439d87270e66480c28f8521033622042088417002a1b4c1b083e725ba04ec50948819102351a44cccb309da103419387e110421c8c2e585e70c4609cc5ff48938c2a31e2448c4eb04e6176c283488f80624882442c3990f35214e264874b10a51ffe6188c29185a30dc193840d110a30d41cc888f18661fe43ff84a320dd223e19382eb18552216614840d0ffe1d4c37a906d18560bac61987f925aa384a440c70d094609cc3ec8bf08c530c9c1cc8629253e1e6a410c399064e18a4944879a903b00b495547ff9852117c615474b8b7e4cdc3a591888ffb2e4c50887c78382042c15747c39956185464e47bb8c2a30ba3dac0990f0a011c21f47af81321e1402481d285670acc82a47a999024b9c65547a3923207044af479d93d2070450d47998b92140600b85008f2b12e4303478f89fe4e923c5c01700f24a8c019902106670ccc21c478789f6178473b860523721d2c81d88528efb4c7409846cb860a0caa317c26f1d9518960ff81f91eb1008e7448d3d03e639ea00bc77d004615643e180170572189445282bf0f1518967a985590045009623c907a8047189400b88bf002e0ae40118025002e37cc3ca87c30f0e1f1c3c7907b0aa611d413787a308b215343da879d0bae102c31787ba804b18443e380170572008e452878a802f33ac01287c30c2a1ebc011854f002e35ac9af86cb0ffe17442aa85f10eb61c9437b870f0f521e6444087fd110a3c0c40e47998d96414418e88210d961ed483b879890430f2c27283970946406a3ffcd6b0d96224c2e785550be222443ff875b0e4a3c0c41040178aaa005c3be46cb8f46117c3ce406187ba1b2a011c0251ea5005e030801700460bf40e482fb1b31222e0f98ed69107437c13e471b8e363bca43ac165031521ae4358f6e83eb07d46be486f8bc217da435c51d1eed216e09c93b290a30414220484383fa364a41ac71b1de120c6391872d0d5a1a3c352807c9057) (q (ReplayFast.packedGroup 6 0x4da633c057213131961fb94148d0308dc34040d581aa5032003c165000d318e1ed9182831b05940c64c45928a117c4a346478b7e191a508c465131d22d645a83b3017e047c5084c3f864a0c8c4b448bf817e22fa61ac5c9061e10d49b74c3388ca264a617c339090530b66168c8f08be320a616c46508d6332a615c45909ce0282614d2e11339309e139926a826704cc9d8841d0875307e23991f723f24eb459683310765169e0ca85a6983b1a9490f4bff983a2ffc6024c1d88d2118c6014c138ba2174c6064c0f86720f52605c5d30b9e307a5ffc45f18152ff6277925090c335146fd88611e012fee668847b19cd2e4e2e78b9297eb3be447043eb83262a6a0b8c3eb02e12fbe30a8a0297b7021c7134bd1864e0b5a5c9c5d10ba6303a5bfc6151a1d2db608591f4966b18545ec4b3384e608348354b2d916a47aa595c20d010e38c2594c6110c2a3072593c61116331854570447ba6e6042c23d86a2961b03c48854ad3817a49ba557c5d10b9e2f1a553d4451fe6181a355c5e70d561f62550c2e70b3a218a53cc61111f5046e07b811a830316f42e285c3052a03c409880bd030229e254fc2fd09c92a6e25d84e494ff490c98985768b27164c4344a7989f2079c0104a1f987e118c62048218bce0ba4410485b90b6262a50ec8d512de021c485497d933a11a44be4a1789da4fba50ac0311fa1284e04e82c8942321fc1f788b4846708cc10441b1836215e2504d263194122fe8f393cf10fd22d620c9080915f18543bb48ab815a4a82453d3e31249229620c85c8913b224c019489988ca23b2449ce670875221e48e845f123d21ee4c9845f1309073620c81cc86070c0c06148658fb20fdc6ac485b88be25f20e6d24b039914c629893348afb102c085857d0855214679091728ffb184488047d38c2200544b347bb8966129c2578c868b2b184c64e45478c2230e21a1c0150c2232b20cdc5472371005600a819b0bbe1eec3e981ab058a41ec17087d91ab241cc3e8887b0b3a16ac180817920660b6420c8595093e19741d483d50686162c16491ec8cbb197494647d38fa6214447347d38e66066a3ddc4751a5a40b239dc20d09211cce2ef869f8b220484339c2ef0b59196e17787c2843f13b410f459f84d216b20cdc9650ffa066a10fc8310a11066e10f859f12be00543dd861503350d961cb836483372cbc64887f717ee2e6c33981c108320af409c869f0cb6127c39d819b072e2194650467384e62cbc5cd82bd0382196c3e990e08cb72cbc64f8673173516ee30a895c8b3f257c4a1821f0ffa0054481893104e6167c2dd827303820af413d8ecb0d361ab432d85e50b2e1f443ca82d326b2325a32dccaf192a4acc20c885a8b7724a44498b988b3f066c48c827303820af4765859f1929066e2c885e509f6066c709459f883212e49d99149027243e210fc7fd12be250c00a8e5f043e22642cf8733027616ec2088b971916070415e93428b7704ec139865b0b7624a4657879d8382483a399c9e9142a1e7450f84111b7d167e4a1895f002a087c44c82730b3e04ec3998411172e070415e8ecb110e4382399c13b0e660af448c4733923207046a487331e49167e2c889e9142a1e7415e84111a923b2c274859f1439226672f8b6f13f62fcc13781c10822196c8fe8bfa843f397c57b89d516562c341378411057a196c59984eb043e46fc22c92cc9127083420c84b92766477c09c839705a2491c8e545bb89da08342dd489184da3b2a3fec2e10ff912461cc841102763fb4248488f87e6078232dc13b0ff21f4425182d320e1087e2e8826f09d6087a092c7f9024a196a443c7d3191116ee77d85ba8b3f167c2f2819a910b1c8c39b92bc910347ac25c88679ca61152432c20d239521560ba81348b4f169c061485384de4ad233cc2f70cf121464af8919126242a44b143c1878221441df83bd1c7521467f183c31c7d0f067208ff107823f92412c2e101061ea2410c4bf0c151ffe3ff8a689013182c93b8608843f087c28386a5063a214487647ff8382293a323c5c30b8e191a03ec07d11951f5613487d48ffb1f442ad47d584161d3497147c7832a030a22dc0dd012d005e00b845a8cf3005c33c4247802e091a055c0170155043e00b810e800b005c0024715802e1c523e1c0171b951ea600b93608f47005c9b54787802e4dc23a6c01723b51d2e00b8f048ce3005c7af458b802e4c5224ec0170fa9105e00b922885d7005c75542d9802e4722166c0172069082e00b905e8187005c0614033802e00ca0efc017204101f6085891880c70c9c4ab4015802a018c03e8c7b05b20bac5ca8a9d0a9a31f427581bf04de11f4105407d92be018c16c801505d601f42a6841703be0b345f98c8b153e42a45cb42cd893a28745538b9f17f6042c166449d8bb213ac205849d0b1609bc0df90dc8b1713ac57b8b6f1e0609cc852449d8816270453f8a69237e042c37a9200882f28646508aa3193e2cbc5cd88311e05077e23e907a80fb0054031895f0bbe0b640d5812f02421e1c176902d08b201f427581df142a31945cb810b0ce101f65cf8a1d18da01f455341df88160b6427585d9082e077c1378e49110e0c9c5f741df85b2077c4488b6e882f0b640ed889114fd0bae7088416859b0aec9c8424f89724ecc97f849c80fb0c9c08581bf0b15018e00a82eb002a) (ReplayFast.packedGroup 6 0x350c16382fd05de13942738e1922f611646c792830be217ac3ad8df920fe3b0471785eb087e0d1c288928503663d0c6a8826b011e367c13d4e31831e020c17e82ef1c3229e2717c105022e3b249bc83e917d138ae17e82ef1c334db43ea418f8a92063a4decbc1027627ba0c7ce190bda0b1c6ad937d0a2e07a45c98105208a170c0c78d99087226f422c85f126f21d6c7618a7c9c33020c3c28a691c31386e7b98dad03fa3f2a70cc5ed058e16b41078d991a65349e3088a7a94d316b4524936d13ad29260c98d26937b29a45248a77137a29bc535808706be38f2702c5ad09ce1b846ffc195021d37f625e8302916b497445a4dfb9cae36a26fcd23b27aa3f1c180446d9bf211b493f4df9978611945cd4df7812e41f43c74df589ea4a1c53f8cdb0902210a61ac511186935f60a58149005a02f410b8d7c99b73f1c9a34cd9805a15dc9a082168feb336c66c87f515850b3e09d82ce9be73f748f08217018221a23facf03168d1f9e03c88430fcd1f363e687f48fcf38d43f34df1841a159a6f7c5551985275e2d589d6836706cc2e4488fa2ee0ada0efc5970ff23d542a7888e836706cc0ef4deb9bd62442348ce3510861a426f6c0ad24e1293e4218a4e9b9307542734a4f9c6a2944529900b149d15861af85609b3b26641cc89729b1f170c28b8431072612024edc9cd156a021c53049d98fda363c0f78d9c93af03843a6419b8b2217942a7819a93ab27644eb89db25162752442c8851cc1168e93285f08b43168c2d080c2967b01249024a2f96822cf45a190251b91159e09d85669453176c0eb93831e05289e5178a27082228a2610cc21129533ce27684ef15c52b162068ac4990b18546024a838c2a2a0a517c40d081628ba610c463128d17762ee8c110bb230822eec5db0bba33ca1dccc85077133a66748cd296ff17c43ad872503763c0c7308b7e9bd7242423189069bd307a49de81ad1cdd379e8269137042d37962aa84809bc702fc0a24de191aa269c36c898a996f3f2465b4ddf99c648046804ddd803a024a08fd08107664a3405f811f09350eae1af83aa917f22fc9e384989afb35f46dd4c8d8bce0ac4885860a83db07b41498c8c839f19140e786089bb705dc3054dd9a3ce47ac1c98482993b4d14845817f0c1905f688d8c9c825305240be81289a5f0f540238093079602c47de47199c3638dc6978e2b1bee1c6472340bb807602ea6ebc27320d537569eb85749ba720843a64dcfa672024a6e6c10f0aed372e0c191b110fd1e563ca895e99db17442e78cec8a033a342804a1f89d61482234ca1f08be11a46234dc989d6097a6e2c3f709c1140628088a48ce313d40d986709b8747cc8a285749b7f03040f64dbd87ee133a0cdc4fb033531864d5832513050dae8f9836b006236f2031c95900c6257a45fd267276e22fc7024c5d81c2030a27fcc5d18c10eae275851f23fe142209ec4ff027a0eaa6dec4ff1b7536de6db837b070e37226dbcdcd06fe4042438d0031b6e0df47ff436b86d621c48f980c1036136ee98c85749b7318544d243ab875615ea6d4cef5093531e69638c789b4b184c4d64d9f83e634aa6b6c5150ab5331e6b68cc692db25b430a89729b3718545af4d9385aa2372430c8611a3d326e64d8aee9b230b342d64d8d9a6e07bc69c4d85a7ba23e2655cd9f1fae0df47e9418189e606021a1c3431955157e2c7855e9ab713e428b48618eca07cc4304ca99952356a6bed3a1076135ee9de820f1fb935466a88d8a9ae326444cc84af137132b6028834c8ceb32b433a43d388720f4c0ef4d6f994a0c0244cc89911f132b69398cac86ef363c1bb8d8c8ce3074c33891789adb35b46c883851f5535b61c383811b19356e7f591211b5935467cd837d1f3d15e62bb857900fe1402421c8431da636140fb8f6690873e544218f569a8b36147c2837d1f0134ce53c88f89a4f06543a6499f87f2267c46d4d1d89da0a2a663ccc71b2533ae30a8a5899973dbc1be8f70998f3eb41c18fb4995f14548b7437986f236441bd8d8e86f30dfc1c38fae85130de46c94285995e0a146e78eea850b0a241428ef0995f3b747d345339b263ec41be8fb483c314cc0f043799f5a0de47d84ca5815e02f40cb47bb8c2231ca0fcc20103fe07e47a744b38f7612cc35d8ca48f1b1e347304c97807200dc00143e987d2325c7178daa995b268c2308990995332a46d5837b1b4d32a61bf90a2994745ec912919c993b426c3054c9b956a0e6456a4c979b360dd46d245a783c6139c37082f50b4d32561928f8f1e350e2619083888f4f1e9c232879687731dd41a08fb907aa012404980b10772415a649cd65072a1b84844479588ca262a127c8210bce12e43ca82a707e20ecc127802f02891f8639287390fc24a549764c918832320c186849e991f0ea42c54c2fa3d630bc8f347b38f662692601c1b504552fc6601846517e1323612a8608991713bc9c249e193c2042c5a24c8989de16048b34c87968e487c5614c858682479a641c419245621fa635c33918d532064698463119d31fe0df91bc98fb173c2f84c7784f616cc2f84c759a8631be9d785ac98db00546414c6b9e320f2ca048d648e2718545eb458589de16149c740d981b21c4a227c0c7089d318e06b8c62831b035c0c64245819e091208dc435023531a60be81488543005465641378542)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd1c2c58419241613d404f82ef05f216ac2ba93eb075e0ab46e5820a853b060c43f409f8bda074c101833704e2041c1a3858b0832482c19f87af09ea22942f385cb011e120c6ec8105022a03cc729802d1b52027c53f80bd273e210c10b82b91b3e38d49bc8a4c82e717c430a81732181080e14e808f04050a762aa854903a6041c2f6808f090a4a1c27a8a7f0356336c081c843164d023e0e98107011e11646968102853723ec496932112a9023e0e9810702060ae404741038f5e13d4138829b2682040c2d58dd5153d040e9d1810303261f1a14dc29b0b562a7c2ba83eb07de1e1a14dd3a3020608b60c98195021e16b2081d39f06020b7462e408f820e06ac0e9822d067e0bec17c84f5066e1ebc2a485290be21d6c387808f1afa4cfc27384e50af6045c2518e090c22040c56b89cf15324dd4566410390c22372047c10709ea08b40e9834704e20cdc2c5833f05f60bb417c87af05061064452829b053a0a8c0168dbb011e045c081849709c9023e42187190e92023c79d8f2f113e3cfa151c10709ea08b40e9834704e20cdc2c588a50536106417c84990ce215c42d6422d845a0ae408387af09ea074c13885490aaa44dc53f904f1b76336c79b82a305ba0bc416f8c5c85470c041568193026108b61518107035617b41168611139e081456142a3820e06ac2f68d27045b074c2aa85491be907765808c27171106f65478a9115162a2480b8a9483670e4c2704107820e2fd40de81b3020d06f608382bd057e2382083c1070a9206f460481dd16e62a04116855517e108b658781b90d722faa0eec55503ba041c151422983ae38720eec22903ba152408381bd181208b2147c615167d08b647585f104da1d64353875f0e6a0d745a18b4503ae13bc14891bf0a46113459d422983ba152408381bd181217c43af873514da2eec49481d709de148c2aa8bb306be2e520eec549020e06f460485f10eb644dc0f485ed03a61e140ee84f520fe1844643825d2682379a0eeca6d177627b45d2822915f506f60ee845f08d606f42aa8bf2840b042c11641dd83ba06f42a482050aaa08b408589fd064227ea116c7db1e9a17c2102c2050eb617c42d985cf16da281a102d07f0dee0b5c21489bf25be274a0eec1bd03ba11ac10241dd837a2dc42a48b7b0b9e17c43ad86f703ba08162aa8b6e83bb0c848298b74837b041c0de85d303ba08142f8875b0dee08b40e9831d20a218545e1422d8ba6041c0de81dd040a17c43ad86f70aaa0a3c11689ea851f15540838549037a07741028d9f12522cd476685d30be21d64353875f0e6a1d6c37b86e303ae13bc8b385230afe0174147831d0a2e16f430482d3073e18545c4428fa0a20a3c57e42058bda15545de41dd837a07744f585d3040a17c43ad86f70aaa08b64f4832120a627ba0eec107037a152489b81e90bda0d640e981dd0f0a18441168a7a86b306f447081bd020e08142e985f10eb61bdc3af87350aaa1d6435386e3125215241ac840f07fa2be457b928b15f9103e5d68b9f0642076421743fd83ae13bc24685230afe0174147831d0a2e16f43049365073b167c412428fa0a210a45d38b97106e16e420783c705220a3c9d383fd02da432c8574359837a041c89b854903d217b46fb8611045b2ec45848be30453021c0eb82c71c510816235845f0aaa2e5a101c5ed1bdd077612e8fc7249106f6083818f0aaa174c2f8875b20fe4eac37b81bd06ba27520dec9c3138a4a2c4e0418f8aaa0a8a084c10b25924eaa083c555031e080c084825b031e041c0de86150a9211b480c81dd165e11945a441dd8372487c350867d0d1a4c8c11681d7277e021c65e41bd831e041c30a8aa308ca2b1a083c18f073a041c0dbc6151629041e1ce8229040a063c2e9826d0be21d6c3af875920fe1cd435387010c2a18448de89dd10462cbc5b081bd036e041c2a48b5d03ae0d645a484d70afe0d7c16992d703b90e7611482050212096c0c781b906ba18546008a030a92021c71785a304590d762e98819243d08a60c78ceb0a9220342f8875b0d1604240c7825b0c2a2c9c4e38ab1010e08a4103825d15ba0834548425d8b223f72102c18f17da0814084818f0c2a116c5bb89f117362ea42e980870be218443af875917ba152439a87011a862f645e181d706ba0d7c714857f03ba0bcc96b4205831e367a084c18f0212080e10182c1057a2a0a101cd9f057e4f7a084c18f0c2a2424084818f1c3215241ce85ef0c2a06e430f87fd193e2fdc92481d7243e09b465086a10d3a13bc33e873509ae0a448ae8d49040608142c2852302da160c221825d0d99187e084818f0c2a119465c810908ca0e7470c818f0c2a40640dc921f0d4219f43728a310a92187c10281d719cd187e1c28387078d0e760c7846d0213152470c818f0c3e2fb430a861113ba2c544118b2f16ba38bc5b0826d03ae17c43ad875f0eb241fc39a86a70e02041c78691bd09ae04240db82d306b215fc306839d16912fb630a8b008c3f152470c818f0c3e06e430a8e2f0d7217c43ad907f243e2fb2717c5cf0ba6306230fc18f0a9238642f6861521822ddc5ec85d30be21d7c39a924912521234292c57f0b590d660eb87590d4e1d7c39a852506ba0d6430f4e19831e4f726cfc61514e5063e2aa818f0bd72fd415f81b3858224520c7c549031e116c71885ed0106) (ReplayFast.packedGroup 6 0x16c120855b019201c47ba8f7106e6192a231c29b0106078c14d8463125208a447e8e5b0e521d7c2ba85f08b0b37f46b24575810601042f688870cba292430744638536020c337435da29212fc3ea9248849f09cc275869084530a6c020824f045206ac56c87130c2a2d6c3bb8cbb147631441ae932084530104127829b15b20104114861516b61ddc65d8a3b0b0a0d763d6835c845301042c8878f0c2a2d6c3bb8cbb1476021c30f8c171bd208a4685435d810e455a127c0410cfa0a6c1ae8d590fb2093c7c9857f0946118c2ba8ced0b722acc57289c915922b3c679828a8b732a844108865121606e435c84590f720c0a2bacc591876315c6248c4d092313bc9f7446396062eac4f98929171637c45e7435d8536020c1ae81e383c61f442cb82e50f0d0d76020829b0cfa1a4c1ae8a5b15262acc57289c904de08342ba8ac90922118c567457593922af423d8ac886bb302c1ae894d04de242c0dc93210d721a6c22c906d0d5a22042ba813f002a359425189a912de35044cb4575946633bc6068b3319c10d762ba85ef0b721a5442d835c8d2b2d2c23d8b408d27010433e8b03175627cc4948b79171608341398693178a12442318bce8d27010433e8b8b16f209cc4948bdf09de302c5dc8bc50d23117c2058fb28cfb0a6c338ce150cdf164432ece2b0b59187e0cd8e091c0117be5028c0708f630322dcc9df145a28cc22f835c8aeb28346218c4908be0812259c5ed037e3c9430a8a430276340a231c419183e22d445f810287fb2684231898e853718444ba84b30aea18448f7829b27ea185458c83fd0e5a1a948758c5487fb18548f7920325ca34442a787fc853701042ba86110b7212cc8f7891304961d6c1fe872d0d4a0a6a1fece612406143c284831d064616bc2f88459087247dc2df8c9307fa157c65844b38bda430402085750c2216e453d869717622c242f685a3096638842f7872d0d1e08ac1038b91041a24a470082fb0c1f35ac2ad45efa4064b945f1854f174516e6496897523de16e430786a10e52143c2f783271585183e9f982808bdf0d5c27b83270a9e1fd22dccb4713c60c9c08590128b6f17b42ad45a38f0a0754822809723ce047a2afce132076157a2c9c2fd1c0916163bb8bd7237a305a2c1cc1d0e5915d63088041135913de193832318d9135e2f686151652430468884cda3de2242259c9f7010e2ec2246d1f7192511960d685768887366410785ac886b0d7c72643fd8c220ff2207d05914110ff667c846519690fe627a857b0b263f721acc42f0ea6183c46842d78fda27646c042a38b8616da083c8030432027e01692808083155404f92730081027e0838041013e3564131c4590f4e087652484e6813f0104308808f9866259a044c4191bf62292020c5490082041c0ce81bd00820bf402082ef020e010410e808f05f2098c22d82a3022e0b5c3088089029205fc54f4089a67634ec04f8a0f146e273c511808913ed0b5e17c8267192246c415681e7005a0fac0a2426385fa139a10ec1070082098c10e913704ce145c0f382ef00410a8e28b93b900410a3e0ba82ac84c7098c0208107033a06f2131c26305fa0102131c21d209e4a1c020810704ce079c17782ad2216139210ec2f9008106762d58d5880831524020411fa5d21392081c8b523cd0226137813e8083010404781070bda022408182e10bce1f644328301039e19740bc811f033a131a101c2ad038709d40f3411f8fb20b84180817910ca35640ca84df1542374c3fd87e682074d240814099899a0fdc2d64089820e010404785ed0132047c0e182031542179c3ec82fb033a04a42418ded012e38d434880891a62079c21a8d5a8407047c0de41c38c8a16b20dec6111b7106762418b2c823f041c020808f0a0a17b408f8aa105c2179c410824f05f605242738d8f1a62067427381170f0a29a43e688610ef5067628b843f0b8a223a08fc2b9020714a42f8875b20fe027c308829a813f184448940999e6e4d3a044c3f91185014e983910b055901062f68107011e014c0209137043a12140448aa105c2079c18081d51c6a210c46f4089811e44dc10e9349011101062f68053020e121415c808f226e08740448041154235643c2809903ce007c421880b010a1f22044c08f1bee010608c85051c6a4fc40018e851d2e3a7c020819d0462032c13186950d2619bc31c81c3011208141474053811e047c99e809f0bda041c28b84f9043a0464029801b013212040818aa103ce293a029c11f013e041c04785170b8a13e40298aa102e70b840f386aa80a7046428b84f709f237dc02987e30065047e04f8107011e145c27c821d09ee170c127811f1bee040a04fd287011e041c2f68785013e2a846ac88210432079c24087e71492275a04fc78526ee4a1c04785ed043a027a081c5ed013f120471a93f11d3e352c74281fd2129023e0e9808f04060cfc93985490406074c19f808f0bda120c04781070bda074c101833f035613d419b83470a5205cc3af86d70eb61abc04f8dc3020616ac6be8cd905463f74103831d05ae3b3416081bd23a2184456b813b139d05ce308817285af13147fc8feb1fea36b41be84b28547481417f8483022a267a081c10703a606ac27a809f267e15ec921810282e717b40b941038406074c19f808f0bda120c081409f83a6080c19b8271020e)) (q (ReplayFast.packedGroup 6 0x66c0ab8187036f093c0db90a919d5093e95a86152609061e0cd815709da4f7c2e98615176e2e243fb86911785055e168824f0dc6020c0cd84ed08d2103c0ab85d304da42a495a8a530d22241a0abc157256a07041378e610c3a46da0abcb1316161c4c587815708b2061a207c40f04da42a495a89ba881f274c42989f885a3066c27686e30106093c168927b08ce11a42078afb17062ecc5da827302761044259440f89da13341398af5170a117c2f8875b081e299a266c691170a2bf45e089bd081a12ce8b08c2688d31d3c38c4467a4f62bcc5b98b7508be17c43ad8a65081f1c9472d42d1a4f6279c4f289ed13de09cc348424f8336184449681e3928209b485492b514c5066e0cd824f05a2119c6cd824b0382047430a875b03c617c42a7840e88cf1b8c2f6850508ce04bc34f85910b7e16f42f285770a56085c00e802d204e156a233c6110dc6135c30a84fb0b1e380462a8b191172081c25942d1849e1b8c0cd80830a0a0b443378c6b127a1f4c2e98a110be21d6c125890e85a31b8c12780830c220b4427084e70dc206541ad83ef0156082c70285ad127a2da42cc826d03823b2c68b42d188b2158c2f8875b0496244a08ec1c10239093e371819b1252093c766812f0d3e16442df85bd0b9615dc103852b042e0074016902708da17c43ad86af0c2a097e4f88b771712375c5e6424f8dc6020c308927b0cde2df4127875b0ef5093e5c8827313ee1c94357824f17aa04ec1688bcb040e1044700825f09d62f8a127c719006a163c18e8d9517c5066e266865d049e066c6cd8505038218540f18cd30a9e08a43e9419b8c22141435585d30ea6066c9fa861f0fe208142f88b1d145e1d6a0cdc26d0ba6092c95481c10c2a1d6c3508ecb0be21ca428484e908ce39bc704819b17f611a2233c5ed09ae153c23347538c221b8c09783ad1c26135a355cbff040a3212127c4cd12524f7c2e98ecd0c3e18545db8b891786093c5ec465d8d562fbc13685d30c2a28ac4ee8a0b0cba07042a791ab0d7113363a984cd125243cc49e85d31d921a943b092f70be1133604186110cde24b44c280830cde141411487d30a9e26cc26689408ea723643718083118a1d4c3ad88c70ba61dee2f884590ebf138470284e704ce09a4055835a8ea741fc12593f11d92274a3a7ca4926bd1d261f582a6891b0ce4246471987d639b42cf85ad06b60e94105471393a6081458746e38a0a1a7236bc66302b51b360c98dfe891b11cc24646c78afe1e32355c61513e11a760e380c88d2712bc9f7462f810e3892311c1bb0455141e13685068193188c020805b019218bc16087128c5f010431180c915b1188e02d869305820324311862f0bda3e4c8604693819218bc3118f93164d18be02d80c9008218bc311869d0c2a0b0434989c714b22a4441881ab15b91a766ac857f0c2a1ddc3498a7317b22c045d489f10e46173c27580870e5e423409546959d9a0b0459346938eee480c56d82c117b119f630a899c8cbb280c51e879d13b9192e0e080871c45032602d8623008218bc3ec84b91ab206ac2bf88a701920b0479388ed11ca23bc4748d1d118118be9a4805a80c730fc03146238bd6016a307c43b11264f2421c44f78a0a13da2f7c4eb14510f4e1a083d28b0b0aec63f42cf83ee0b3a199c41b066515d6023878a82e3090c0b8446b81ae192a221c2e10d550c7e0b3874e859f0f6c363429b90ce47aa145c61127e509ee2f682c68483174c9ef422988d6081202dc29b0452016c12081ab1f2609ec6cf8ceb03821854548826f063d09ee0d58f931ab215fc13d81bf0c2a0a2c18f826f059d0c7e95a8ecb1a1d0b3e7c981ab188e17446108b7e85172c843178b5c84f724a45f681bb110a1854131c20d1711090614d805b05c219343ec84a31ab215fc11480410356032412081c1037e295c5288a55142e297a120caa11f2606ac170864d104235642bf824104961d6c13d82870b6609bc2f88459188a098c3c9858484f725441378ecb135d090612082870f1a09bc58d4241964618bc5b240c9925213b406482410f0206ec5358a6f14e20a2c5334241910a1e341068b8107322e1a064caf913a22bf457f828b15e9016e02d822905360904064844319d6070495a86151d962b7430f8ada819306fc30a9305050e3b2c13d86a10d4a1ca434687610a12143c27485af0b6a0c742f88459019215d416791f70c3e33a2167c7f909461f44169831f19fe314c60d82cf147d15d60f18cbd147a39bc04382071ae90326064861f16b9090602d8d9f00b60a6c1148bed037618545c48ba913e22ddc3fb80870ba609045ec861f1252083495d446382760834787424189d63c0c0eb8a290e461a9c3118291089a2f0a0f1cc1b1122343a064cb1521522d7a02dc0830536078c02d8241088608a42f6829b0082237c0e092b501923b2c574444384da09bc53e424191c2016e2f6829b0452010402d85b30ba62c5c064893d050e49ea02dc0830536078c1148463037e020c2ba829b0bda010417280830ab6016c2cd820b058e110a02dc37304a60b9404185ad08b60bcc17b820b1ea23cb47108f771ee212f402d824100e203343258f748aeb17b414d8575149216ac2dcc2c7060115d6306835d897a12fc3c340c9810616441ae878f05ca0b8c30f81eb24920bcc17b820b1ea23cb47108f77097a) (ReplayFast.packedGroup 6 0x10b44d88c61027b153c4b24123824604f40e1c4730b2635aa09ec0890a0a156c2f4855e816b02d448841318112072447c4123811207244d189110c2626e40d580b58a62254a044c089038604f415c85e30bee11d43d080b3004e04c405a807f0052153409181e70896126209ed07b0f9e070c2828089039602a405b80b5016600a42f182b9100215340f382a3096607c46cb82f70279070e3bf80898572178c044854d03b609dc2fb847508f214141ac81c30a0a071c22c81f50a0a0d2408c81c70652018c73f850f00fa1cac64a86fd123e25ac5e888ce83eb141438c81e307d616ac83e836504aa07c20e1c505038e0ac42828905123a25fc4a28985119a25dc4ac840f03860eac4c0857f03c61e3c1a4896900c6192a0edc2b9011209dc2f185f708ea11e422c88eb03ea141418e81db064a0f2c38c81e30ffe2aa41cb86c683eb2384472826f03e9078e1d481e284ef022418f832702470ae428283590572178c2fb854d08f2116416f827702460c941f28b988247141421486fb0e520d5c09186bd16a909de13b891907cb240c4b08967128613ac78185d504de42921c5c1bf03762bda13bc32508521bec37a87290e020d5c13b850b09d6243213bc699037e09dc66b8afc864f0ae428285e3011217dc23a854d063e11e422c8979064e0d662f1854d10422a8417081ab029714240a5432785620c9c1ac8b94864f0c9c208897686b32bec5d98bbb177e3c0c3818cd6864f25fc4a2898504de070c8fe431f857202242a6831f0bc617dc2a6847508f21164473832506b21bec3948d9514ee1dc452e431f8572178c2fb847508f2116455c8a6d153a2adc55f835f082217642758a8d04de44fc454857f095e356456142df881a102c4c342b1837e42da152c1bf192909de92c8b04848f0d7c101cf1b07161bea048c929037e02420e1c5d50bae331204cc8f111da23d447383e511d1024649481c114bd022683d85590122022415c8099027a11f20a5c5e314260ab209ec5ab1ab2099c2ac854d26a614140e381c3048e0ae46ac85e30a0a0a0c13b82a3027a22941778202827b13147b1813d1e62361c7b08f871f163b540f380cf047a0f7c016831f02963c4a13bc5e32362142413b80bf05be060c7b1836f1e26361c7b08f871f063de4165837d1285070e46088e111ca237c20788f68133178c652904305ee2c7c15882ad0a9a070a044c09120f611942ac847d05720c04170854d273e14140e385e301321424151808902920a947b18329053d0a9628281c706523d8c46088e511de04ec789429f9ed208046c342959cf6080469b42478a0a1ddc309869683eb0ca447588c10eba23820d6c1fb03fe34f2048c2b90a9a178c04882670b564fac22f8191004104f63128d8681230ae42ac846520f611f49cf830105ba13a40d6845f01221ed4070409183560ae42a6855908ca4e7c2f1907b08fa06b423481490602117c16e84e9013214140e3813d01c202442c58799052a03c419481f50a0a071c7b1832911823cc4743814f1e2506b60d582b90a9a15641b58465273e0c0416e84e90162026483d847d084a14140e385e32486158c14f82a5064e00740168031033206b44529301086610c41238d5d1ec60ec419487471f0e0eec6c38e871f063df47898039060a0df407386c088cb0ae42a6828f994a0bc41474327a106158a147c5e304ea079c14784b284eb00b413a846483e307c40fa41f991d20c9c47541f583f207d46bc41f183f607c40ff8d8886530ca42cc45a588be37e2167ce7b1a6e3a0474182cf1cf1166646f81bf11f9132e92e84ca8aef00b413a8c8c80430bbc2bb93eb0041158e0f393311add14c64da840f11b514263be905d026111a6234808889f740cc18044e98186043c79b81b089af219426387d8899b130c3ec44b3a6164a02236c4b7074a0a9a234c5c3270e46c46d4446781620e9c1ad42d188ea41ea08fd39f09ca047c16844659c2e0ac222fc5e3053b170c2e3853084ef46c414e827685670c9415943e586460f9432a4455896e1392207c1c1043d0ace1af85d920a2398c37d84a30e6a0acc303436581863cdc1ad4277883236a20e4c2770a0a006401481c91cda032213bd34904ee0ae46ac82e110ca20841058a4906010ca60e092b684ef09dc34a85f927c218543d9890911a625ec33d894a84ef1a5413b93e11ab215fc2fc86150f6624244698995129613ac09d826f24a206ac4d042778bda141415c84190d2a179c6ac82e10fb2130c0e680c9185e45dc84082b1055a09dc64780d108aa0cf424142db85c21932168d0d706b50ace2bf82da84c708347e2425f83264e7a127c0bd017e16a2120d0850c8647ea0f1c3ad056507762609366836f02ac407419b898216943f54157838e016a076c5eb01d904760f4924308c903b60cd811d01da06da08ec0ed0482066c076815709da1b8c9ef811d0c2a2e240ee8bcd04be1ac419484111785077608e8615083207743ad85f108b247e423641dd8d5e1ce40ee83652395047630a8263160103b607681e30ba2174c08e8b1083c7020c0f18157033615743718c6b049d078e076819b0c22078a076c6e30336055c076855d18d649ec041824f8aba17b428284690c4e11642f8875b0fc215fc2ad85ad05de4a62076c19b0c222c245c8820d14f61a5c07692331109061e2bf87e082af))) (q (q (ReplayFast.packedGroup 6 0x15c6c544e99f3e13a47d08531870e362a293ce8b09ef104c7ce44e99aa202c427491c51f3113a67cf84cb8706362a25bc5710ada5024293886c8827054478a80f3082512ce926865304423d441288f8c88fb14ec6c5446981f24772233c6e91145119601080ed24a9117e118846a88b7033c859442d902603b42e6426790e210b4133407d80fa256222ac22310850a7614e883488972ad45d781b9167110d624b93a4813b104404e4433803a464a216c38706fe3ff21bcc3790a6510367fb8db106fa3fba1fcc48709890fae7bb8fcd044a390a0c0c84303010f9e2aa848287cb383c0108930873f0b541cf43b786fa0e8a16fcd451b060e1c1bd8d8083df348c69481ef1a490a562a98555052a01044b242958aaa0c6c2a982950a8e30da14ac295036a0c6c2aa854905be15541d7c55312c90b7e30882df1962173c04786b8852b0c6c2a9855527d22e820a1cba321d630e204fc07f07fe0edc1d884f5018202c405f8dcd209a0ffc1d883b703a6050c04f82f9267d027e05884f500fe02fc6e680c1013e085a0a1c07f0286144c84783b70762030405880bf0529050e99e81d30aa621a405891c307f201041d78143003a00b4163811511f20d6417e886111b50ebe1d7933d03a621a41fc80c1017e3eea1d7d08f238e494c1d843a3992e01a218dc31b04ba0e8c911924887470c6c27a914907de01fc28b88690986082c924436b9ee236ac7cf8fe91fee07cc996431b86d60c3418d83a30a2d0dae1b583b28747423c9a7836ba51a0fc430643678de6095a1acc1f11b31050e0a18df2830f061c2d6435788e647ea19ac911041a254a193cc2d19bd032e0658676863f0f641de876884af0dd412b43198c9e1b2422883e71d8a1dba18bc03d00d24f140678f38834f20740d342dd9fb21d0c77284451dc1088e11182dd062e07bc4ec84491aa90c5e6c084491aa50b763f681fd03ee3b3a0bbc17702f23bda156c317154d088e11184491da2222c6ab429d8cce1c6a13ac4df2352126a133cdb306f636d212fc015054213dc639422393b23d92100c8e711da23d436c88c083ff094c9d79074820f347c083837d105907ee265836c83c738f4695837d1c81076e8bd92250c0d014e2f382e100a61f620e5c775008106c69888910835b16fc14e4089a70210ea010c02101121dfc3e282c10f1102262a980890f720082068caeb15de13bc068418195562bac56589db113210d208fc47720f5041e3b68f0b0eda381c732409d894a351a010c02105720272010d3490572008404ecd5905c21f642f38577223e014a010c09d0a920082068cacb15e22ad456a869315dd02760d681070042027406885552665034601081ad020e02740ca81cb023217342aa835b0a06120481d8ebf1d72352c1be8964813b06b44dc8535020e008415c809d01a20bbc01081ad020e06c41f58d6b132209a408f89650572139437084a303061164156924327720fe40c041b1820e0084134811f1ad606b44c8820b0b561394273896509460fbc25b845923c206064d8899912e615844da411f86820f5486a90970ee9034618080d10b4603846c884e481a30c0416e825f06820d9408f802b262d027617e82f1004206b40838193032a06c42d188f90572244404e818122ee209c15681152486441c0168dcd0446079c45a81ff040235c406084cf1ed102760838021032606b42d6809d23d6371426784e0813b06540c982b909be03448e385151c2e027421f40d183f607c46b880d10e9106c60ca834107aa0c6484b83b8835b154c010c021011215344d54021820e0ae40d6802106b2156a0d6c089004a26aa010c08903c626ac08382d10112204c08c80211bee287400140218572041c13a81ad0042097a0d6c10706d60ae41688089023209d40d68267041616ac22d81b10292076a0d6c10705a202244098119038e06b447941e38ab6041c15c81e304ea139418f92e907460d6c2d88dce863f1c6422a85ab26360c0213ad07b0bc6064c26f8a9f05e216b425982752625078e16881e308ce0c64272802104be133a18cc6cd06310ac65e989f5160e2ebc5c7892917ca159a14fd3bb25de0f2a0e5c29f1221041e0e582af020d072e30a8107820e072c044855513550a7e4b981190b9a025c3b188da820f041c14f861505610b7e55682c117450ac655182c117350a7e08381cb12c9041e083829f055f248c151c2c111e104862f385910242097430391e105d24f541f78493098d0a7e30a810684c70eb424c4107820e072c4d1410786e60abc14f85e706ce0a8c2a4836f1542072c15c82e1099a06ac4888675090626444d88953020e098c4da42af839624ac14f82a30a92072c6ac81ab1222266446d89b10afe254c70689b48547072c04489aa853f072c9b14295a09a3732131c35f04c5050e322856f0286380a147c5d10b9e339a13bc4f5117106860d08a7e839715340e541b1875e06c20fdc29f03fe07ec6d041cb8572072c6ac82e10b560a3c18041f583ce207416441ad835a0a520edcde112bd072e2a98089016900862f185ab27d6169401041c9866a0d142c540b59b4a2672044c08903921f1405a413198be291467b8d0704de20aa091ce5b041a1c8c44286ad0afe353c8b940b5816a02240e4892a816b02240e48131037e02d409185cd12a6260c2828297055e1a8c2da84eb0dfa) (ReplayFast.packedGroup 6 0x3e32003c4db21cd00060518f9900263e846c5800f1c52036c79a8f9f09b603747c88057000e13a406280ad0152044c7cd83db02023e9411b80d9001a43dc3748ed9000200e401d80d50e4204d47458f511f2e057c07882a91e2a0c3c00b8495001504067cf81131f360f6c0078e2900263e846c580db1e6a03747c8800709d2040436780010462084c7cb423180ae035423341019f3e003c71480131f42036c79a84db000e0314318866b042604047cb42138162181427380548227028c7cc80b10585028e0098fa11b16003c71480db1e6a3e7c26d84e9062e18c431a866b0de611a40518d4c801f084c7cc800f015202c400380af02263cd420b8f911b16004c7d084e91f3e14ec926862b0c6a089411086bf0de63d447c69105239e3e942ae85710a823e72109c00f015202c400380af02263cd420b8f911b1613a4128924c81370f647ce400f815202c400380af02263cd420b8f911b1600dc0098fa109d23e7c1dd83bf07863e747cc93b70aba003c7d283df046e14ec31586db0b12184c87b400f8776001c7cf83bf1f3a0f0c7cc830d086a3c549db855d015202c405781131e6a105c7c88d8b09d2026c7c6823104420994109800f0d05099616582f11f2d044e6c5803700263e8400384e91f3e136c367862d0c6218d431c866b0de6115c78a82651f320a341dd83bf02250a362748f9f018a02b469a808b08023a2c1ec84f684cb362c0098fa1006e13a436786350de618b431c8f9f09b6001c05683c31d5a0c7c69a852683c3104c74540cb80163c52009c0cb1c523e7c0098f9b000e13a405880af0152362c02c8f35082e078415a828d04ca3e62146c1b5015202c40578f35082e3e447cf803709d20c141cd863b0c7a436436286f30a7a0a3419685430bb2287c8ff9202873702a405880af082e3e443a282210a8d0d864278634856b3e447a880b92206194a132c3930a2a005474e41e18776001c0658e291f3e0efc7ce83c31f324edc05480b1015e004c7cd80591e6a105c9248e9c80b338a46c58f9f07b613a406280590cd21bb48c38f9903c2100422b83bb077e084678a811382263e720f0c4dd1f3d032e0098f9b000e13a47cf80c501ba362c0658f990096078405c806900723a2c1c98437195d07867cf800700263e6c1ed84e9018a18d4379840709a2036c06e80b1015a02a41328f970f0e181445540cb9b163e6c27480c5007a01a4315863521ca1bcc7cf80db1e6a03747c883db00ba13a40629215080e3e7426880a51e2a01cc0af80d5001219dc7cb8fa5096e3e32009c00701620e440f0917a800f3e7c0588fa3000e134c7d080131f360e44035836f0c8e40f2009c0ad015e02c47cf8fa309b23cd416c8e291b1600dc06f8f9109a63e8427480cb1f3a08441dd83c300263e647d2830d046e0d8415a83590a2a0e4c65643619f3e0f0c7cc8f9104a308941108f511d2a3e32108c0cb1f3a02b405780b11f3e136479a82d91c5201c46c5805701be3e441ee84e9042208941108f511f1a09448e78fa50aba08dc3408eb1095a457c3784211815a02bc0588f9f09b23cd416c8e291b160f7427480c51e961d12065cf9f09b23cd406f8f91015a02bc05882d91c52362c1ee84e906120efc06587d70c7618dc86c86bf272e12941cd40cb9f3e0efc27480c5015e08941108f511f1a473c2ae93ca800f3e8c00384b11c51004e06f8f9100e201747cf83dd09d2031405880ad07760f0c04d8f991f1a0c3443482310766157400990c70d0e1904425816b1db246bc78a4013844208c4186805d042248240cc80131ea21c542108361019605ac0b78f1501f23b621b0d0d906c2114475b91b51db1053602c8d8a8177053476c409b87760f0c36a830d1f310166274800fa1ca14ea003c00f1f3601747d184e91f3e037406d8f911e6a001c7ce807700b23e9411b846a80b33e7418480db1e6a03747c88d8b00ba3e7c7d184e90afe026c02c8f9881370f7401e831f077a21f437686eb013607f436286dd04620cb4442854080b33e7403b80db1e6a03747c8805d1f3e13a402c845f1f19016602580dd1f3e016444680b99b160d6405d8f50800f001c02cc6350de60162003cf9f07ba13a40628007080d01662748f9f07ba0162003c0db1e6a362c7cf84e9018a001c06e8f91046e08c47d28f8d0ae2368c06e8f9104623e3411b8fa51b1602e47cf400f9f3e3e8c1ee800f09123e7418985351c5203746c58f91046e08c42348fa51f1a1bb436a90e501730f241288f9906b202e229acfa30963362c7cf83dd09d203148c584e90a7512267cf83dd09d212c437686eb21ca1b742448f9101ba11f623e8e2889133e7c11a82371f2e3e942af8849090e12246348f14896313a47cf80c508020efc1de8e291f3203747c882370ac5003e7cf8fa307ba003c71480db08d2362c79a8f9f09d20314003c0570dda1ba48728007000201a2234c4e91f3e01660628406801f3e7c7d183dd09d203140588071001e3b6402c816f0e421924374871f08020eec1e183bf1f323e7426484870962111c8e28fa0801f01c47cf8fa307ba031405880af015214d479a8b1f1b163e4402b85610da2003c78a84691f2d158e07e8fa48ac313a47cf80c50dd2100406c83c31f4a157e07e8f988a8f41347c6453580e23e7c7d185350a66001a29ac4e9018a18ac9c48d8a8a67)) (q (ReplayFast.packedGroup 6 0x3ec31a86f3063e3e742a793ba80173e7c6c5800b011a3e6c0458f99026e0f7c29f8fa48017022c7cc80011f3e02b46c5800b032d02367cf808b1f320f6c09b8d8a81173e7c0458f9b01b23e84000837b011a1bb487280c71f3a11f41e48094811b022c7cd808d1fb603647d0837b07b6013c05184d11b16034c04d80d5080238a47ce83bb0a760d44318866b0e1614540648471088a11247d18ed9086a46d478a84571e69035605184d101a6026c0c48400818f03647d0837b21b203549cb408d81b20004046802f061a0ccc7ce91c31c520efc0058d8a811b10947cd80d91f420dec0008d8b034a034c06c8fa106f60f6c05184d10136100471483bb0119022e6c58f9f011638a4078830b00160efc7ce83ed22d9002e06c8fa1070e14ec31a86f30c6219ac3168639018e028c268840107ba0f7c1ec8fa31f4a3e74748807f09663c547c8845700163cd2078c30b01b23e8407180f101e63b6478a816701ee38a41c780ff024e195c3798d8b01373e7c000809501b23e8405184d101a60e1c04d40f786160e3c0788ed901e63c540b380e301b23e8407f8127208218c46c5853b070e3e7a06cc0f70116057406c8f99086e0c2c255936e81b33e7c0ae80f71b1604dc1ec80d882bb0e4407bc0010146362c2688f9b01ee3e7c6a883db01a604dc7cc843702ba0eec20081a58dda439429d8197a12e38a20aec1371f32034c05184d10002470c9b78e29061a14ec7ce8635077e057207bcf9b1f3e362c1ed80f7026f028c268813681370eec1e4809b080100de063853b006e18c47d1866b10e906467c6844f1f21063629d80c7231d06261df8e288117000484b403781ae00dc29d862d0c6218e4335808b242e115c1dd8210829b0594377866b1a9904de9e286350de602b43b44113800240ba004c001001208d47d282cd1f2d02b600083bb015904062a88ff281ef0e4c7cc40a38146046205cc5112611028e7cf80b91f42028c29880f712b903fe223836907e63e8a07bcf9f01723e8400080f681f74f1431a86f3063e0362051c0b91f423e7c0518f9923ee03fc7cd80d501f503fe6c593c50c6a1bcc07f831f1f3a4eec264852f07763e941ef876881f702e405191f71f320dcc7d08f9f084a03ec7cd8d8b278a18c4385846f01ff136c2698f351f460fcc81940fb814602e41aa839481470dcc05c8fa11f3e109419c8331071e362c7cd808d1c5206a479a84db01aa2622046c53b0c6218d433586f3011a11142248fa31db246d479a84db08ae318c78a83bf086a3e72046c53b0c621c2c315864f011a11bc7ce84db09a63cd47d191b5086a028c76c40f789b6134c79a8fa302f2065a06ac44508923e8c5868ed881733e7c21284371f32035405c83bb1b16132c01e93c50c5a1b0c36583911f3503567cf80f70776035207bcf9f086e3e6426584251b1600f49e2862d0d861b2c1958f9b060e036681d8f9c81733e7c05c847712da035621b8f99000202b205cc4371f323e7c21280b91f3640ec6c58f9d070600f4065d3c5077a0c1c06540b9886e3e647cf83750171032e422862c817300044ab80ad87860254714408d86fe0232051c4531e29023672c853a80b3046408a80f70871010e81e92ee807706b481e4017819a3d2c04540139c2e3b62005c3df07ba3e943a58fa2800b0f0c0214001801638a46c580dd1f2200147d180171e6a3e7c274801300023e32009c05700ea117a000c001035e02bc10b400b800a3e8c00b8f351f3e13641ee84e9018a00ec20086ef0cd606340058e8b002e3cd400980ad02a2032a01dcf9f078600ec7cc400b9f3e00147d180171e6a13641ee84e9018a00fc0aa800b1f3200ec967808a8077004c7cf80b107760efc4348f9c802f000405880ad015e0b6406f8e291f2200ec00b863b015a02bc05882d91c52362c01b80131f3e03148d387d7011a3e647ce83bb10d1005e05680af01620b640a68e288027001400085c7093600040568e56801b03ec70b400b87864b3c7564005800213a40058f35001e00147cc8d8b007a06240098e2900163cd40068f15029e3a2c023904b000100360028f9909d2002c6c583170c561afc0008f9f015a03fc8458e910019004e0028f9909d2002c6c583170c561afc79a80011f3e02b40a880171e2a3e7407f908b090e2122002c0051b15003e0b181611f2e04dc76c400580163cd47cf80b1001e3b640028fa100260b0c7cd401782aa0782009c449048900160058f35001e3b640b0805700023e7c0628d771f360f6c02c80dd00963e4400b90e50cee3e340d7801300ee01cc7ce8f1501fe0012009c00100163cd46bb8f9b00b203747c88057001e3b640b08f9f07b60314025801721ca19dc7c685c700263e5c0048fa50ada15cc632401780023e7c05c81a51b8d004e0058f351aee3e6c02c80dd1f223e7c1ed800f1db2058402b84e901aa18ac33280b91a9a0e4c28a84d1002a22aa007c00101f6442a005c0131f3202a405880af082e3e4405682d91c52362c00085c10b8e13a47cf853b0c5619fc00783bb077e3e741868435251a3c542ae800b0eae054c74580f5009e00cc00b81af1ea248247c6403b844a08847a88f8d034a085a009c0ad015e02c416c8e291f3e0f0c05484171f22362c007c4e900164932006c4870019002e00085c10b8e02bc110800a801b21247ce400b8322) (q (ReplayFast.packedGroup 6 0x3e6400080090776470a004c53300123e7c26c80d7000a3e741f1816500ee44bc01b8e29001e3e64008801301fa3e9411b8e331f21004e6a890e51f3e035c0058e8b264e362a008c0091f3e136406b80051f3a1bb4818400f800a3e740048f9f09b200ba004c0051f3a00241ec8f9e801300247d0800b1d163e7c26d8d8b007243da004cfa3002235440058e8b1f46362c01c80cf00d218d4379862b21ca006c0088f9b1f3e00dc714804b001e3b640b08008801f3e8c00d80371c52012c03c8f9f0026256c0088f9b000a3e741f0830900163a2c6c58039019e01a431586c906c6176431a86f321ca017422c8077000200240af800f02c63c547cb80f9240e0b341548fa5061e146c01981990c2e03a407587070829002603c80051f3a0f8402e80770e4200247c880ad0805006e0028f9d00223e6c18480131f3200fc00d86eb1f3e035c90a403f9f3200147ce84d11f3e00be04a8d8a8037002c7458045000a3e747cf80178d861b741de8849065a121c28280150989004e1c98f99000a3e740088f9b1f3e035c1de8d8b278a0d9c31a40118722002c6bb83f306d20c54008843f00cd00460bd917a800b002c74580131e6a001400b8e28800b00147cd808d002100160098f3500363e7c1dd80051f32017c78a807302be019401f802f00fe000411780c3030a3e5c121823f1f4a15c46ee821880cb0dd41ed805d01ae18fa02fc065007f006c7cf80051f320dd41ed80131e6a035c1dd800b1d163e8c01f816509b2062c200814f0dda3c5486c808b0a7900be00d8f9f000a3e641ba83db00263cd406b83bb00163a2c1f783a51f4600fc0b284d9031610040a786e91e2a0c6405d401b80263cd40028f991f3e006c1f683ef1f363e8c1ba84d900be362a00dc0a31f3e004c79a800b1d16006c0178f9b099220ec2438f150a8a362a017cd8b1f3e0f6c0028f99060a017400d80a30946004c79a80d700163a2c0228397278a3c8c31586c90cb214f42ec802f09a2029478a807301ce057c0a7810d0282456c30b901b082209bc2789066805f3e7c0028f99278a18c433583db00ba028c0098f3501ae01fc0058e8b0002026c061822f01563c5424b8435099e0ed401785a1193902ae039815f029e116a051c0131e6a3e7c0028f991f4613646c5838300bf05343b3403f800a3e6433490e500bd006e0028f9906e60dd481d8f9a802700447cf80c7000a3e646c593c50c6a1bcc87280d300ae00fc71480110002004c76c8e17014605d409a801b1e2a01cc066816b02d23e8c7cb83ef01560b9c74e40cd87b600147cc807f0002436c11780c307e23e9411b82571f2202b61dd920480270f6c0088013000a3e646c593c50c56193c87280d300ae00043b78fa309be02940558f15045e01cc0b390da8027002c74580e301ca004a02fd3c51b1500fe0058e8b015a00440518ed900be3e8c0058e8b01ca00147cc8f9f007e031e0468f9a807f0dd41ed876f08a2195c3699180800b00440058e8b007e38a406c8f9b1f3e0014066815502a63cd478a8d8b1aa20e8c31580a31db20c6402f8fa2814703e470b403f8096000474d401180163a2c01f8e2901460f247cc8f9f08820eec0088f1501ce0004049800b1d163e842138045070201246c58f51278a18b436190a7065e04440e092ea814700fc7148001012d004600880a2807f002c745803f002e3cd201fc00b1d1600fc056cf1502a6001201fc0111f46125c6c58fa1015a3e6c1bf83ef1f3e4e4c819803f1db102b60088fa302f2362c0568f15092e0522056c31300163a2c0a9819f018d00fe0058e8b09a200fc051cfa300cb125c310403f88920f6c0b7831901461c243088470806f002c745801782aa0012008cfa100163a2c6c5803924223e7a002cf9f019a002c745803f015a3e8400b8f990702109c75680050c7600440324017815a3e847cf800b1d1600fc01b8f9d077e0f642988016806f02b47d08f9f00163a2c01f80371f46134c1ee80f0806f03540cf80ad1f423e7c0798f3509b600dc6c540f381aa067c1858d8b018f01fc0058e8b007e14ec0c683bb099210d424380c71e2903560568fa11f3e03340058e8b007e02047cd837b07b6005c1dd83bf1f3a01fc18680d51e6a03cc21a93d71e2a121c6c580c7076d03ce7cf8f9b07b63e847d184d301e343dc6c540d587b6002c745803f06f6005c1df8f9d0776033426d841f0dde19ac0c5845702ca3c5421a8fa2815b3e7c066800b1d1600fc6c58e991f32035429d818d0c5618d41dd83bf0cb21bcc7ce807f01b23e6c1ed840709a202b47d180a527ae3c542438539018e3cd2056c0cd07b6101c3b383191e6a02b476c40d9871a40ea06acf9f1b163a647cc80cd06e635440cf830b1f3a14b490b83bf0c7a1bcc20284d102f64bba063c00b1d16054c073862b0c5a196431c814100163a2c0a9800102d605a47d18f9707de12741758190815b134408940a381ca114425a876e811711448d88ed880cf3e7c045830b071e40ec7ce80a306d20fcc7d1807710163e9497785191b16034c0058e8b0072015c268861902e240c47cb86ed0dd6439431c806706b202b4714804b0ed502b60058e8b1a6a0bdc79a40a387760efc1a5804b1c51026e0058e8b030605e40bf8ed91e6a3c540a78238812b4f1488e831e811b0e4481d408b9f323e7c2688d8b278a) (ReplayFast.packedGroup 6 0x16b41278dbc812f32fc6838c5f148a2d9c043813b1c15006605b80b3099e4f0405b80b3099e154c01480a90032128c0e280968117022c05b80b3099e15fc9e0408b8aa6002429280d701a615244d8808b0946012406384fe81af15542a480bb809201048478fcf01a6002494b80490082145459e82f90176035601085ea81a712f425f820a819b0aec61240cb95e234245238b6b1e8a04ec93a40c784de031c6608d1b19f63424523873b16d5031e2c085fb0261022e494858117cd0126008800909ca139c024935f0aa61554328804b87fe40e2024c5530092155400884e70a9200240259339212e1dd4240404b8aaa0f541a0801126650126004808a8023012c28a8049002102b630883268023152417e82fb002202b205dc3c1017502b6004804b0aaa065489980ad05fa423c85a82fb0aa600e428a85ad0782202c05dc3e90f7502b62a985491362155401c82fd00961454004908f0b5a15fc40580ab05f60fa2055cc3719662cdc5d08aab09de206a025c5530095028e225886a813f17542ec8cfa812f1524004857f0e9a39b402089b1117a21e444d84911129012e17e82fb009601042a485ad1cda00440ca819306ca09541ac8d328097012c2d640958b020faa025c04b04aa026a025c54900964ebc04d404b8012152400885550b523cdc1fa81950042017404b80bb12c900460ca81930b5a29242ce859b01061fec029400984e20024008822c8093454c1ea401185fa002600884f50012012486a80dd0a2e0d14049404980120f541a080488023002427a801123c601262aa855326650046004924909ca145482a83d500924ba4049400989ea09c405193a30012012c0248011012a4d0454d8c5c8023012c0518010812b028c138822c809700242a9801d014615542a484f527460dbc020851714fe012c1a3850309020602004c0090aa6028c2a4855509ea1ebc04a82950af6490c8158041155631c459b8ba11442021c0dc81ef1c3a07dc70f409581461ebc2d6827123b20b3436680e0802313d49d18094801302ac05684df0012028c2a484f5034216b413887af01c20b3408784bb013e1f2a004c0a3015602b42d684df04e200243d780e1059a0c02004c5530146152402089b109ea145c05580ad2682137c2aa93a306de09c42408117066e10c469887af01c2002408389cd00220b5a056c271015a1b3427240bb814a078a056c0a30b5902ae05182711c0902964b98e5d11b5028e05182710a9216ac9f582ef153e027c1f784bb0415028e2d591e081370d6447c40958f96423c1d8408d93622b2c1af8aaa811714542a483d50092373a03cc1f310d501a66b98d691a56369c0a8801080cf153463a4065962e299452581c11509017e34c8ae716c606e45f0400b8652002a02ec3d126720d6a02bc333113901160508ea6807f008493689a28077184c4a04039804217ac49584fd127d00be492892909de00dc49685810baa00bc01c87e10e62147c3088355125636dc20685f51ba20df480a4039806e24a449284ef125a16042ea87e10e620aac28f861103a20d5449585ab124a071c19483590bea0b7a01bc037249224a42d6857f0072154c49288fd065222141068916807324ac01c8789006e492449482831f2621943ec8d59124e128c2bf85cf09de4f8426882db1ba629242738917123e248440f80c511fa231422c813b08220204382925102b203bc87d4039806e00bc01c892b01da24942a48927122a238416381d718de000201cc9150a9a249c2ed80370aa6238449281d709d616b42bf85910a4224a43f08730806f00bc2d5819d122a00dc2a69075124e23840ff81d705e6000201bc19d122a00bc49580ed124a15244708d43058e249c0eb80008067071c0f8402f804200bc2f5892a805f00842a6891f005e154c492402f91fa245449388e10bde0d7c017401b8c26248a00bc017123a249c48f801b005f156448c401b8bbe4be41594017923a247c1948c950aa22462009c6131259004651a835f1441003e59f800f1db6004455d8bb700263014010854d188233449908f112489004e0088ccf15762edc0dd921f0d421ca42a6920319a100462a98edb001f003c0d58c41180a2aec00985490aa6334466a85cf057e2edc0dc80108027003c0d58abb180a333c0768cd50a9a33445db85832489003e6698abb001e33545db81b9058231041378287199e152466885cf002337bc35c400f99a62edc0dc8553199e42a46028123188100361c792ee8017242c49281b911e500260bf8435021e4782002c58d050100060008009000a0e3c7cc4005801a3e84000837300163a2c6c58039000a3e7421380cb1f3d00360008391001100067cf80051f3a00047cc830700163a2c6c5803901a60e0c9e28095077a3704315862d09a2141435f8017002a212435d8fa280030024185836910164bbc0008f35001e003401d8854801f00241f98fa31b163e7c0698fa507ae14640058e8b0072015c0028f9d00ee3b640b78011001e3e4411b817118ce3e5c8e983588023362c0698fa5000a3e7403b8f8d079a08f4425871d0b0d003e7d2800907e63e8c6c580d30a32015c0008f35000a3e7403b82f702e23e5a004cd8b001235440058e8b007200147ce8f9b07c23e7c069836100d100267cf83bb000a3e740008f35077e0ef471484a11f31000601b8e29001e))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc02d845901c217dc15c80e301ca23cc04c81f911d623a400b82610e561cb437e86a5231a220a070c0e301ca23cc04c81f911d6005c2e585e10bc623d447688e309d6102c283409981ce1564071805b08b2153447a80e511e6239c04c88ed06be23a446081fb11be002c0e38dc90c5d016e073805b01c623a407288f3118246342ac854d0132038446f800b038e37245ed40e781c623e401c80e502ad016e07288f301c6005c02d88eb03f2039c01c800b0ee5039e07180e70a9a156407840e781c60394479805b03f223ac21786fb0e52005c8f491f480b723b407582b901c6005c07388f90ba2016c2f881b51d8d039e07582b901c623a4072800b01cd03ae07580e511e6038c079854d11f2184447d8f9301d903ce07980e511e603c42ad80e11d4d03ce0178ea70ab200e2078c8e7002e0084471826d11d2039447988f50caa1cb4352800b04fd03ae07180ea81df153447a40e7802e0a0478880e511e6143c901832301cd03ae08c80e50eaa2304474801711e6237c0059045010e389c017843711ce0c8c32540e391be005c07288f3038203a447c88e511821564476840f11ce23dc64a80e311d503a653c80e511e603b446085e7035623dc30a88f10102073c477812911be002c0e3846311c9039e47a855111cd039600485531b09038e2ac854d01ca038c1b6806b0fb903963bf84750ebd038e071873311f5038e2ac88e711da23c42a9854d11ea0d7c2fc84a901c6131445583ad06b5038e00581c71f05038623a8477013103665c985dc81a717940ef40cd819a00845fc8b9d05762a92066cc31173a0d0c06690eb0d361a9c50d826f0542034c2ca907b08b20b4463d80d78afa256a069c34305422fe4552839f0a9a329a066caa503722cc205fc229001d02b66658d7e813f2a842ef82e1035613340a5409d84de070487586a10d361cf43568d670bf63daa04dc323037e3f842c240819c2212e4040935f03261e8c0ca9369018502069af819b017e02c406084b90fb211b415383f124fa06dc270860d0b7e09d417a82f7005a0a4c8e380c9013500d605984d7010500be23b802f132211cc4d18555135606c404089b5013a0ce496d8035072e266480e87110a9e1c9c90189b0813b00bc23b8081136a15540d889ab122211cc4d180a5013a13ac2a789b0813b184c4dc812b04b64922040c477005e15540d889ab1222005c46d84731322268c2768081013a0c74286883112a5020623b802f0aaa06c44d58911181e4b6c0408397066a358204ec55d002e236c052809d23ce041492e805919061a8c09c86d6813b25cc2ae8999012e104404e901d0afe1c4430992c31372356449f4059850209fc010826d127d014e8f1804080930084076402f8c2a11cc0178555133a184407681ab134900be239802f0aaa2672017c47308ee00fc4c485d108b217c43ad8725134239848be80168037006c19f802f08b2006400d8049087616fc8f58785067e40b483d854b03fe14540be82f903f604a417d820110c2088c4674049867e0d1c08a80f50092177c61a4049867e00be004867480371164220843900b2170c41340198c660d042898441104e016200bc019124a005c00940198012248c2a98ee2802724b400980190036249200cc91d003224ac2ac8919064a247c97c85d70a9a249c12388e08037002400d4013925a00bc48d8053002500be49693db0ab2246404f87890012249400c892b08ea1534493802f11c1004e48c892d0026248c004892500920064493892b0baa13ac32a8723123e1cbc1af82d10a4624540eb88e0813f006c496402f8ebe00ba029c55927b5012649280190a9a24aa01bc0530aee4c4a00bc505002d00662828611125a005e01b891b001600644928049013e005a024c019124a005c49289190646143c391872f003223840248915015a0e8448f40ad8a9a249a04fc0190bbe245c4708925009211dc2a889150bee249c13982b90bb6075c90191fd0e461a9c397829127ee113448f404980420b1408f82d11232248c0e3800b07f63dc200cc3bb125600e40ab400981a60022008c02115de033449440098012155400883ae8013002400885530aaa15244d8801906be32dc0468b4f19ee16042778bc922ba3044010881b189500660088553137200642a98009002226d200cc5490022154c4d8809f09de160428f87310e720cd42b240118aaa152406b8049008206d42f68019238e423c06c84990812004425c8529015a4d24070401181ae15542f680110902138a070c6110be21d6c37b907f1a2a050c214842b0642186c35c8bb081b301240088009251a139206bc0490032106400480d7116a10fa06bc0490a2a0102069c01900224d7a068c549228644dc98940cb83722442063c07d03b20d7c94840bb948a28e41cc8a24812f36744da408b9196256410289188033006400884e48033154c05d85491362022c0048049003203446fb80c701a60ae425186210562025c27780d70196206c59c8b4f0d262d5a06bcc4b189e4fbc61e40d38aa602ec2a489b1018e15548bd808b001200e420680aa818f00640048dbd0a92093a00cc019097e004406389d700320d72063c0490aaa154c8c88dc90f0a41149be848081771524024804100320044004934b017612f425f80d3232203843a688250186356412c40bb8aaa152400c80090176) (ReplayFast.packedGroup 6 0xa00ecd93118d006e00182b920f6256c4c68017126a176c0eb805d01ce007400d92ef198d006e83d8003057224d44c685db002e075c02e80e7003a256c00d804e803b24d40ff801c8037000c15c801720f624d402e8ec90d421cd4394898d0bb6075c073831d0d7a262c00d81ff1af6264c644898e8037000c83d893512b6019400d8d3906fe3a3a00dc1190036007600e899280cb3a4c08c85f30682026202ec98d20f624d40eb88cf002e0414085897700ba0db4977887280bb41ec49a895b06f207fc129899304ce007616a80048007005c032800300b606fc2a9855900ba00742fb85bf087204640e38e7d1cfe34dc1c283e480cb000c02d81bf0aa6017400e85f70b7e10e408c81c71d09000e02d85530ab20334001886f20f6021c032917b09c1021e2a9907b1276156402e80030bee16fc06e84390531019e0eb82bb000101762a9805d0ab2033443792ef20f6000c032c98b038e0d7c49d88f300160aec7b7405d90de1564977907b00ba000c2758505063a00740e380650a161cb4352829705be2fa202ec0e104da000c275831d003a3b7a027c28906ee0e141bf8fa880630db41b780311b7d000e2a98003002e0074437902d20f6071c0278cf518463444576805f05763dcc23085591961013e0e3861318322b6c354804f05763dcc2ac8c9f07023dc2027cc191a162d7413681c121f9000e2fb85bf00060d3c21c804f063a21bc816907b0ab2154c0e381150c1e00b401384e703d20bf43af805d0b5a0d641cb857f15c61e6c5744003803a21bc83d85590aa6071c08c800309ce0bf414f806700160b3a001c119003a21bc27381d50006235c4b88087121902461d98498803b024400e886f03b1007604a8091003a23aa048c10501b5007600e80910576005a00ec5f7020a16fc21d8095012221bc816907b01ca2b0c0eb8001041e407c1298d1903d2350c00e802d0602186c8a88579168e38b41068cdc81cb0254048886f20f6039400081d711d50396107901f04a634640f48d43003a00b418091510af203942c08fdf07d60b5458e40e592522e344f082d51c710376437907b03ae0aec0008d191a86386a04ac095205a39a204ac017084a0244437907b0216016c0eb82bb0002083c80f82531a3207a46a1801d005a0c042bc915111b202549f840918bee04142e5886f20f615642a9809116ea2dec5328b6f16f20d7c06d80dd16e5036e2fb85bf0875024608285f70b7e10ec83d809101b627fa048c5530ab217dc2e5886f20f6042c4df8a07140202444fd835f01bb1174192820281b7005c83d810b126502465bc810b1409012606d804924e61554614404981b60244004804918d61a7206dc0dd01b603741fe80ed104211643e084e1097a2a8418140dd81ba17b464092791bd6103c61040df97963e4c5e340dd8c22037404780490a0a123434e40dd81da116406e87a7043a356206ec04918d61b8a024c5ed25ee01240c7885b110e4bec95a826f188901262f6802100921a1442d82bf01c9036e30889b6812300243ca4061a1da252a011c06109ca12f401185ff26da39b43c340618046177c01c85e7058e0d5c1b983bb09a231d4000809103660f548a9842d1a7e3a9473e80611d51024673685ff06b9008e07980fb04d60d5c040855926ca39b40788039015e07d406d81c701be03e461584e701ee207c06e83930b5a008c1e5857f072e024453a8abd159e17f4549409181fa1d6c04889cb15a2297455f824d14ed0246048878d18fa06c2048c0911d9624a207ed07f030e09f449440db81e64d9473680f10102036a07dc0f3010239b49b280f101f6036e27084e501ee036c40f40fb81e64d9473680f10102037c27380f7103e03741c985ad108e0f2a07cc0f326ca39b40788559010217340ec88130b9e037c61584e70be203dc3ad881f21ea03740c340df8102137c06f92490c4d03de924839301ba0f52079c4bf1bb64db2078c74d0186182412485ac8047008c6c681fd03ee39e2077d3211295039e13690e8813f00bc241400581ce253400289530c2a18444a589550102252400b809f128a3114480824d1191001602d80050a9a253a002c0e7129a005c04f81bf24061cb43528585125e0084002409f813e2534073c0e70aa6254a073c6150012252a04fc7930a0a027c4a986150c22252c4aa80ed128e35647c9800b0ba215fc524894f075635ac06b409f802e039c4aa850500b606fc077854d129e480c39686a50b0a24bc6ac82c505c21f6443285ab013e13ea077c1bf01ce25543c984750102357c1688947129224bc208826d0cbe169c4a740e78c26252c168854d125e253c02d84eb0b0a06fc78b40e18576016a035c0d70a9a243402d832901c2241c28281c70a9a039c035917b153e16b2073c35f05be17d47b740e180420aec47f40d7920603ac00b80cd0382035c49880eb002a259c00b80e712c603844b2861312ba03343cb854d12c203bc23a875f0c1e1024724805a81df03844b280eb0a9a25844ad801701ae24c413680cd12b201f420586de81af03ac00a896701c22594309895d1196005c83d82d1128611644ac826f01ad039e07780e701d600544b385810a9a2582077c0eb019a13b402d8903002e0f9440d894281d7154c073c96501c318444b38015001216ea05cc35900b50266027925d022a02e4927405b81ce)) (q (ReplayFast.packedGroup 6 0xcfc06b83fb078e1b9c347808700e608aa043c007066a26d200cc07d1222019c00389b5002e001446d8019135606c410f4019813e006203ec0170b9a244403e86ff0d4a01cc02c407d80ce268c2e689832402264203ac007136a08ac34487370ad213bc03e4073837223e2033c0051222236c03380091355019e00389b5081e005a003c07513464d8c00b80731356001c4b981ab127e016c033809b027a26c2039c07300fb15244d8407380ea268c9b180678a3216440d58073127d001e00380170196016a003c005122200e402d8075002e43ac350872900ce0eb470989b11e0626ac01585550f960d0408c8485000d019e03a89a326c6016c03a8017035604946f4893f058e019c4d84075802e00244d5807500b600e400290eb0d421ca4346891100ef3c0c4d88e010b1e081c96985ac80eb00240d84073802e016c163811d00cd01c60408dee80df01cc03a80ab00de01dc05a80a100e101de03e807700de01cc03a80ed012a00844948f2510b101de037807d00e601d403b80ed004218440d5885f1e4a210203bc0ab016a0284037807300ea01c641e8f2510ad01be03780ab00fa01dc076884d0ba6028403880490be101be055807d00ee03b404388b700de185433788a080ef026403e807300ee01d430880b5015e20e44208d590fb206ac2bf84a31252123c95e40b580fa1844055809900e601dc03a8897116e35643ec81ab1f2615fc25188b10f7a13bc247856a815f06fc0e087e48157002403e86150f61028603e884d057e201a04cc07d00e601d404c80210c2202bc42088150c2a22b400480ab037e3c9442f4099814201f404c82bf057a1fa204cc0990fdd028605a80090142002403e807300ea185400b882303723c944a540b580fa03b405540af80fa008403881ab1f26012463e87bc8143028403e40ab80fa184445b861501022282050c6151009026603e8021058220ba038c75b013220cc345807100ea205c8f887f281331d6c3578daf002d025673083532399021e308807d80fa021c00184750f3e000c22c8779012a198437c8017021610ac20587a4812b01cc03891d7002d021e03e8095010e22ec41491cd0e7e1a3c408807100ea188a043c83f0fbe20a4039807100ea21746d786b30d6a1a3437286631aea475c4598889010e300c0e94095801222ca03ec07d0f6201cc3d580170f4a43fc38b86b71b5e1e4203ec07300e201f441f885d1b5e1acc35a868d0dca198c3ef91d702b6222408291e71052021e18e807700e201d46ba88b3078a0d0443b407d802e1e443c1807100ea36bc359868d1aea154c3db406591a603b430a8065002e14143bb802104961d6c03080ed03560122032c6150c222b8407680651a26396c39686a5004203bc00b40658c2a184457081bb01da00844a580651a223c0c39686a521d6005a032c6150bda252c3088ae1037603b401085051c02081c00b81c7042a3c94064831d027641546814061804217c463b85af1e2d015e030801680a334ec05d8a21144a29041fd8ff0809f32a406b404d87d2035a021d0eb129500f6042801a8063079c91b8d5a803b005c65582df03fa06e4043401b815626c2003c5cd01423a12001c54d0aa6001c01880650ab2071c00185f30086001c018805b20f6006c042827906d9006e14c80cd07163dec12f861318f1001e00380310036014428a8a150ab20d3200dc0070aa61d542204007809e0a6c021805b20f601f400e8f6308824ec400d80070aa60132003ced51f123df47988d87019e058401e8385000e3e1a026c017037e02d200dc0030866497400d907b2762010c02d82ff194a410c02b81e50aa20dc422a401d80060be403e8003009e0a6c06d80950be6153483d800300360134021803100b64e6c0f58253023602bc05e8ca5053a05248e18f63000a0b7400e8d1f03fa1d92026c5370099025606d807d009e0a6c021805b003641ec4218099012a11541c78f6301ae361c1c38f8681b741ec099409990aa410c1618454812b016c421804f0086006c83d812d012a005c0df855902661154977854b1339025623084d509b6005c06b81bf0aa2155c4d3893b03ae3eda03ec003009e0bb477b404f80060be4021804f08322b4c262841b20f602546b181e500fa10cc2204095809e106c20e80950036026483d909b08aa016a04cc10122e901f600d907b213600c402d807d08aa07fc2a58551062241940f24095838e445428a844080fb0e3c8ba404f8006051c00d907b213600c402d8439112610ec92e81150866013c648849f07de471c17c807d0c1e45a46bd845480fb154408081e908a9013e21d8439008600c481b8559013101360f580c11a4100c600b8031008734b400140318ab20134021805b003641ec14c916b009e153404a8e8527ca076403e835f03ae3e040188f56812b06e49f88e9f03fa352a043d3f11a95013608c8043810e10cc02183d3009a18ca021c0870eaa1564005804280af016c00d800320f60bfc652904303ca0da422a40438006035c219907b0f7e010c20e811b0aea0b7c81d83ce8087000c00d907b2762016c21c805701ea010c17c84550a9a07a2043c44106820c7400d800323d60ae4002800b21d61a8434d872920da143c46a899d2716265a032c559069101763a690748037016c2a6801a808f47ec02382408037156400d404f85f2) (ReplayFast.packedGroup 6 0x401480010bda01c401381b50102185400b800f05460a043ed88188053185400b8efd001d009e0208027068a00a42df8011005a4544178860b09260f42016c001008217b40388119004e0cec0408485005216fc2e38421005a144401a82e505da0514958916900624f949f88017057a3f047f58e0901a6031a016c2f905de3234305808300f900a601385110082000404085ed0676121408c807103ba45a401485e50bce00cc01682f9002e00e49f280c7057a3faa016c5ed00020104038802701020cec2428511005200cc2f38345023200d417d9151194a00b471a93f1007300e4022402d842e086c0168262806b17b42dc403383ba18041ce40298b92010400080810bda009c19d848526b60d141d4858b03ba45a416380d5009d009e00085ed00e2020428b85bd09f213cc01380290c1600cc008909a806700cc008827a8067145c2de84f309f204642f6935703da0a149f28031808a185401f402985c20bb417782930171009e040847e803f106484791c700ea378c641401d8c2a015a00dc03300b500462a9803d1542152400d8011246e471c221401180122a8400085551986152400d80270022179c0ed801f05c2356408c80290a221df415b80d101c6007407540298062021442188e6803f007c058820a804f00a40138172803715542a4801b0a2a179c0ed808501ad006e00880090002155466185c70b8a15242f38aa1059200d400f85170392010400d8269108500d6004807b00fe127c01a401f9542219406140118bce00242aa854903b600046618aa10042006405982e910c6421c2d584c3030607d415b80110a2a0214045801e8023171400488430a2e239c0e48041002100f6004800108fd007e2bf803c8037239c5608acb156a4cac046838880232b2c56f808d2656118480740018002154c288833f0a9235b402980068003002400091f70aaa154c241400180960b842a480010b36002400c80a11e3a154c06c93510036415c2aa812905e20bb402c937d036a464400f801100a1016602582f10002166c0048019006a0b949a89057208a275a025c001001202842cd801b1012182c26381830a9200c402585530a2601641f3844080b3006c41382088097145c2e285530b560adc2dc401b80120064000857f0a9216f42e586010bbe155428b8039244a06d400f801b00120f9c042401f80920162000c0090002145c6ac80830aa6007c02585bf238e0454052404b8c12181c1728ded0cb5000600f8d590106154c00480a10a9200c400c8f1d0b8617142de9269055a182430381290aaa0b940258ded0796024c3e1804105ee0bcc4d8801106d601a400080792655007e00c806f0b7a181c025860905ca007c6ac80830aa60024050854900623c745538ded0f860bcc82b85130f1e01044d880110782028c000406f803e154c2a4855506da02a405585ac802300cc008405980b201ba055c2f3000e035402640a98012209c2a986090b7e02961f3843c80df005c35c806e8033002427a825d0032029428b902b209a492c29540a580324dfc12e834706820c6c82d802d035e4774177933f10fe180c2804019a6fe164412e84f50012006428b81a3209a416c29582770635006600482710b22154c052937f0aaa330c12e85490242407c9dd831d1ada49241348cdb226e04bc1d387a905f200e47fd8feb00024afc28e8018814b154c6f240a1817a0304171859d2535027e308805e811f423c8e3842280c3027c30a8611134a00840508611011e17c42e885cf16a2037c0e08060811f012443d808f038635ac6b280b71d1a4532050c0090cd9027e30a802103563e4c02485f10b6617442e78aaf051e2d346788009256a33b2037c6151295019e037912e80ab0fdc30280548077005c428894a8067035400b809f0aa600ec03380210a9a07fc17780328077028415d80210075028615d80211272000c15d802108ea11e449a89331262154c152893a813f0aec010893e8137184c4cd40998c26265202ec05d02ee0b9483a85ab013d017604c84d70142017483982ef00ca026a050c0030bea09a404dc54d0132135c0ff8505038e026a04cc0990a9a177c9b2803700ba02a4134809f0f0e1814272409f800617d4180405d904a020c02e40998006027c0ca84df0131027e2ef854d0a0a071c26b81ff00ca020c33c809b86b223ba048c475000501962fa8002802b266c0328091002a15642a78bd31a0a26c456a8073037e42ac39686a521d6313a04ccf41104a3bda04bd0ab15a902462aa8090812b2f4c4d88a3919c6313c6668cc90bb2042c9c286f51bbd02462a98c9880cb02443868555012218540324091801200540048087019239b42a7866f0047008c6358118810f00240e3406599fa01945a9403785c235641628036808b11fc022407d8982130c1054075a11e471c048407380e62b5201cc067007101ce0108c1505762f4a008c9cd14c225cc64d801116562a5a033c021057241d410785530b56071c05c40598c2a0aba00ccabf150e29dc4e58ac50211001e03989ab00fa019c00389b5002e06c400c809f23d647dc082831d243a016200cc0070032025c03a8019014901d60398007122226d44d58017066a18a2039c007136a0cd400b807d003224440398007014a016c0dc80750206025a039c0671346236c00c80a5002e24444b9807d063a))) (q (q (ReplayFast.packedGroup 5 0x960e3801b002f002c0564015981e00bc023400181aa004406b80090002004e00785ed0c2a430405f8a4280030044000800903790046308800f01da26b2002c005002e0042002c033002a009406b800308ea116401085530a9a00dc0098997000a25e403688d080230054627802d1a0a0044018402d805a26c45ab8bd3002a00840e090eb0d421ca404b402d96ae2f4c00a80211f26266c627925f001234140e090eb0d421ca4346802d013a341a016c0091a0a2d5c03b8ad4802b005c01c802d002a341400a8c1516ae07040398ad5237a1a84394868d0382396c03b8d068073005400b80091a0200e4000809a80730054004925f001200642a48d07136213bc04a402d802a2f4c00bc00f0059005600b8987000600cc00a84590072234449b826d0aa615f44cb81c100d500e6001803308ea25e2019c099133601742a98996802b000c23c837301320052018c00924bd00b6308899a804f1734007828a80470ee43a08030801f008c0088023004e00cc01c800f006201240048555005900c602981cb068234ba007c039004600cc8e3800f222a0ee2007c023001e009c0188011004500e600c80228067008c020800f004e00cc00880318a2600c2019c001004500c68e381a7011e4c32007c0230012008c00c85e50b96008c01380010c2a005c4a582af001e01242f882050eb2289c51e8c8b147d008e01181ab006219c4011403181da19f2011c02308ca00e4011803301da302c4578030807301843ad907f0c2a1ddc01ac043002d00c60248034804700cc0188023010e0322019c54f006316dc014c7d10b2e19ca013c5ed004e00c426180291d1a00cc2c885ff0b2e1d340e680c90ab61064044833d046500ce01880291d1a01f40199249009100ce0138d5901da304c04086150eee00ca014c029019206d40408027007216442cb80490c2a005c4a5828f08ca1ae201cc027005203240da80811ab203b4609897d006b1854019c033002d00a60408027005235640768615002e305c4a5800f1476339415e847a805300c401384c3025e39b41d483bb010217fc3a680550b2e19140628ff3009217b408c847f0052142474b8e551d5e3afc0538eb9047605b41ed861500cd0076082801c80631f6407680270062020430a8017182e04bc2c89149057a032430382d3036a16f4113803a8063009c018869c8067305c3a8894a806300cc018857f0c1a181c2cf85bf03ba2092019c7d901da009c040887f0092185400b8a3b182e003c15e820480631fe43ec80ed004e020409c86151a162d6c686894b0fee2ff2016c615002e003c157894b0fee08144ee8a19146204fc4e340278102) (ReplayFast.packedGroup 4 0x464098027069200447b640178122000200ac37d01ad004e1c180d6802314140314007805200042ac8ca3000d003e06b8553038e005a003c0d7000617d42a98024800b1564000c007005e007400085ed00320024860400181d200040e38005001e06e406a80210bda046440982811cfa1a94163876100c1003e00080211215001600081c7019200542f680110ab5000600480e9000a06e400040058012001406481b5000303542aa800100c21d6c83f8034800b003c00e84f501aa002401b80610eb641fc387801300a60d043e5802b1f7e00c41cb848b000900462a480110c22152400780610eb641fc06a802100be2f848758c5a803b00f4011803f00c21d6c83f803b005e035400f801d0395007e01e803b005e00e400f4023807600fc030875b20fe00bc06a8023008206d401a4023807a008c017403f806e00ba01ec02f002700ec06a8555002500d630a8034807700240174039802a10647ad85ed090500be0108611005d00de2aa80008067479c00240218c2203b4030875b20fe0084007850500662c9402f90eb161100ce0768033004201843ad824b0d161c94007850500be055c49492030a1e2f8c18e83d51d763802019c0ed00c21d6c392800f0a0a027c7304031800a2d6425392d8805f003c4d640138026035a016c4790005)) (q (ReplayFast.packedGroup 2 0x3a003c0070022071a003c001000617d400d8091003a00cc00383f90aa6002c00c8f74803b000400184770a9a49741b685f50036013200cc019261e269200cc4af094e262200bc54d000100462a98000801300240168017004d002600b8009004e000c00d800b038e0044032854d1ee235fc14f80151edd) (q (ReplayFast.packedGroup 1 0xc00280090f9d001600d80070232005c0028d3f1d4a002c0068ea100263a92005cd3f002a3a8a003c001000617d4000800308ee006c003854d001a) (ReplayFast.packedGroup 0 0x2000c2fa8001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30237 : (runProg 6 (evenMask 217) (s30237,get4 s30237 0) p30237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h68 h76 h84 h94 h96 h104 h107 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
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
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s30237 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4160 u84 84),Z7779,(R u1 Z4 1)⟩,⟨Z987,(R (R Z4957 u78 78) u107 107),Z987,Z987⟩,⟨Z2052,Z5457,Z2052,Z2052⟩,⟨Z3255,Z6922,Z3255,Z3255⟩⟩,⟨⟨Z247,Z4566,Z247,Z247⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5092 u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2292 u76 76) u107 107),Z5670,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3519,Z7088,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4770 u12 12) u76 76) u86 86) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5201 u86 86) u90 90),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u121 Z2551 121),Z5821,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3716,Z7294,Z3716,Z3716⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4864 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1829,(R (R Z5329 u90 90) u93 93),Z1829,Z1829⟩,⟨Z2836,(R Z6799 u68 68),Z2836,Z2836⟩,⟨(R (R (R Z3982 u12 12) u76 76) u86 86),Z7548,(R (R (R Z3982 u12 12) u76 76) u86 86),(R (R (R Z3982 u12 12) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4218 u86 86) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,(R Z5000 u78 78),Z1079,Z1079⟩,⟨(R u121 Z2128 121),Z5501,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,Z6949,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z314 7),Z4651,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1379,(R Z5130 u84 84),Z1379,Z1379⟩,⟨(R Z2347 u125 125),Z5689,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3568,Z7129,Z3568,Z3568⟩⟩,⟨⟨Z506,(R (R (R Z4791 u12 12) u76 76) u90 90),Z506,Z506⟩,⟨Z1723,(R (R Z5228 u86 86) u93 93),Z1723,Z1723⟩,⟨(R Z2635 u52 52),(R Z6716 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3763,(R Z7357 u104 104),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4885 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,(R Z5361 u90 90),Z1897,Z1897⟩,⟨Z2865,(R Z6836 u68 68),Z2865,Z2865⟩,⟨(R (R Z4012 u12 12) u76 76),Z7593,(R (R Z4012 u12 12) u76 76),(R (R Z4012 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4311 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1148 7),(R Z5040 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5544 u93 93),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3384,(R Z6996 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z4733 u12 12) u76 76) u78 78) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1409,(R Z5155 u84 84),Z1409,Z1409⟩,⟨Z2441,Z5752,Z2441,Z2441⟩,⟨Z3632,(R Z7164 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z621,(R (R Z4812 u12 12) u76 76),Z621,Z621⟩,⟨Z1755,(R Z5271 u86 86),Z1755,Z1755⟩,⟨Z2657,(R Z6739 u68 68),Z2657,Z2657⟩,⟨Z3818,Z7446,Z3818,Z3818⟩⟩,⟨⟨Z882,(R (R Z4909 u78 78) u84 84),Z882,Z882⟩,⟨Z1931,(R (R Z5382 u90 90) u107 107),Z1931,Z1931⟩,⟨(R u121 Z2957 121),(R Z6862 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4036 u12 12) u76 76),Z7648,(R (R Z4036 u12 12) u76 76),(R (R Z4036 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4420 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1205 u56 56),(R (R Z5071 u84 84) u86 86),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2247,(R Z5586 u93 93),Z2247,Z2247⟩,⟨Z3454,Z7059,Z3454,Z3454⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u96 Z1586 96),(R Z5177 u84 84),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z5790 u107 107),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3670,Z7241,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4844 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1787,(R Z5297 u86 86),Z1787,Z1787⟩,⟨Z2738,(R Z6760 u68 68),Z2738,Z2738⟩,⟨Z3864,Z7509,Z3864,Z3864⟩⟩,⟨⟨Z943,(R (R Z4933 u78 78) u86 86),Z943,Z943⟩,⟨(R u7 Z1990 7),(R Z5407 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),Z6891,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4116 u78 78),Z7741,(R Z4116 u78 78),(R Z4116 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4168 u84 84),Z7799,(R u1 Z12 1)⟩,⟨Z1025,(R (R Z4967 u78 78) u93 93),Z1025,Z1025⟩,⟨Z2083,Z5468,Z2083,Z2083⟩,⟨(R (R Z3259 u125 125) u128 128),Z6928,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z268,Z4583,Z268,Z268⟩,⟨Z1349,(R (R Z5103 u84 84) u93 93),Z1349,Z1349⟩,⟨Z2310,(R Z5675 u107 107),Z2310,Z2310⟩,⟨Z3527,Z7096,Z3527,Z3527⟩⟩,⟨⟨Z457,(R (R (R Z4777 u12 12) u76 76) u86 86),Z457,Z457⟩,⟨(R u1 Z1672 1),(R (R Z5207 u86 86) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5837,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3725,Z7300,Z3725,Z3725⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R (R Z4869 u12 12) u76 76) u107 107),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R Z1839 u52 52),(R (R Z5333 u90 90) u93 93),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2849 u56 56),(R Z6807 u68 68),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨(R (R (R Z3988 u12 12) u76 76) u90 90),Z7561,(R (R (R Z3988 u12 12) u76 76) u90 90),(R (R (R Z3988 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4247 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5013 u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5522 u93 93),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3341,Z6961,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z318 71),Z4668,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1386,(R Z5134 u84 84),Z1386,Z1386⟩,⟨Z2407,Z5694,Z2407,Z2407⟩,⟨Z3574,Z7134,Z3574,Z3574⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4795 u12 12) u76 76) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1731,(R Z5248 u86 86),Z1731,Z1731⟩,⟨(R u116 Z2642 116),(R Z6720 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3780,Z7398,Z3780,Z3780⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4890 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,(R Z5366 u90 90),Z1902,Z1902⟩,⟨Z2877,(R Z6842 u68 68),Z2877,Z2877⟩,⟨(R (R Z4018 u12 12) u76 76),Z7605,(R (R Z4018 u12 12) u76 76),(R (R Z4018 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4342,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z5057 u84 84) u86 86) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2198,(R (R Z5553 u93 93) u107 107),Z2198,Z2198⟩,⟨Z3390,(R Z7011 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z4737 u12 12) u76 76) u78 78) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1458,(R (R Z5159 u84 84) u107 107),Z1458,Z1458⟩,⟨(R Z2450 u107 107),(R Z5759 u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3642,Z7175,Z3642,Z3642⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z4818 u12 12) u76 76) u93 93),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1759,(R (R Z5278 u86 86) u107 107),Z1759,Z1759⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z6743 u68 68) u104 104),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3825,(R Z7463 u104 104),Z3825,Z3825⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z4915 u78 78) u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1957,(R (R Z5388 u90 90) u107 107),Z1957,Z1957⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6868 u68 68),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨(R (R Z4047 u12 12) u76 76),Z7690,(R (R Z4047 u12 12) u76 76),(R (R Z4047 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4476,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R Z5076 u84 84) u90 90),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2254,Z5656,Z2254,Z2254⟩,⟨Z3471,Z7068,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1598,(R Z5183 u84 84),Z1598,Z1598⟩,⟨Z2507,(R Z5798 u107 107),Z2507,Z2507⟩,⟨Z3689,(R Z7252 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4849 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1813 u107 107),(R Z5309 u86 86),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6769 u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3881,Z7519,Z3881,Z3881⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4940 u78 78) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1996 7),(R Z5419 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),Z6895,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R Z4127 u84 84) u90 90),(R Z7749 u104 104),(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4183 u84 84),(R Z7826 u104 104),(R u1 Z16 1)⟩,⟨Z1046,(R Z4991 u78 78),Z1046,Z1046⟩,⟨(R u57 Z2095 57),(R Z5479 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6934,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z286,(R Z4598 u107 107),Z286,Z286⟩,⟨Z1365,(R (R Z5108 u84 84) u93 93),Z1365,Z1365⟩,⟨(R (R Z2320 u46 46) u61 61),Z5680,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3545,(R Z7102 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4782 u12 12) u76 76) u86 86),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u65 Z1695 65),(R (R Z5213 u86 86) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2589 116),Z5846,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3737,Z7309,Z3737,Z3737⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R (R (R Z4874 u12 12) u76 76) u107 107),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R u116 Z1852 116),(R (R Z5339 u90 90) u93 93),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u120 Z2853 120),(R (R Z6813 u68 68) u104 104),(R u120 Z2853 120),(R u120 Z2853 120)⟩,⟨(R (R (R Z3995 u12 12) u76 76) u93 93),Z7578,(R (R (R Z3995 u12 12) u76 76) u93 93),(R (R (R Z3995 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4256 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1132 7),(R (R Z5022 u78 78) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2164,(R Z5526 u93 93),Z2164,Z2164⟩,⟨Z3355,Z6976,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z322 71),Z4679,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1390,(R Z5141 u84 84),Z1390,Z1390⟩,⟨Z2423,Z5701,Z2423,Z2423⟩,⟨Z3593,Z7145,Z3593,Z3593⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4801 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1740,(R Z5252 u86 86),Z1740,Z1740⟩,⟨(R u116 Z2646 116),(R Z6731 u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3786,Z7408,Z3786,Z3786⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4896 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,(R Z5372 u90 90),Z1919,Z1919⟩,⟨(R u57 Z2940 57),(R Z6847 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4023 u12 12) u76 76),Z7614,(R (R Z4023 u12 12) u76 76),(R (R Z4023 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4356,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1171 71),(R (R Z5062 u84 84) u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,(R Z5566 u93 93),Z2207,Z2207⟩,⟨Z3425,Z7046,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4743 u12 12) u76 76) u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5167 u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2454,Z5769,Z2454,Z2454⟩,⟨Z3649,Z7204,Z3649,Z3649⟩⟩,⟨⟨Z654,(R (R (R Z4822 u12 12) u76 76) u93 93),Z654,Z654⟩,⟨Z1763,(R (R Z5284 u86 86) u107 107),Z1763,Z1763⟩,⟨(R u116 Z2700 116),(R Z6748 u68 68),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3837,Z7491,Z3837,Z3837⟩⟩,⟨⟨Z917,(R (R (R Z4921 u78 78) u86 86) u90 90),Z917,Z917⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R Z5392 u90 90),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R u57 Z3021 57),(R Z6880 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4076 u78 78),(R Z7713 u104 104),(R Z4076 u78 78),(R Z4076 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4524,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1245 57),(R (R Z5080 u84 84) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2267 u12 12),Z5661,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3498,Z7073,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5192 u84 84),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u57 Z2522 57),(R Z5807 u107 107),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3694,Z7261,Z3694,Z3694⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4854 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1817 u107 107),(R Z5316 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2761,(R Z6782 u68 68),Z2761,Z2761⟩,⟨Z3931,(R Z7526 u104 104),Z3931,Z3931⟩⟩,⟨⟨Z972,(R (R Z4945 u78 78) u90 90),Z972,Z972⟩,⟨(R u71 Z2019 71),Z5444,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3095 u52 52) u58 58),Z6900,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩,⟨(R Z4132 u84 84),(R Z7754 u104 104),(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4208 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1072 u86 86),(R Z4995 u78 78),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2115 121),Z5489,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3318,(R Z6941 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4636,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1375,(R (R Z5114 u84 84) u93 93),Z1375,Z1375⟩,⟨(R (R Z2342 u110 110) u125 125),Z5685,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3551,Z7119,Z3551,Z3551⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z4787 u12 12) u76 76) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1703 65),(R (R Z5223 u86 86) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z5868,Z2613,Z2613⟩,⟨Z3750,Z7328,Z3750,Z3750⟩⟩,⟨⟨Z811,(R (R Z4881 u12 12) u76 76),Z811,Z811⟩,⟨Z1879,(R Z5355 u90 90),Z1879,Z1879⟩,⟨(R u120 Z2858 120),(R Z6829 u68 68),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R (R Z4006 u12 12) u76 76),Z7589,(R (R Z4006 u12 12) u76 76),(R (R Z4006 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4283 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1141 7),(R Z5034 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5531 u93 93),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3373,Z6992,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z327 71),Z4702,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1394,(R Z5149 u84 84),Z1394,Z1394⟩,⟨Z2430,(R Z5718 u107 107),Z2430,Z2430⟩,⟨Z3610,Z7154,Z3610,Z3610⟩⟩,⟨⟨Z599,(R (R Z4806 u12 12) u76 76),Z599,Z599⟩,⟨Z1749,(R Z5266 u86 86),Z1749,Z1749⟩,⟨Z2651,(R Z6735 u68 68),Z2651,Z2651⟩,⟨Z3803,(R Z7418 u104 104),Z3803,Z3803⟩⟩,⟨⟨Z875,(R (R Z4903 u12 12) u76 76),Z875,Z875⟩,⟨Z1923,(R Z5376 u90 90),Z1923,Z1923⟩,⟨(R u57 Z2947 57),(R Z6856 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4028 u12 12) u76 76),Z7633,(R (R Z4028 u12 12) u76 76),(R (R Z4028 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4407 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1177,(R (R Z5066 u84 84) u86 86),Z1177,Z1177⟩,⟨Z2242,(R Z5573 u93 93),Z2242,Z2242⟩,⟨Z3441,Z7055,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4747 u12 12) u76 76) u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1577 u32 32),(R Z5172 u84 84),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2463,Z5778,Z2463,Z2463⟩,⟨Z3658,Z7217,Z3658,Z3658⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4839 u12 12) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1768,(R Z5291 u86 86),Z1768,Z1768⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6754 u68 68),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3858,Z7498,Z3858,Z3858⟩⟩,⟨⟨Z935,(R (R Z4927 u78 78) u86 86),Z935,Z935⟩,⟨(R u7 Z1981 7),(R Z5398 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),Z6887,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4096 u78 78),Z7727,(R Z4096 u78 78),(R Z4096 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4548,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5084 u84 84) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2285,Z5665,Z2285,Z2285⟩,⟨Z3505,Z7082,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z5197 u86 86) u90 90),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R u121 Z2542 121),(R Z5813 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3710,Z7274,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4860 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1822,(R Z5321 u90 90),Z1822,Z1822⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6793 u68 68),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨(R (R (R Z3975 u12 12) u76 76) u78 78),Z7536,(R (R (R Z3975 u12 12) u76 76) u78 78),(R (R (R Z3975 u12 12) u76 76) u78 78)⟩⟩,⟨⟨Z978,(R (R Z4952 u78 78) u93 93),Z978,Z978⟩,⟨Z2035,Z5448,Z2035,Z2035⟩,⟨Z3211,Z6918,Z3211,Z3211⟩,⟨(R Z4144 u84 84),Z7763,(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4162 u84 84),(R Z7787 u104 104),(R u1 Z5 1)⟩,⟨(R Z992 u52 52),(R Z4959 u78 78),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R Z2053 u56 56),(R Z5464 u107 107),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3256,Z6923,Z3256,Z3256⟩⟩,⟨⟨Z263,Z4568,Z263,Z263⟩,⟨Z1341,(R Z5095 u84 84),Z1341,Z1341⟩,⟨(R (R Z2293 u76 76) u107 107),Z5671,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3521,(R Z7090 u104 104),Z3521,Z3521⟩⟩,⟨⟨Z436,(R (R (R Z4772 u12 12) u76 76) u86 86),Z436,Z436⟩,⟨Z1659,(R (R Z5202 u86 86) u90 90),Z1659,Z1659⟩,⟨Z2556,Z5822,Z2556,Z2556⟩,⟨Z3718,Z7295,Z3718,Z3718⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4866 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1831,(R (R Z5330 u90 90) u93 93),Z1831,Z1831⟩,⟨Z2837,(R (R Z6801 u68 68) u104 104),Z2837,Z2837⟩,⟨(R (R (R Z3983 u12 12) u76 76) u86 86),Z7549,(R (R (R Z3983 u12 12) u76 76) u86 86),(R (R (R Z3983 u12 12) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4227 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1082,(R Z5001 u78 78),Z1082,Z1082⟩,⟨(R Z2131 u107 107),Z5502,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3327,Z6951,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z315 7),Z4654,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1381,(R Z5131 u84 84),Z1381,Z1381⟩,⟨Z2401,Z5691,Z2401,Z2401⟩,⟨Z3569,Z7130,Z3569,Z3569⟩⟩,⟨⟨Z512,(R (R (R Z4792 u12 12) u76 76) u90 90),Z512,Z512⟩,⟨Z1724,(R (R Z5231 u86 86) u93 93),Z1724,Z1724⟩,⟨(R Z2637 u52 52),(R Z6717 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3775,Z7359,Z3775,Z3775⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4887 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1898,(R Z5362 u90 90),Z1898,Z1898⟩,⟨Z2866,(R Z6839 u68 68),Z2866,Z2866⟩,⟨(R (R (R Z4014 u12 12) u76 76) u107 107),Z7594,(R (R (R Z4014 u12 12) u76 76) u107 107),(R (R (R Z4014 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4328,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1149 7),(R Z5041 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2191,(R Z5545 u93 93),Z2191,Z2191⟩,⟨Z3385,Z7000,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R (R Z4734 u12 12) u76 76) u78 78) u86 86),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1419 u12 12) u32 32),(R Z5156 u84 84),(R (R Z1419 u12 12) u32 32),(R (R Z1419 u12 12) u32 32)⟩,⟨Z2443,(R Z5754 u107 107),Z2443,Z2443⟩,⟨Z3633,(R Z7166 u104 104),Z3633,Z3633⟩⟩,⟨⟨Z625,(R (R (R Z4814 u12 12) u76 76) u93 93),Z625,Z625⟩,⟨Z1756,(R Z5272 u86 86),Z1756,Z1756⟩,⟨Z2658,(R Z6740 u68 68),Z2658,Z2658⟩,⟨Z3821,(R Z7448 u104 104),Z3821,Z3821⟩⟩,⟨⟨Z889,(R (R Z4910 u78 78) u84 84),Z889,Z889⟩,⟨Z1937,(R (R Z5383 u90 90) u107 107),Z1937,Z1937⟩,⟨(R u121 Z2961 121),(R (R Z6864 u68 68) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4042 u12 12) u76 76),(R Z7662 u104 104),(R (R Z4042 u12 12) u76 76),(R (R Z4042 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4472,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z5072 u84 84) u86 86),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2248,Z5653,Z2248,Z2248⟩,⟨Z3456,Z7061,Z3456,Z3456⟩⟩,⟨⟨Z387,(R (R (R Z4753 u12 12) u76 76) u84 84),Z387,Z387⟩,⟨(R u96 Z1588 96),(R Z5178 u84 84),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5794 u107 107),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3672,(R Z7243 u104 104),Z3672,Z3672⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4845 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1788,(R Z5302 u86 86),Z1788,Z1788⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6761 u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3866,Z7512,Z3866,Z3866⟩⟩,⟨⟨Z958,(R (R Z4936 u78 78) u86 86),Z958,Z958⟩,⟨(R u7 Z1992 7),(R Z5411 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),Z6892,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4120 u78 78),Z7742,(R Z4120 u78 78),(R Z4120 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4170 u84 84),Z7804,(R u1 Z13 1)⟩,⟨Z1028,(R (R Z4972 u78 78) u93 93),Z1028,Z1028⟩,⟨(R u57 Z2086 57),(R Z5474 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6931,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z269,Z4584,Z269,Z269⟩,⟨Z1358,(R (R Z5104 u84 84) u93 93),Z1358,Z1358⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5676 u107 107),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3528,Z7097,Z3528,Z3528⟩⟩,⟨⟨Z459,(R (R (R Z4778 u12 12) u76 76) u86 86),Z459,Z459⟩,⟨(R u65 Z1689 65),(R (R Z5208 u86 86) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z5838,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3729,(R Z7302 u104 104),Z3729,Z3729⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4870 u12 12) u76 76) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1842 u52 52),(R (R Z5334 u90 90) u93 93),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2850 u56 56),(R Z6808 u68 68),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R (R Z3990 u12 12) u76 76),Z7565,(R (R Z3990 u12 12) u76 76),(R (R Z3990 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4248 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5014 u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5523 u93 93) u107 107),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3351,Z6967,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z319 71),Z4670,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1387,(R Z5136 u84 84),Z1387,Z1387⟩,⟨Z2408,Z5696,Z2408,Z2408⟩,⟨Z3585,Z7138,Z3585,Z3585⟩⟩,⟨⟨Z519,(R (R (R Z4797 u12 12) u76 76) u90 90),Z519,Z519⟩,⟨Z1734,(R (R Z5249 u86 86) u107 107),Z1734,Z1734⟩,⟨(R u116 Z2643 116),(R Z6721 u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3782,Z7400,Z3782,Z3782⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4892 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1903,(R Z5367 u90 90),Z1903,Z1903⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z6843 u68 68) u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨(R (R Z4019 u12 12) u76 76),(R Z7607 u104 104),(R (R Z4019 u12 12) u76 76),(R (R Z4019 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4344,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1165 71),(R (R Z5058 u84 84) u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2200,(R (R Z5557 u93 93) u107 107),Z2200,Z2200⟩,⟨Z3413,Z7012,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4739 u12 12) u76 76) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1461,(R (R Z5163 u84 84) u107 107),Z1461,Z1461⟩,⟨Z2451,(R Z5760 u107 107),Z2451,Z2451⟩,⟨Z3644,Z7185,Z3644,Z3644⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z4819 u12 12) u76 76) u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1760,(R (R Z5279 u86 86) u107 107),Z1760,Z1760⟩,⟨(R u116 Z2694 116),(R Z6744 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3830,(R Z7469 u104 104),Z3830,Z3830⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4916 u78 78) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R Z5389 u90 90) u107 107),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨Z3018,(R (R Z6874 u68 68) u104 104),Z3018,Z3018⟩,⟨(R (R Z4048 u12 12) u76 76),Z7693,(R (R Z4048 u12 12) u76 76),(R (R Z4048 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z164,Z4492,Z164,Z164⟩,⟨Z1235,(R (R Z5077 u84 84) u90 90),Z1235,Z1235⟩,⟨Z2256,Z5657,Z2256,Z2256⟩,⟨Z3472,Z7069,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1605 u93 93),(R Z5185 u84 84),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u57 Z2509 57),(R Z5800 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3690,Z7253,Z3690,Z3690⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4850 u12 12) u76 76) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1814,(R Z5312 u86 86),Z1814,Z1814⟩,⟨(R Z2745 u61 61),(R Z6770 u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R (R Z3895 u12 12) u76 76),Z7522,(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z4941 u78 78) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1997 7),(R Z5421 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3069 u107 107),(R Z6896 u104 104),(R Z3069 u107 107),(R Z3069 u107 107)⟩,⟨(R (R Z4128 u84 84) u90 90),Z7750,(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4184 u84 84),Z7827,(R u1 Z17 1)⟩,⟨Z1047,(R Z4992 u78 78),Z1047,Z1047⟩,⟨(R u57 Z2097 57),(R Z5480 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6936,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4602 u107 107),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1369,(R (R Z5109 u84 84) u93 93),Z1369,Z1369⟩,⟨Z2332,Z5681,Z2332,Z2332⟩,⟨Z3546,Z7103,Z3546,Z3546⟩⟩,⟨⟨(R Z466 u12 12),(R (R (R Z4783 u12 12) u76 76) u86 86),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u65 Z1698 65),(R Z5214 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2590 116),Z5849,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3738,Z7317,Z3738,Z3738⟩⟩,⟨⟨(R u96 Z794 96),(R (R (R Z4875 u12 12) u76 76) u107 107),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u116 Z1858 116),(R Z5352 u90 90),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u120 Z2854 120),(R Z6814 u68 68),(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨(R (R (R Z3996 u12 12) u76 76) u93 93),Z7581,(R (R (R Z3996 u12 12) u76 76) u93 93),(R (R (R Z3996 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4259 u90 90) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1135 7),(R (R Z5023 u78 78) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2166,(R Z5527 u93 93),Z2166,Z2166⟩,⟨Z3357,(R Z6977 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z324 71),Z4687,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1391,(R Z5142 u84 84),Z1391,Z1391⟩,⟨Z2425,Z5703,Z2425,Z2425⟩,⟨Z3594,(R Z7147 u104 104),Z3594,Z3594⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4803 u12 12) u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1743,(R Z5253 u86 86),Z1743,Z1743⟩,⟨(R u116 Z2647 116),(R Z6732 u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3787,Z7412,Z3787,Z3787⟩⟩,⟨⟨Z859,(R (R Z4897 u12 12) u76 76),Z859,Z859⟩,⟨Z1920,(R (R Z5373 u90 90) u107 107),Z1920,Z1920⟩,⟨(R u57 Z2941 57),(R Z6849 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4024 u12 12) u76 76),Z7615,(R (R Z4024 u12 12) u76 76),(R (R Z4024 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4368,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u71 Z1172 71),(R (R Z5063 u84 84) u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2209,(R Z5568 u93 93),Z2209,Z2209⟩,⟨Z3427,(R Z7048 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4744 u12 12) u76 76) u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1553,(R Z5168 u84 84),Z1553,Z1553⟩,⟨Z2459,Z5770,Z2459,Z2459⟩,⟨Z3651,Z7207,Z3651,Z3651⟩⟩,⟨⟨Z657,(R (R (R Z4824 u12 12) u76 76) u93 93),Z657,Z657⟩,⟨Z1764,(R Z5285 u86 86),Z1764,Z1764⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6750 u68 68),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3840,Z7493,Z3840,Z3840⟩⟩,⟨⟨Z922,(R (R Z4922 u78 78) u86 86),Z922,Z922⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5395 u90 90),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z3022 57),Z6884,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4080 u78 78),Z7714,(R Z4080 u78 78),(R Z4080 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4532,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5081 u84 84) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2279,Z5662,Z2279,Z2279⟩,⟨Z3500,Z7075,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1637 96),(R (R Z5193 u86 86) u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 Z2535 121),(R Z5809 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3696,Z7262,Z3696,Z3696⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4857 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1818,(R Z5317 u90 90),Z1818,Z1818⟩,⟨Z2764,(R Z6783 u68 68),Z2764,Z2764⟩,⟨(R Z3939 u107 107),Z7527,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨Z973,(R (R Z4946 u78 78) u90 90),Z973,Z973⟩,⟨(R u71 Z2021 71),(R Z5445 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z3106 116),Z6901,(R u116 Z3106 116),(R u116 Z3106 116)⟩,⟨(R (R Z4135 u84 84) u93 93),Z7758,(R (R Z4135 u84 84) u93 93),(R (R Z4135 u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4212 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z4996 u78 78),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 Z2117 121),Z5490,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,Z6942,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z304 7),Z4644,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1376,(R Z5127 u84 84),Z1376,Z1376⟩,⟨(R (R Z2344 u110 110) u125 125),Z5686,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3563,Z7121,Z3563,Z3563⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4788 u12 12) u76 76) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1704 65),(R (R Z5224 u86 86) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2625,Z5871,Z2625,Z2625⟩,⟨Z3754,Z7329,Z3754,Z3754⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4882 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,(R Z5356 u90 90),Z1893,Z1893⟩,⟨(R u120 Z2859 120),(R Z6831 u68 68),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨(R (R Z4008 u12 12) u76 76),Z7590,(R (R Z4008 u12 12) u76 76),(R (R Z4008 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4288 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1143 7),(R Z5036 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5536 u93 93),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3375,Z6993,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z329 71),Z4715,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1396,(R Z5150 u84 84),Z1396,Z1396⟩,⟨Z2431,Z5732,Z2431,Z2431⟩,⟨Z3611,Z7157,Z3611,Z3611⟩⟩,⟨⟨Z609,(R (R Z4807 u12 12) u76 76),Z609,Z609⟩,⟨Z1750,(R (R Z5268 u86 86) u107 107),Z1750,Z1750⟩,⟨Z2652,(R Z6736 u68 68),Z2652,Z2652⟩,⟨Z3805,Z7419,Z3805,Z3805⟩⟩,⟨⟨Z877,(R (R (R Z4904 u78 78) u84 84) u86 86),Z877,Z877⟩,⟨Z1924,(R Z5377 u90 90),Z1924,Z1924⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6858 u68 68) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4030 u12 12) u76 76),Z7639,(R (R Z4030 u12 12) u76 76),(R (R Z4030 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4408 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,(R (R Z5067 u84 84) u86 86),Z1182,Z1182⟩,⟨Z2243,(R Z5576 u93 93),Z2243,Z2243⟩,⟨Z3443,Z7056,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4749 u12 12) u76 76) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1578 u32 32),(R Z5173 u84 84),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2472,Z5782,Z2472,Z2472⟩,⟨Z3661,(R Z7222 u104 104),Z3661,Z3661⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4840 u12 12) u76 76) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1770,(R Z5292 u86 86),Z1770,Z1770⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6756 u68 68),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3859,Z7502,Z3859,Z3859⟩⟩,⟨⟨Z938,(R (R (R Z4928 u78 78) u86 86) u107 107),Z938,Z938⟩,⟨(R u7 Z1984 7),(R Z5401 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),Z6888,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4108 u78 78),Z7734,(R Z4108 u78 78),(R Z4108 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4552,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5087 u84 84) u90 90),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2289 u107 107),Z5666,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3506,Z7084,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4767 u12 12) u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R Z5198 u86 86) u90 90),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u121 Z2544 121),(R Z5816 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3712,Z7275,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4861 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1823,(R Z5322 u90 90),Z1823,Z1823⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6794 u68 68),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨(R (R (R Z3976 u12 12) u76 76) u78 78),Z7542,(R (R (R Z3976 u12 12) u76 76) u78 78),(R (R (R Z3976 u12 12) u76 76) u78 78)⟩⟩,⟨⟨Z981,(R Z4954 u78 78),Z981,Z981⟩,⟨Z2041,Z5449,Z2041,Z2041⟩,⟨(R u64 Z3220 64),Z6919,(R u64 Z3220 64),(R u64 Z3220 64)⟩,⟨(R Z4148 u84 84),Z7765,(R Z4148 u84 84),(R Z4148 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4163 u84 84),Z7791,(R u1 Z6 1)⟩,⟨(R Z994 u52 52),(R Z4960 u78 78),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R Z2054 u56 56),Z5466,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3257,Z6925,Z3257,Z3257⟩⟩,⟨⟨Z266,Z4570,Z266,Z266⟩,⟨Z1346,(R Z5096 u84 84),Z1346,Z1346⟩,⟨(R Z2294 u76 76),(R Z5672 u107 107),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3522,Z7091,Z3522,Z3522⟩⟩,⟨⟨Z440,(R (R (R Z4774 u12 12) u76 76) u86 86),Z440,Z440⟩,⟨(R u1 Z1663 1),(R (R Z5203 u86 86) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z5826,Z2560,Z2560⟩,⟨Z3719,Z7297,Z3719,Z3719⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4867 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1833,(R (R (R Z5331 u90 90) u93 93) u107 107),Z1833,Z1833⟩,⟨Z2838,(R Z6802 u68 68),Z2838,Z2838⟩,⟨(R (R (R Z3984 u12 12) u76 76) u86 86),(R Z7557 u104 104),(R (R (R Z3984 u12 12) u76 76) u86 86),(R (R (R Z3984 u12 12) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4232 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1088,(R Z5010 u78 78),Z1088,Z1088⟩,⟨Z2136,Z5504,Z2136,Z2136⟩,⟨Z3328,Z6952,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z316 7),Z4660,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1384,(R Z5132 u84 84),Z1384,Z1384⟩,⟨Z2402,Z5692,Z2402,Z2402⟩,⟨Z3570,(R Z7132 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4793 u12 12) u76 76) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1726,(R (R Z5234 u86 86) u93 93),Z1726,Z1726⟩,⟨(R Z2638 u52 52),(R Z6718 u68 68),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3776,(R Z7372 u104 104),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4888 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1899,(R Z5363 u90 90),Z1899,Z1899⟩,⟨Z2868,(R Z6840 u68 68),Z2868,Z2868⟩,⟨(R (R (R Z4015 u12 12) u76 76) u107 107),Z7596,(R (R (R Z4015 u12 12) u76 76) u107 107),(R (R (R Z4015 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4334 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1158 71),(R Z5052 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2194,(R Z5550 u93 93),Z2194,Z2194⟩,⟨Z3386,Z7001,Z3386,Z3386⟩⟩,⟨⟨Z334,(R (R (R (R Z4735 u12 12) u76 76) u78 78) u90 90),Z334,Z334⟩,⟨(R u96 Z1427 96),(R (R Z5157 u84 84) u107 107),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2448 u107 107),(R Z5756 u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3635,Z7173,Z3635,Z3635⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R Z4816 u12 12) u76 76) u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1757,(R Z5273 u86 86),Z1757,Z1757⟩,⟨Z2659,(R Z6741 u68 68),Z2659,Z2659⟩,⟨Z3823,Z7457,Z3823,Z3823⟩⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z4912 u78 78) u84 84) u107 107),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5384 u90 90) u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),(R Z6865 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4044 u12 12) u76 76),Z7669,(R (R Z4044 u12 12) u76 76),(R (R Z4044 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z160,Z4473,Z160,Z160⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5073 u84 84) u90 90),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2250,(R Z5654 u107 107),Z2250,Z2250⟩,⟨Z3469,(R Z7063 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1589 96),(R Z5179 u84 84),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z5796 u107 107),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3675,Z7245,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4847 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1790,(R Z5303 u86 86),Z1790,Z1790⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6764 u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3868,Z7515,Z3868,Z3868⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4937 u78 78) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5413 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3055 121),Z6893,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R (R Z4123 u84 84) u86 86),(R Z7743 u104 104),(R (R Z4123 u84 84) u86 86),(R (R Z4123 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4172 u84 84),(R Z7808 u104 104),(R u1 Z14 1)⟩,⟨Z1032,(R (R Z4973 u78 78) u93 93),Z1032,Z1032⟩,⟨(R u57 Z2089 57),(R Z5475 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6932,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z270,Z4588,Z270,Z270⟩,⟨Z1361,(R (R Z5105 u84 84) u93 93),Z1361,Z1361⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5678 u107 107),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3531,Z7098,Z3531,Z3531⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4779 u12 12) u76 76) u86 86),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5210 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5839,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3733,Z7303,Z3733,Z3733⟩⟩,⟨⟨(R Z782 u32 32),(R (R (R Z4871 u12 12) u76 76) u107 107),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1846,(R (R Z5336 u90 90) u93 93),Z1846,Z1846⟩,⟨Z2851,(R Z6810 u68 68),Z2851,Z2851⟩,⟨(R (R Z3992 u12 12) u76 76),Z7568,(R (R Z3992 u12 12) u76 76),(R (R Z3992 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4252 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5015 u78 78),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5524 u93 93),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3352,Z6972,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z320 71),Z4671,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1388,(R Z5137 u84 84),Z1388,Z1388⟩,⟨Z2411,Z5697,Z2411,Z2411⟩,⟨Z3589,(R Z7140 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z531,(R (R (R Z4798 u12 12) u76 76) u90 90),Z531,Z531⟩,⟨Z1735,(R Z5250 u86 86),Z1735,Z1735⟩,⟨(R u116 Z2644 116),(R Z6724 u68 68),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3783,Z7401,Z3783,Z3783⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4893 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1905,(R Z5368 u90 90),Z1905,Z1905⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z6844 u68 68),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨(R (R Z4020 u12 12) u76 76),Z7608,(R (R Z4020 u12 12) u76 76),(R (R Z4020 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4347,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z5059 u84 84) u86 86) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2204,(R Z5560 u93 93),Z2204,Z2204⟩,⟨Z3415,Z7018,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4741 u12 12) u76 76) u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5164 u84 84) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2452 u107 107),Z5766,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3645,Z7195,Z3645,Z3645⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4820 u12 12) u76 76) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1761,(R (R Z5280 u86 86) u107 107),Z1761,Z1761⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6745 u68 68),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3833,Z7470,Z3833,Z3833⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z4919 u78 78) u84 84),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5390 u90 90),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u57 Z3019 57),(R (R Z6877 u68 68) u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4052 u78 78) u84 84),Z7696,(R (R Z4052 u78 78) u84 84),(R (R Z4052 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4508,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u57 Z1239 57),(R (R Z5078 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2259,Z5658,Z2259,Z2259⟩,⟨Z3475,Z7070,Z3475,Z3475⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5186 u84 84),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R u57 Z2512 57),(R Z5802 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3691,Z7254,Z3691,Z3691⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4852 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1815 u107 107),(R (R Z5313 u90 90) u93 93),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2757,(R Z6779 u68 68),Z2757,Z2757⟩,⟨(R Z3903 u84 84),Z7523,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩,⟨⟨Z969,(R (R Z4942 u78 78) u90 90),Z969,Z969⟩,⟨(R u71 Z2016 71),(R Z5424 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,Z6897,Z3071,Z3071⟩,⟨(R Z4130 u84 84),Z7751,(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4187 u84 84),(R Z7845 u104 104),(R u1 Z18 1)⟩,⟨Z1049,(R (R Z4993 u78 78) u107 107),Z1049,Z1049⟩,⟨(R u57 Z2099 57),Z5486,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6937,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4616 u107 107),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1372,(R (R Z5110 u84 84) u93 93),Z1372,Z1372⟩,⟨Z2334,Z5682,Z2334,Z2334⟩,⟨Z3547,Z7108,Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z4784 u12 12) u76 76) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1700 65),(R Z5215 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2602 116),Z5852,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3739,Z7322,Z3739,Z3739⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4876 u12 12) u76 76),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5353 u90 90),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u120 Z2855 120),(R Z6815 u68 68),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨(R (R Z4002 u12 12) u76 76),Z7584,(R (R Z4002 u12 12) u76 76),(R (R Z4002 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z35,(R Z4272 u90 90),Z35,Z35⟩,⟨(R u7 Z1137 7),(R (R Z5027 u78 78) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2171,(R Z5528 u93 93),Z2171,Z2171⟩,⟨Z3359,Z6978,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z325 71),Z4688,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1392,(R Z5146 u84 84),Z1392,Z1392⟩,⟨Z2426,Z5704,Z2426,Z2426⟩,⟨Z3595,Z7152,Z3595,Z3595⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z4804 u12 12) u76 76) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1744,(R Z5254 u86 86),Z1744,Z1744⟩,⟨(R u116 Z2648 116),(R Z6733 u68 68),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3789,Z7413,Z3789,Z3789⟩⟩,⟨⟨Z864,(R (R Z4899 u12 12) u76 76),Z864,Z864⟩,⟨Z1921,(R Z5374 u90 90),Z1921,Z1921⟩,⟨(R u57 Z2945 57),(R (R Z6851 u68 68) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4026 u12 12) u76 76),(R Z7623 u104 104),(R (R Z4026 u12 12) u76 76),(R (R Z4026 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z88,(R Z4376 u93 93),Z88,Z88⟩,⟨(R u71 Z1174 71),(R (R (R Z5064 u84 84) u86 86) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2210,(R Z5571 u93 93),Z2210,Z2210⟩,⟨Z3428,Z7049,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4745 u12 12) u76 76) u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1566,(R Z5170 u84 84),Z1566,Z1566⟩,⟨Z2461,Z5772,Z2461,Z2461⟩,⟨Z3653,Z7212,Z3653,Z3653⟩⟩,⟨⟨Z663,(R (R (R Z4825 u12 12) u76 76) u93 93),Z663,Z663⟩,⟨Z1765,(R Z5287 u86 86),Z1765,Z1765⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6751 u68 68),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3841,Z7494,Z3841,Z3841⟩⟩,⟨⟨Z924,(R (R Z4925 u78 78) u86 86),Z924,Z924⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R Z5396 u90 90),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨(R u57 Z3029 57),Z6885,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4084 u78 78),Z7715,(R Z4084 u78 78),(R Z4084 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4540,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1276 121),(R (R Z5082 u84 84) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2280,(R Z5663 u107 107),Z2280,Z2280⟩,⟨Z3501,(R Z7077 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1638 96),(R (R (R Z5194 u86 86) u90 90) u93 93),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 Z2538 121),(R Z5810 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3707,(R Z7267 u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4858 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1819,(R (R Z5318 u90 90) u107 107),Z1819,Z1819⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6786 u68 68),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3947,Z7528,Z3947,Z3947⟩⟩,⟨⟨Z975,(R (R Z4950 u78 78) u90 90),Z975,Z975⟩,⟨(R u71 Z2022 71),Z5446,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z3117 116),Z6905,(R u116 Z3117 116),(R u116 Z3117 116)⟩,⟨(R (R Z4136 u84 84) u93 93),(R Z7759 u104 104),(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4214 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z4997 u78 78),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 Z2119 121),Z5493,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3322,Z6946,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z305 7),Z4648,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1377,(R Z5128 u84 84),Z1377,Z1377⟩,⟨(R (R Z2345 u110 110) u125 125),Z5687,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3564,(R Z7123 u104 104),Z3564,Z3564⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R Z4789 u12 12) u76 76) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1712,(R (R Z5225 u86 86) u93 93),Z1712,Z1712⟩,⟨Z2632,(R Z6713 u68 68),Z2632,Z2632⟩,⟨Z3756,Z7333,Z3756,Z3756⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4883 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,(R Z5357 u90 90),Z1894,Z1894⟩,⟨(R u120 Z2860 120),(R Z6832 u68 68),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨(R (R Z4010 u12 12) u76 76),Z7591,(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4291 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1145 7),(R Z5037 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2186 u122 122),(R Z5540 u93 93),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3380,Z6994,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z330 71),Z4716,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1398,(R Z5151 u84 84),Z1398,Z1398⟩,⟨Z2435,Z5733,Z2435,Z2435⟩,⟨Z3613,(R Z7158 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z615,(R (R Z4809 u12 12) u76 76),Z615,Z615⟩,⟨Z1751,(R Z5269 u86 86),Z1751,Z1751⟩,⟨Z2655,(R Z6737 u68 68),Z2655,Z2655⟩,⟨Z3806,Z7437,Z3806,Z3806⟩⟩,⟨⟨Z878,(R (R (R Z4905 u78 78) u84 84) u90 90),Z878,Z878⟩,⟨Z1925,(R Z5380 u90 90),Z1925,Z1925⟩,⟨(R u121 Z2955 121),(R Z6859 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4031 u12 12) u76 76),Z7643,(R (R Z4031 u12 12) u76 76),(R (R Z4031 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4415 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1194,(R (R Z5068 u84 84) u86 86),Z1194,Z1194⟩,⟨Z2244,(R Z5579 u93 93),Z2244,Z2244⟩,⟨Z3446,Z7057,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4750 u12 12) u76 76) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1584 96),(R Z5174 u84 84),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u64 Z2474 64),Z5785,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3663,Z7223,Z3663,Z3663⟩⟩,⟨⟨Z705,(R (R Z4842 u12 12) u76 76),Z705,Z705⟩,⟨Z1771,(R Z5293 u86 86),Z1771,Z1771⟩,⟨Z2719,(R Z6757 u68 68),Z2719,Z2719⟩,⟨Z3861,Z7504,Z3861,Z3861⟩⟩,⟨⟨Z940,(R (R Z4930 u78 78) u86 86),Z940,Z940⟩,⟨(R u7 Z1986 7),(R Z5402 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),Z6889,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4114 u78 78),Z7737,(R Z4114 u78 78),(R Z4114 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4560,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5088 u84 84) u93 93),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2290 u76 76) u107 107),Z5667,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3512,Z7085,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z4768 u12 12) u76 76) u86 86) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R (R Z5199 u86 86) u90 90) u107 107),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u121 Z2548 121),Z5817,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3713,(R Z7283 u104 104),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4862 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1825,(R Z5326 u90 90),Z1825,Z1825⟩,⟨(R Z2771 u125 125),(R Z6795 u68 68),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨(R (R (R Z3978 u12 12) u76 76) u84 84),Z7543,(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨Z982,(R Z4955 u78 78),Z982,Z982⟩,⟨Z2043,Z5450,Z2043,Z2043⟩,⟨Z3231,Z6920,Z3231,Z3231⟩,⟨(R Z4150 u84 84),(R Z7777 u104 104),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4167 u84 84),(R Z7798 u104 104),(R u1 Z7 1)⟩,⟨Z1023,(R Z4961 u78 78),Z1023,Z1023⟩,⟨(R Z2055 u56 56),Z5467,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6927 u104 104),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z267,Z4576,Z267,Z267⟩,⟨Z1347,(R Z5097 u84 84),Z1347,Z1347⟩,⟨Z2295,(R Z5673 u107 107),Z2295,Z2295⟩,⟨Z3524,Z7092,Z3524,Z3524⟩⟩,⟨⟨Z446,(R (R (R (R Z4775 u12 12) u76 76) u86 86) u107 107),Z446,Z446⟩,⟨(R u1 Z1666 1),(R (R Z5206 u86 86) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5833,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3722,Z7298,Z3722,Z3722⟩⟩,⟨⟨Z758,(R (R (R Z4868 u12 12) u76 76) u107 107),Z758,Z758⟩,⟨Z1836,(R (R Z5332 u90 90) u93 93),Z1836,Z1836⟩,⟨(R Z2848 u56 56),(R Z6803 u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R (R (R Z3986 u12 12) u76 76) u90 90),(R Z7558 u104 104),(R (R (R Z3986 u12 12) u76 76) u90 90),(R (R (R Z3986 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4236 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5012 u78 78) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2151,(R Z5521 u93 93),Z2151,Z2151⟩,⟨Z3333,Z6955,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z317 7),Z4666,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1385,(R Z5133 u84 84),Z1385,Z1385⟩,⟨Z2404,Z5693,Z2404,Z2404⟩,⟨Z3572,Z7133,Z3572,Z3572⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4794 u12 12) u76 76) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1729,(R Z5247 u86 86),Z1729,Z1729⟩,⟨(R u116 Z2640 116),(R Z6719 u68 68),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3778,(R Z7378 u104 104),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4889 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1900,(R (R Z5364 u90 90) u107 107),Z1900,Z1900⟩,⟨Z2869,(R Z6841 u68 68),Z2869,Z2869⟩,⟨(R (R (R Z4016 u12 12) u76 76) u107 107),Z7601,(R (R (R Z4016 u12 12) u76 76) u107 107),(R (R (R Z4016 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4340,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1161 71),(R Z5056 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2196,(R (R Z5552 u93 93) u107 107),Z2196,Z2196⟩,⟨Z3388,Z7005,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4736 u12 12) u76 76) u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5158 u84 84) u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2449 u107 107),(R Z5757 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3641,Z7174,Z3641,Z3641⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R (R Z4817 u12 12) u76 76) u93 93) u107 107),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1758,(R Z5276 u86 86),Z1758,Z1758⟩,⟨Z2665,(R Z6742 u68 68),Z2665,Z2665⟩,⟨Z3824,Z7461,Z3824,Z3824⟩⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z4914 u78 78) u84 84),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5385 u90 90) u107 107),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),(R Z6866 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4046 u12 12) u76 76),Z7688,(R (R Z4046 u12 12) u76 76),(R (R Z4046 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4475,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2253,Z5655,Z2253,Z2253⟩,⟨Z3470,Z7064,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1597,(R Z5182 u84 84),Z1597,Z1597⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z5797 u107 107),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3679,Z7250,Z3679,Z3679⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4848 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,(R Z5308 u86 86),Z1791,Z1791⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6766 u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3875,Z7518,Z3875,Z3875⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z4938 u78 78) u90 90) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1995 7),(R Z5417 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3057 121),Z6894,(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R (R Z4124 u84 84) u86 86),Z7748,(R (R Z4124 u84 84) u86 86),(R (R Z4124 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4176 u84 84),(R Z7823 u104 104),(R u1 Z15 1)⟩,⟨Z1044,(R (R Z4978 u78 78) u93 93),Z1044,Z1044⟩,⟨(R u57 Z2093 57),(R Z5476 u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3263 u125 125),Z6933,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z271,(R Z4594 u107 107),Z271,Z271⟩,⟨Z1363,(R (R (R Z5106 u84 84) u93 93) u107 107),Z1363,Z1363⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5679 u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3534,Z7100,Z3534,Z3534⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4780 u12 12) u76 76) u86 86),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u65 Z1694 65),(R Z5212 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5843,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3735,Z7308,Z3735,Z3735⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R (R Z4872 u12 12) u76 76) u107 107),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u116 Z1847 116),(R (R Z5338 u90 90) u93 93),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 Z2852 120),(R Z6811 u68 68),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨(R (R (R Z3994 u12 12) u76 76) u93 93),Z7569,(R (R (R Z3994 u12 12) u76 76) u93 93),(R (R (R Z3994 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4255 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,(R (R Z5021 u78 78) u107 107),Z1129,Z1129⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5525 u93 93),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3353,Z6973,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z321 71),Z4672,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1389,(R Z5138 u84 84),Z1389,Z1389⟩,⟨Z2413,Z5698,Z2413,Z2413⟩,⟨Z3591,Z7141,Z3591,Z3591⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4799 u12 12) u76 76) u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1738,(R Z5251 u86 86),Z1738,Z1738⟩,⟨(R u116 Z2645 116),(R Z6727 u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3784,Z7407,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4894 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1911,(R Z5371 u90 90),Z1911,Z1911⟩,⟨(R u57 Z2939 57),(R Z6845 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4022 u12 12) u76 76),(R Z7613 u104 104),(R (R Z4022 u12 12) u76 76),(R (R Z4022 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4350,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1169 71),(R (R Z5061 u84 84) u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2206,(R Z5564 u93 93),Z2206,Z2206⟩,⟨Z3422,Z7037,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z4742 u12 12) u76 76) u78 78) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5166 u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2453 u107 107),Z5768,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3647,Z7202,Z3647,Z3647⟩⟩,⟨⟨Z653,(R (R (R Z4821 u12 12) u76 76) u93 93),Z653,Z653⟩,⟨Z1762,(R (R Z5283 u86 86) u107 107),Z1762,Z1762⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6747 u68 68),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3835,Z7490,Z3835,Z3835⟩⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R Z4920 u78 78) u84 84),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5391 u90 90),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z3020 57),(R Z6878 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4064 u78 78),Z7701,(R Z4064 u78 78),(R Z4064 u78 78)⟩⟩⟩,⟨⟨⟨Z194,Z4516,Z194,Z194⟩,⟨(R u57 Z1242 57),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2264 u12 12),Z5659,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3491,Z7072,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5188 u84 84),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u57 Z2518 57),(R Z5803 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3692,Z7258,Z3692,Z3692⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4853 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1816 u107 107),(R Z5315 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2758,(R Z6780 u68 68),Z2758,Z2758⟩,⟨Z3915,Z7524,Z3915,Z3915⟩⟩,⟨⟨Z971,(R (R (R Z4943 u78 78) u90 90) u107 107),Z971,Z971⟩,⟨(R u71 Z2018 71),Z5443,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u64 Z3077 64),Z6898,(R u64 Z3077 64),(R u64 Z3077 64)⟩,⟨(R Z4131 u84 84),Z7753,(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4199 u86 86) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z4994 u78 78),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u57 Z2102 57),Z5488,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3317,Z6939,Z3317,Z3317⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4627,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1373,(R (R Z5113 u84 84) u93 93),Z1373,Z1373⟩,⟨Z2336,Z5683,Z2336,Z2336⟩,⟨Z3550,Z7114,Z3550,Z3550⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u65 Z1701 65),(R Z5216 u86 86),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z5865,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3741,Z7325,Z3741,Z3741⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z4877 u12 12) u76 76),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1871,(R (R Z5354 u90 90) u107 107),Z1871,Z1871⟩,⟨(R u120 Z2856 120),(R Z6818 u68 68),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨(R (R Z4004 u12 12) u76 76),Z7588,(R (R Z4004 u12 12) u76 76),(R (R Z4004 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4279 u90 90) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1139 7),(R (R Z5028 u78 78) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2177,(R Z5530 u93 93),Z2177,Z2177⟩,⟨Z3372,Z6988,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z326 71),Z4691,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1393,(R (R Z5148 u84 84) u107 107),Z1393,Z1393⟩,⟨Z2429,Z5707,Z2429,Z2429⟩,⟨Z3596,(R Z7153 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4805 u12 12) u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1746,(R Z5256 u86 86),Z1746,Z1746⟩,⟨(R u116 Z2649 116),(R Z6734 u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3801,Z7416,Z3801,Z3801⟩⟩,⟨⟨Z866,(R (R Z4900 u12 12) u76 76),Z866,Z866⟩,⟨Z1922,(R Z5375 u90 90),Z1922,Z1922⟩,⟨(R u57 Z2946 57),(R Z6852 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4027 u12 12) u76 76),(R Z7624 u104 104),(R (R Z4027 u12 12) u76 76),(R (R Z4027 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4399 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5065 u84 84) u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2212,(R Z5572 u93 93),Z2212,Z2212⟩,⟨Z3430,Z7054,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4746 u12 12) u76 76) u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1574 u32 32),(R Z5171 u84 84),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u64 Z2462 64),Z5773,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3656,Z7216,Z3656,Z3656⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4838 u12 12) u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1767,(R Z5290 u86 86),Z1767,Z1767⟩,⟨(R u116 Z2706 116),(R Z6753 u68 68),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3854,Z7497,Z3854,Z3854⟩⟩,⟨⟨Z926,(R (R Z4926 u78 78) u86 86),Z926,Z926⟩,⟨Z1977,(R Z5397 u90 90),Z1977,Z1977⟩,⟨(R u57 Z3030 57),Z6886,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4092 u78 78),(R Z7723 u104 104),(R Z4092 u78 78),(R Z4092 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4547,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1277 121),(R (R Z5083 u84 84) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2282,Z5664,Z2282,Z2282⟩,⟨Z3503,Z7078,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1640 96),(R (R Z5196 u86 86) u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 Z2541 121),(R Z5812 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3708,(R Z7273 u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4859 u12 12) u76 76) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1820,(R Z5320 u90 90),Z1820,Z1820⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6789 u68 68),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨(R (R (R Z3974 u12 12) u76 76) u78 78),Z7530,(R (R (R Z3974 u12 12) u76 76) u78 78),(R (R (R Z3974 u12 12) u76 76) u78 78)⟩⟩,⟨⟨Z976,(R (R Z4951 u78 78) u90 90),Z976,Z976⟩,⟨(R u71 Z2023 71),Z5447,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3120 u122 122) u128 128),Z6913,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,⟨(R Z4142 u84 84),(R Z7762 u104 104),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4216 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,(R Z4998 u78 78),Z1077,Z1077⟩,⟨(R u121 Z2126 121),Z5494,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3323,Z6948,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z306 7),Z4650,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1378,(R (R Z5129 u84 84) u107 107),Z1378,Z1378⟩,⟨(R (R Z2346 u110 110) u125 125),Z5688,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3566,Z7124,Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1718,(R (R Z5227 u86 86) u93 93),Z1718,Z1718⟩,⟨(R Z2634 u52 52),(R Z6715 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3757,Z7340,Z3757,Z3757⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4884 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,(R Z5358 u90 90),Z1895,Z1895⟩,⟨Z2862,(R Z6835 u68 68),Z2862,Z2862⟩,⟨(R (R Z4011 u12 12) u76 76),(R Z7592 u104 104),(R (R Z4011 u12 12) u76 76),(R (R Z4011 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4307 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1146 7),(R Z5038 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5542 u93 93) u107 107),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3382,Z6995,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z331 71),Z4732,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1403,(R Z5152 u84 84),Z1403,Z1403⟩,⟨Z2437,Z5748,Z2437,Z2437⟩,⟨Z3620,(R Z7163 u104 104),Z3620,Z3620⟩⟩,⟨⟨Z620,(R (R Z4811 u12 12) u76 76),Z620,Z620⟩,⟨Z1752,(R Z5270 u86 86),Z1752,Z1752⟩,⟨Z2656,(R Z6738 u68 68),Z2656,Z2656⟩,⟨Z3809,Z7440,Z3809,Z3809⟩⟩,⟨⟨Z879,(R (R Z4906 u78 78) u84 84),Z879,Z879⟩,⟨Z1928,(R Z5381 u90 90),Z1928,Z1928⟩,⟨(R u121 Z2956 121),(R Z6860 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4032 u12 12) u76 76),Z7646,(R (R Z4032 u12 12) u76 76),(R (R Z4032 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4419 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1203 u32 32),(R (R Z5069 u84 84) u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2245,(R Z5582 u93 93),Z2245,Z2245⟩,⟨Z3451,Z7058,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R (R Z4751 u12 12) u76 76) u84 84) u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u96 Z1585 96),(R Z5176 u84 84),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2487,Z5788,Z2487,Z2487⟩,⟨Z3665,Z7229,Z3665,Z3665⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4843 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1773,(R Z5294 u86 86),Z1773,Z1773⟩,⟨Z2735,(R (R Z6759 u68 68) u104 104),Z2735,Z2735⟩,⟨Z3862,Z7508,Z3862,Z3862⟩⟩,⟨⟨Z942,(R (R Z4931 u78 78) u86 86),Z942,Z942⟩,⟨(R u7 Z1987 7),(R Z5403 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3045 121),Z6890,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R Z4115 u78 78),Z7740,(R Z4115 u78 78),(R Z4115 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4564,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5090 u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5668,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3517,Z7087,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4769 u12 12) u76 76) u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1649 96),(R (R Z5200 u86 86) u90 90),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 Z2550 121),Z5819,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3715,Z7293,Z3715,Z3715⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4863 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1827,(R (R Z5328 u90 90) u93 93),Z1827,Z1827⟩,⟨Z2825,(R Z6796 u68 68),Z2825,Z2825⟩,⟨(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7547 u104 104),(R (R (R Z3980 u12 12) u76 76) u84 84),(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨Z984,(R Z4956 u78 78),Z984,Z984⟩,⟨Z2048,Z5452,Z2048,Z2048⟩,⟨Z3254,Z6921,Z3254,Z3254⟩,⟨(R (R Z4154 u84 84) u107 107),Z7778,(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30237 ok30237)
