import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
private def s20291 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1053962168901124186) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 131949449314390) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369543813) (lf 7453250307880231714852) (lf 15369543813) (lf 15369543813)) (lf 3178761)) (node (node (lf 1400971) (lf 774704902646890524) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 6125039683181291503624) (lf 95119232770189) (lf 95119232770189)) (lf 16174948497) (lf 3350935)) (node (node (lf 12013756563) (lf 8043600170231632674868) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 7453151215494289850380) (lf 1482805) (lf 1482805)) (lf 129757741858980) (lf 9328721944)) (node (node (lf 88521223348365) (lf 1053944574500208698) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685058221) (lf 5903651740395191353366) (lf 12685058221) (lf 12685058221)) (lf 16175194343) (lf 1053941275965161483))) (node (node (node (lf 1204359) (lf 1080990363735162982) (lf 1204359) (lf 1204359)) (node (lf 15503646887) (lf 5534653800828964536328) (lf 15503646887) (lf 15503646887)) (node (lf 5436416069) (lf 909828291207708714) (lf 5436416069) (lf 5436416069)) (lf 3162391)) (node (node (lf 385035) (lf 864776898415689756) (lf 385035) (lf 385035)) (node (lf 4228243495) (lf 6494001586253917896712) (lf 4228243495) (lf 4228243495)) (lf 12618104422856248672326) (lf 3408215)) (node (node (lf 30238247673875) (lf 1026919677798563892) (lf 30238247673875) (lf 30238247673875)) (node (lf 846777897163456660) (lf 7010501415318493364236) (lf 846777897163456660) (lf 846777897163456660)) (lf 1108012517094375590) (lf 810733698323546123)) (node (node (lf 6375596055) (lf 981890277923422272) (lf 6375596055) (lf 6375596055)) (node (lf 12819325111) (lf 855785094336987158) (lf 12819325111) (lf 12819325111)) (lf 132507057660081) (lf 1035927979182309430))) (node (node (node (lf 4630618117) (lf 94566053412888) (lf 4630618117) (lf 4630618117)) (node (lf 101166882275464) (lf 5682263782215928414216) (lf 101166882275464) (lf 101166882275464)) (node (lf 13624713357) (lf 909831590682116158) (lf 13624713357) (lf 13624713357)) (lf 3211559)) (node (node (lf 1695919) (lf 1026906485001322524) (lf 1695919) (lf 1695919)) (node (lf 11216124826914795126800) (lf 828759097586614280) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14967070927) (lf 3457387)) (node (node (lf 50031738724379) (lf 864791189785149494) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076626847213796245654) (lf 7674737324360576057356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1630363545429098570) (lf 85771236081692)) (node (node (lf 35736342700049) (lf 1053947873974894656) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691389089) (lf 6272640667264605274138) (lf 106115691389089) (lf 106115691389089)) (lf 1728691) (lf 105562176553024))) (node (node (node (lf 1122439) (lf 125351037042712) (lf 1122439) (lf 1122439)) (node (lf 6862972516324592599178) (lf 7010438362724686807048) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 14027448523) (lf 3375413)) (node (node (lf 10805715081) (lf 94563771940908) (lf 10805715081) (lf 10805715081)) (node (lf 3959857203) (lf 7305793433487435923464) (lf 3959857203) (lf 3959857203)) (lf 15504023779) (lf 3187075)) (node (node (lf 1286173) (lf 8486529194683838267446) (lf 1286173) (lf 1286173)) (node (lf 103916399583387) (lf 7305631310497920057364) (lf 103916399583387) (lf 103916399583387)) (lf 16175177963) (lf 94566053412875)) (node (node (lf 11476967587) (lf 1053968763756265544) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 828753601639006240) (lf 13624713411) (lf 13624713411)) (lf 16577716415) (lf 131950455947336)))) (node (node (node (node (lf 286731) (lf 1035953267681312868) (lf 286731) (lf 286731)) (node (lf 15369412773) (lf 1035947769116541018) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821735768159698950) (lf 828755801064947750) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3293449)) (node (node (lf 9887580933094851559428) (lf 7084369465202851627036) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 130304007577741) (lf 7305631303900850290696) (lf 130304007577741) (lf 130304007577741)) (lf 1728707) (lf 3473729)) (node (node (lf 29138736029715) (lf 8412553066105004310580) (lf 29138736029715) (lf 29138736029715)) (node (lf 169328347742228) (lf 5903651734897633214476) (lf 169328347742228) (lf 169328347742228)) (lf 1892455) (lf 119856096296984)) (node (node (lf 720662262378037388) (lf 1080966172667199546) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564735) (lf 7453178242589612261398) (lf 1564735) (lf 1564735)) (lf 16040943847) (lf 98965375615028))) (node (node (node (lf 1335435) (lf 128650914381835) (lf 1335435) (lf 1335435)) (node (lf 12416508069) (lf 6124949611188743929864) (lf 12416508069) (lf 12416508069)) (node (lf 58829979639883) (lf 7674737340853250474026) (lf 58829979639883) (lf 58829979639883)) (lf 3408153)) (node (node (lf 1187975) (lf 1035913683047874588) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 7305658325498614562824) (lf 12819243183) (lf 12819243183)) (lf 6107521051) (lf 3539291)) (node (node (lf 84023517438318590189256710) (lf 8486529193584326639668) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512784544503578662) (lf 6494019602851450667020) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 8121016421) (lf 85770967253020)) (node (node (lf 12819112095) (lf 1080969471201968192) (lf 12819112095) (lf 12819112095)) (node (lf 12819292319) (lf 7305793441184017317910) (lf 12819292319) (lf 12819292319)) (lf 132507124760752) (lf 102263641669690))) (node (node (node (lf 11074084997) (lf 98964099989528) (lf 11074084997) (lf 11074084997)) (node (lf 58827026571307) (lf 7231790284410349322248) (lf 58827026571307) (lf 58827026571307)) (node (lf 15906414733) (lf 999907981276201030) (lf 15906414733) (lf 15906414733)) (lf 3162411)) (node (node (lf 3288473613) (lf 1080949680529866780) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607919) (lf 7674638242969750470664) (lf 132504104607919) (lf 132504104607919)) (lf 1826975) (lf 3482023)) (node (node (lf 87421711769747) (lf 981884780365283382) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416639157) (lf 828744804740546580) (lf 12416639157) (lf 12416639157)) (lf 131407546245347) (lf 819749699509993516)) (node (node (lf 10805829789) (lf 128649974693960) (lf 10805829789) (lf 10805829789)) (node (lf 106115557105825) (lf 7010528444612839030810) (lf 106115557105825) (lf 106115557105825)) (lf 8121147479) (lf 105561169854475))) (node (node (node (lf 1122313) (lf 8053653528) (lf 1122313) (lf 1122313)) (node (lf 8633913991695749628042) (lf 7674521149379438624776) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 13893198023) (lf 3522869)) (node (node (lf 14027202705) (lf 1080958476085690412) (lf 14027202705) (lf 14027202705)) (node (lf 3691405347) (lf 7674737322161552801800) (lf 3691405347) (lf 3691405347)) (lf 15772475619) (lf 9059893259)) (node (node (lf 15944730714125) (lf 1035927977907241014) (lf 15944730714125) (lf 15944730714125)) (node (lf 855787295844221098) (lf 7305658332095684329492) (lf 855787295844221098) (lf 855787295844221098)) (lf 16175177957) (lf 837768490630152203)) (node (node (lf 12013854883) (lf 128650914381896) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 7453250305681208459296) (lf 14161600707) (lf 14161600707)) (lf 16510599358) (lf 119856096297046)))) (node (node (node (node (lf 548899) (lf 1080989264223535204) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 8855473108646722584676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126457663250566) (lf 882806693175001126) (lf 126457663250566) (lf 126457663250566)) (lf 3326221)) (node (node (lf 10537279629) (lf 7084387479601361141788) (lf 10537279629) (lf 10537279629)) (node (lf 8707655931444491223180) (lf 6125057697579801018376) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1728709) (lf 3211591)) (node (node (lf 99516339626131) (lf 8412580087702768582708) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447589) (lf 6493947545257412608012) (lf 103916265447589) (lf 103916265447589)) (lf 61029808136231) (lf 126453166161944)) (node (node (lf 846764701413179532) (lf 8486529196882861523002) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 11732412989545260630046) (lf 7305631311597431685142) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 16040911023) (lf 864791193341919286))) (node (node (node (lf 1597603) (lf 131950724448368) (lf 1597603) (lf 1597603)) (node (lf 12416589989) (lf 7010393326728413020168) (lf 12416589989) (lf 12416589989)) (node (lf 15772246211) (lf 909828291610361904) (lf 15772246211) (lf 15772246211)) (lf 3277083)) (node (node (lf 1302667) (lf 1026906483659030556) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 8781397851398063046664) (lf 16040452267) (lf 16040452267)) (lf 122060489244874) (lf 3514795)) (node (node (lf 819742003734659206) (lf 8855473082258443518004) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091751) (lf 7453250294686092181516) (lf 105015777091751) (lf 105015777091751)) (lf 8121016393) (lf 1026906486276390940)) (node (node (lf 14966579355) (lf 8412697187890150195264) (lf 14966579355) (lf 14966579355)) (node (lf 175926223028272) (lf 6272613645666841002010) (lf 175926223028272) (lf 175926223028272)) (lf 974899) (lf 1026922976333217803))) (node (node (node (lf 13221601413) (lf 981886979388424216) (lf 13221601413) (lf 13221601413)) (node (lf 58827831894059) (lf 8191020976244990836744) (lf 58827831894059) (lf 58827831894059)) (node (lf 129755929673868) (lf 8191291226307494019142) (lf 129755929673868) (lf 129755929673868)) (lf 3309867)) (node (node (lf 5435957257) (lf 819749695013699628) (lf 5435957257) (lf 5435957257)) (node (lf 132503030833297) (lf 882806691161735176) (lf 132503030833297) (lf 132503030833297)) (lf 1826977) (lf 3539315)) (node (node (lf 120409073885339) (lf 100063611781174) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 6051225691885624573972) (lf 1531963) (lf 1531963)) (lf 131407411962027) (lf 94562832187403)) (node (node (lf 12953329821) (lf 1035947767908483144) (lf 12953329821) (lf 12953329821)) (node (lf 869299194305052832) (lf 7453277323980437848090) (lf 869299194305052832) (lf 869299194305052832)) (lf 7986667575) (lf 119856096297032))) (node (node (node (lf 79174032212100) (lf 1080989262411497496) (lf 79174032212100) (lf 79174032212100)) (node (lf 24741897609229) (lf 6051225685288554807304) (lf 24741897609229) (lf 24741897609229)) (lf 16040714439) (lf 3359035)) (node (node (lf 1812127763) (lf 981879284820557868) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 8191291192222633558024) (lf 12148170915) (lf 12148170915)) (lf 15772442787) (lf 126452897726475)) (node (node (lf 1946329101) (lf 864793387868880954) (lf 1946329101) (lf 1946329101)) (node (lf 855786745484361882) (lf 7305703368091958116372) (lf 855786745484361882) (lf 855786745484361882)) (lf 15906676909) (lf 98965106786356)) (node (node (lf 8338730055520019054755) (lf 1080983764853276758) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 891813892027105312) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 3195139) (lf 126450683002891)))) (node (node (node (node (lf 1204357) (lf 1053968763756265483) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109417990) (lf 1080989262948466788) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 40136939708425) (lf 7010555475006696325162) (lf 40136939708425) (lf 40136939708425)) (lf 3260687)) (node (node (lf 11611119757) (lf 864776895194464284) (lf 11611119757) (lf 11611119757)) (node (lf 3288719403) (lf 7305649318299359805448) (lf 3288719403) (lf 3288719403)) (lf 52232641470535) (lf 3342663)) (node (node (lf 10537312389) (lf 1035926877187407924) (lf 10537312389) (lf 10537312389)) (node (lf 846777897163571364) (lf 8781343810401557757964) (lf 846777897163571364) (lf 846777897163571364)) (lf 135805726941351) (lf 9060679704)) (node (node (lf 2080595991) (lf 1035930176930496570) (lf 2080595991) (lf 2080595991)) (node (lf 12953575611) (lf 8191120063133374562326) (lf 12953575611) (lf 12953575611)) (lf 1657386792661942320) (lf 981884783653765174))) (node (node (node (lf 2483101701) (lf 1080949679992307736) (lf 2483101701) (lf 2483101701)) (node (lf 828759099600830600) (lf 7674476113383164837896) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027415749) (lf 8781541988576371720240) (lf 14027415749) (lf 14027415749)) (lf 3244321)) (node (node (lf 1433735) (lf 8855419025868775440412) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 7231889363602151653384) (lf 1450033) (lf 1450033)) (lf 745501) (lf 3228009)) (node (node (lf 18143619751945) (lf 1080962874669400116) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642742935) (lf 891813890684928012) (lf 105015642742935) (lf 105015642742935)) (lf 8121098313) (lf 1080949681536499740)) (node (node (lf 1318945) (lf 8486529200181396406336) (lf 1318945) (lf 1318945)) (node (lf 106115691421881) (lf 6272631660065350516762) (lf 106115691421881) (lf 106115691421881)) (lf 2023635) (lf 1080966172666970123))) (node (node (node (lf 73735) (lf 1026926274868150296) (lf 73735) (lf 73735)) (node (lf 129204227498147) (lf 6124994647185017716744) (lf 129204227498147) (lf 129204227498147)) (lf 5302214727) (lf 3457325)) (node (node (lf 9731940489) (lf 8043618180232095678508) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607889) (lf 999900281473581064) (lf 132504104607889) (lf 132504104607889)) (lf 1859683) (lf 3424633)) (node (node (lf 6862900449933387776138) (lf 1080963973643943990) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414164371814629402) (lf 6051252713483388846100) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1071986469458690218) (lf 1035922479140667403)) (node (node (lf 6644080675) (lf 1035953265466703944) (lf 6644080675) (lf 6644080675)) (node (lf 5033730115) (lf 7305793443383040573466) (lf 5033730115) (lf 5033730115)) (lf 25233924214) (lf 125353654517832))) (node (node (node (lf 352267) (lf 128650914381848) (lf 352267) (lf 352267)) (node (lf 1351104630041640972) (lf 828747002958528520) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 16174948559) (lf 3506491)) (node (node (lf 14161191059) (lf 1035922480349102124) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 6272559594774731063308) (lf 12282388627) (lf 12282388627)) (lf 130307497681061) (lf 98965375057944)) (node (node (lf 103914654638235) (lf 102260353335354) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685107357) (lf 7305766418486741418004) (lf 12685107357) (lf 12685107357)) (lf 132507192090855) (lf 981883684142137396)) (node (node (lf 10773348923200854310916) (lf 1080990361923141718) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369543875) (lf 7305793446681575456800) (lf 15369543875) (lf 15369543875)) (lf 3449251) (lf 9329115222))))) (node (node (node (node (node (lf 286725) (lf 1080983766665396314) (lf 286725) (lf 286725)) (node (lf 12148121765) (lf 8486529214475047567450) (lf 12148121765) (lf 12148121765)) (node (lf 56630687899719) (lf 7010555471708161441828) (lf 56630687899719) (lf 56630687899719)) (lf 3211529)) (node (node (lf 1663115) (lf 774704903586414620) (lf 1663115) (lf 1663115)) (node (lf 103915460059277) (lf 6493974564656153624584) (lf 103915460059277) (lf 103915460059277)) (lf 1728595) (lf 3375425)) (node (node (lf 14161240211) (lf 8486322028001467220020) (lf 14161240211) (lf 14161240211)) (node (lf 169328347856932) (lf 5682272791614206427148) (lf 169328347856932) (lf 169328347856932)) (lf 125909249589412) (lf 9060401176)) (node (node (lf 103914654638229) (lf 1080966172667084858) (lf 103914654638229) (lf 103914654638229)) (node (lf 12685058205) (lf 6272586621870053474326) (lf 12685058205) (lf 12685058205)) (lf 132507192058031) (lf 1053941278180196404))) (node (node (node (lf 1335431) (lf 126452897874022) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 5682227753418909384712) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899512329) (lf 7305766430581369323562) (lf 4899512329) (lf 4899512329)) (lf 3227927)) (node (node (lf 647179) (lf 85767678918684) (lf 647179) (lf 647179)) (node (lf 7449468967) (lf 828753600028393480) (lf 7449468967) (lf 7449468967)) (lf 12618104422856248672278) (lf 3391835)) (node (node (lf 47830836387863) (lf 8412697181293080428596) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 7453223273088327909388) (lf 1499191) (lf 1499191)) (lf 1108016365720617126) (lf 810733704162213916)) (node (node (lf 6375858207) (lf 1026926274868215872) (lf 6375858207) (lf 6375858207)) (node (lf 12819325103) (lf 882806692101259286) (lf 12819325103) (lf 12819325103)) (lf 132507124990160) (lf 1053942377691824182))) (node (node (node (lf 4630683653) (lf 98960878764056) (lf 4630683653) (lf 4630683653)) (node (lf 101166882259080) (lf 5903624711100845686792) (lf 101166882259080) (lf 101166882259080)) (node (lf 15906513093) (lf 891820490707484740) (lf 15906513093) (lf 15906513093)) (lf 3227943)) (node (node (lf 7600842271574581133446) (lf 8855473069064303984668) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132503030849709) (lf 7010555456314998652936) (lf 132503030849709) (lf 132503030849709)) (lf 1827035) (lf 3539307)) (node (node (lf 85231410240267290920763402) (lf 8412580088802280210486) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651826838) (lf 5682272796012252938260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1630363545429098538) (lf 810742494416699403)) (node (node (lf 10625473221738958618640) (lf 119852807929928) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 106115691323553) (lf 7305658335394219212826) (lf 106115691323553) (lf 106115691323553)) (lf 135255098540210) (lf 1026926274868150283))) (node (node (node (lf 1237127) (lf 126450682888216) (lf 1237127) (lf 1237127)) (node (lf 8633859947400709554314) (lf 7231799291609604079624) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14027448519) (lf 3391797)) (node (node (lf 11879456905) (lf 981879282807144492) (lf 11879456905) (lf 11879456905)) (node (lf 3557187619) (lf 7674728314962298044424) (lf 3557187619) (lf 3557187619)) (lf 15772459235) (lf 3219847)) (node (node (lf 18143888236565) (lf 8855464076158700388406) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276699) (lf 7453205263087864905748) (lf 105015911276699) (lf 105015911276699)) (lf 15906726117) (lf 94567329103916)) (node (node (lf 12013838499) (lf 1080990361923141704) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 7305658338692754096160) (lf 14161584323) (lf 14161584323)) (lf 16040845503) (lf 131950724382792)))) (node (node (node (node (lf 548875) (lf 1035953265466703883) (lf 548875) (lf 548875)) (node (lf 15369281669) (lf 1053962167626055770) (lf 15369281669) (lf 15369281669)) (node (lf 113263053914246) (lf 8781415882289246978086) (lf 113263053914246) (lf 113263053914246)) (lf 3178765)) (node (node (lf 9887652990688889487364) (lf 819740898920677404) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460010125) (lf 7453205256490795139080) (lf 103915460010125) (lf 103915460010125)) (lf 1728659) (lf 3522881)) (node (node (lf 29139004497941) (lf 8486340042399976734772) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447603) (lf 6051225687487578062860) (lf 103916265447603) (lf 103916265447603)) (lf 7449927751) (lf 125353386082328)) (node (node (lf 846764701413228692) (lf 8412697184591615311930) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 35738356244535) (lf 6272613643467817746454) (lf 35738356244535) (lf 35738356244535)) (lf 16040943823) (lf 837769590141796363))) (node (node (node (lf 1597579) (lf 128652189565034) (lf 1597579) (lf 1597579)) (node (lf 11208532105) (lf 6272523563778688778248) (lf 11208532105) (lf 11208532105)) (node (lf 12175256455500754599946) (lf 8781541985277836836906) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3490073)) (node (node (lf 1302673) (lf 1053928081825792028) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 7453232278088559411208) (lf 16040468655) (lf 16040468655)) (lf 52232909840411) (lf 3277151)) (node (node (lf 86871553228934) (lf 8855464075059188760628) (lf 86871553228934) (lf 86871553228934)) (node (lf 11437512784544503578646) (lf 828755799320117260) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6913040457) (lf 85771235803164)) (node (node (lf 14966595743) (lf 105561169920064) (lf 14966595743) (lf 14966595743)) (node (lf 7084410014100092207262) (lf 7674737329858134196246) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 132506990543024) (lf 102259413696523))) (node (node (node (lf 13221568645) (lf 100060390408216) (lf 13221568645) (lf 13221568645)) (node (lf 32438613270563) (lf 7305577260705321746440) (lf 32438613270563) (lf 32438613270563)) (node (lf 129756332376260) (lf 7674737351848366751806) (lf 129756332376260) (lf 129756332376260)) (lf 3195179)) (node (node (lf 5435957261) (lf 810742495758942252) (lf 5435957261) (lf 5435957261)) (node (lf 12953460909) (lf 8191147077034557440008) (lf 12953460909) (lf 12953460909)) (lf 14967070927) (lf 3359091)) (node (node (lf 102815008792731) (lf 1026920777310076982) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526455) (lf 7010438369321756573716) (lf 12953526455) (lf 12953526455)) (lf 131407546245291) (lf 837764098019508268)) (node (node (lf 12953329823) (lf 131948912230472) (lf 12953329823) (lf 12953329823)) (node (lf 106115288670369) (lf 7305676349792728727578) (lf 106115288670369) (lf 106115288670369)) (lf 8121147447) (lf 105562445381696))) (node (node (node (lf 9739988966106397196292) (lf 1026940568519524376) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 8191029983444245594120) (lf 1417261) (lf 1417261)) (lf 14966972619) (lf 3359031)) (node (node (lf 7674638256168252833928) (lf 94566053642284) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3691405331) (lf 8191246156226359771144) (lf 3691405331) (lf 3691405331)) (lf 15504007363) (lf 100064618266635)) (node (node (lf 18143888187405) (lf 8855491097756464660534) (lf 18143888187405) (lf 18143888187405)) (node (lf 855787295844221082) (lf 6494019607249497178132) (lf 855787295844221082) (lf 855787295844221082)) (lf 1974509) (lf 837768496066019380)) (node (node (lf 15235080355) (lf 131949449314376) (lf 15235080355) (lf 15235080355)) (node (lf 15235342531) (lf 7305703374689027883040) (lf 15235342531) (lf 15235342531)) (lf 15973728446) (lf 125353386082390)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353386246244) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1035953266674679908) (lf 1368103) (lf 1368103)) (node (lf 1035941177349128326) (lf 891813892429758502) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3162383)) (node (node (lf 11611021453) (lf 837755297430192156) (lf 11611021453) (lf 11611021453)) (node (lf 8707709976289488486540) (lf 6272631650169745866760) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1728661) (lf 3227975)) (node (node (lf 10537312403) (lf 8486367063997741006900) (lf 10537312403) (lf 10537312403)) (node (lf 103916265447573) (lf 828747003226963980) (lf 103916265447573) (lf 103916265447573)) (lf 131407143526599) (lf 128652189450264)) (node (node (lf 2214846491) (lf 8855464078357723643962) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405495) (lf 828752501456273430) (lf 106115691405495) (lf 106115691405495)) (lf 8855513644349823500462) (lf 100064618414134))) (node (node (node (lf 7158066364012550996100) (lf 837755296490422296) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879620745) (lf 7231754255613330292744) (lf 11879620745) (lf 11879620745)) (node (lf 15772377291) (lf 7305766433879904206896) (lf 15772377291) (lf 15772377291)) (lf 3293467)) (node (node (lf 1433739) (lf 1080949679992782876) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 6494019600652427411464) (lf 12819226791) (lf 12819226791)) (lf 122060489244826) (lf 3391845)) (node (node (lf 18143619768341) (lf 1035926878395613236) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091735) (lf 7674611223571009454092) (lf 105015777091735) (lf 105015777091735)) (lf 8121098341) (lf 1035913683047514123)) (node (node (lf 12819095703) (lf 8486484164185122619456) (lf 12819095703) (lf 12819095703)) (node (lf 175926223028256) (lf 6493974574551758274586) (lf 175926223028256) (lf 175926223028256)) (lf 811059) (lf 1026922978950807610))) (node (node (node (lf 11074183301) (lf 1026922976333217816) (lf 11074183301) (lf 11074183301)) (node (lf 58827831861283) (lf 5682272789415183171592) (lf 58827831861283) (lf 58827831861283)) (lf 129756332327052) (lf 3375405)) (node (node (lf 3288604689) (lf 8043600165833586163756) (lf 3288604689) (lf 3288604689)) (node (lf 12953460881) (lf 891813890416492552) (lf 12953460881) (lf 12953460881)) (lf 14966988961) (lf 3252619)) (node (node (lf 102815008776339) (lf 981884780365398070) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638576115755) (lf 6272586620770541846548) (lf 34638576115755) (lf 34638576115755)) (lf 131407411765419) (lf 981879282806915083)) (node (node (lf 12953329809) (lf 1053962166686400584) (lf 12953329809) (lf 12953329809)) (node (lf 869299194036617376) (lf 8781442897289941483546) (lf 869299194036617376) (lf 869299194036617376)) (lf 2023655) (lf 125351037042695))) (node (node (node (lf 1138699) (lf 125352379449368) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 6125012661583527231496) (lf 26941055082509) (lf 26941055082509)) (lf 16040845519) (lf 3391803)) (node (node (lf 10134659219) (lf 8486529189186280128556) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 5534689831825006821388) (lf 12148170899) (lf 12148170899)) (lf 8634112179769926238370) (lf 85771235328024)) (node (node (lf 10477894764999764770828) (lf 8043645209526441345082) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953559227) (lf 855785094202769428) (lf 12953559227) (lf 12953559227)) (lf 1941677) (lf 98960878764043)) (node (node (lf 1351717) (lf 119854821228630) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 909828290536620064) (lf 1613893) (lf 1613893)) (lf 3252619) (lf 131950455947350)))) (node (node (node (node (lf 1335429) (lf 1053968765970890854) (lf 1335429) (lf 1335429)) (node (lf 12282290339) (lf 1053968764695822438) (lf 12282290339) (lf 12282290339)) (node (lf 5436416071) (lf 7305703380186586021930) (lf 5436416071) (lf 5436416071)) (lf 3293455)) (node (node (lf 6346382602072256233604) (lf 864776896133988380) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 8191093033839028895752) (lf 3288719399) (lf 3288719399)) (lf 47834326425623) (lf 3260747)) (node (node (lf 12147990677) (lf 1053941275965325364) (lf 12147990677) (lf 12147990677)) (node (lf 846777897163571348) (lf 6272613637970259607564) (lf 846777897163571348) (lf 846777897163571348)) (lf 1108016365720846534) (lf 9329115160)) (node (node (lf 4228112411) (lf 1053944575440011322) (lf 4228112411) (lf 4228112411)) (node (lf 12953575607) (lf 828759098526138390) (lf 12953575607) (lf 12953575607)) (lf 132507192107217) (lf 1026920777309929483))) (node (node (node (lf 4630585349) (lf 85769960259608) (lf 4630585349) (lf 4630585349)) (node (lf 101166882275492) (lf 8190984947447971807240) (lf 101166882275492) (lf 101166882275492)) (node (lf 15906513099) (lf 8781560002974881234992) (lf 15906513099) (lf 15906513099)) (lf 3277089)) (node (node (lf 1695879) (lf 981870488727535644) (lf 1695879) (lf 1695879)) (node (lf 35737416622125) (lf 7305676339897124077576) (lf 35737416622125) (lf 35737416622125)) (lf 1826911) (lf 3359083)) (node (node (lf 1261025489527685140) (lf 837769591081353270) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 7010591510958326464662) (lf 7305766414088694906892) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1621361844068073572) (lf 1080949681804935196)) (node (node (lf 35736342749209) (lf 8855464081656258527296) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691421873) (lf 6493992588950267789338) (lf 106115691421873) (lf 106115691421873)) (lf 2023603) (lf 1080966174479351866))) (node (node (node (lf 188423) (lf 105561169854488) (lf 188423) (lf 188423)) (node (lf 129205167038635) (lf 6272568599774962565128) (lf 129205167038635) (lf 129205167038635)) (lf 6375989323) (lf 3522861)) (node (node (lf 10805715085) (lf 837764096744439852) (lf 10805715085) (lf 10805715085)) (node (lf 8855301943827497320592) (lf 1071957875511640072) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6913040483) (lf 3449251)) (node (node (lf 8043492070650799079562) (lf 8412697182392592056374) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414164371814563866) (lf 6272613642368306118676) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1071986469458493610) (lf 1035922481624170540)) (node (node (lf 2886000675) (lf 1053967664244621384) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 7453376403172240179226) (lf 5033746499) (lf 5033746499)) (lf 1941693) (lf 126452897726536))) (node (node (node (lf 614411) (lf 131949449314328) (lf 614411) (lf 614411)) (node (lf 1351106279510409228) (lf 7010456377123196321800) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 1974481) (lf 3522875)) (node (node (lf 10403111059) (lf 8855491092258906521644) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 828743704692031500) (lf 12550824099) (lf 12550824099)) (lf 125909316706469) (lf 100064886702104)) (node (node (lf 86322065875085) (lf 981886979388538938) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559221) (lf 7453376399873705295892) (lf 12953559221) (lf 12953559221)) (lf 16175194347) (lf 1026919677798285323)) (node (node (lf 12148056227) (lf 126451891093590) (lf 12148056227) (lf 12148056227)) (node (lf 1876165) (lf 7674737335355692335136) (lf 1876165) (lf 1876165)) (lf 3514795) (lf 1026940568519524363))))) (node (node (node (node (node (lf 548869) (lf 119854821228555) (lf 548869) (lf 548869)) (node (lf 15369347237) (lf 8855464095949909688410) (lf 15369347237) (lf 15369347237)) (node (lf 98530627489893313900199942) (lf 7453277329477995986980) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3227913)) (node (node (lf 1155085) (lf 774704905868115996) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 828750301493461000) (lf 97318390243469) (lf 97318390243469)) (lf 6107619411) (lf 3408193)) (node (node (lf 7748434236364146507923) (lf 837768491569725492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347856916) (lf 6272568601973985820684) (lf 169328347856916) (lf 169328347856916)) (lf 1062975421309026468) (lf 119855827861528)) (node (node (lf 103914654638221) (lf 102262635036730) (lf 103914654638221) (lf 103914654638221)) (node (lf 12684992669) (lf 828747003898052630) (lf 12684992669) (lf 12684992669)) (lf 16175194319) (lf 1080962874132037643))) (node (node (node (lf 1597575) (lf 126451891093515) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 5903588682303826657288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416009) (lf 7453340383171314171946) (lf 5436416009) (lf 5436416009)) (lf 3277079)) (node (node (lf 81605370723245044590002182) (lf 981870486714122268) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 7010510420318724866056) (lf 7449600047) (lf 7449600047)) (lf 12618104419007622332438) (lf 3473755)) (node (node (lf 47832447000599) (lf 8855419039062914973748) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 7305658327697637818380) (lf 30239992635415) (lf 30239992635415)) (lf 9076870067985174806694) (lf 819740903416971292)) (node (node (lf 10805829787) (lf 1035933474257174592) (lf 10805829787) (lf 10805829787)) (node (lf 12819325087) (lf 891813891356016662) (lf 12819325087) (lf 12819325087)) (lf 132507124990128) (lf 1080963973643681803))) (node (node (node (lf 9463472261) (lf 1026919677798285336) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 6124985639985762959368) (lf 1400875) (lf 1400875)) (node (lf 14027366541) (lf 999906881764573252) (lf 14027366541) (lf 14027366541)) (lf 3260711)) (node (node (lf 1140957193) (lf 1035913684256079900) (lf 1140957193) (lf 1140957193)) (node (lf 12953460911) (lf 7305703361494888349704) (lf 12953460911) (lf 12953460911)) (lf 14967070879) (lf 3285391)) (node (node (lf 85232590831888008332066826) (lf 864791192066850870) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653868811560468630) (lf 5903633724897170210836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1630363545428901930) (lf 810742500255236140)) (node (node (lf 10625612834976808796176) (lf 125351037157448) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115557171377) (lf 6494019610548032061466) (lf 106115557171377) (lf 106115557171377)) (lf 2023543) (lf 1035933474257109003))) (node (node (node (lf 1368199) (lf 128649974579224) (lf 1368199) (lf 1368199)) (node (lf 8633913991695816810634) (lf 7305586267904576503816) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 14966989007) (lf 3424565)) (node (node (lf 14026940553) (lf 1026915279751938092) (lf 14026940553) (lf 14026940553)) (node (lf 3557187603) (lf 8191237149027105013768) (lf 3557187603) (lf 3557187603)) (lf 15369789635) (lf 3416479)) (node (node (lf 18143888236557) (lf 1026920778652483638) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 6272631656766815633428) (lf 105015911211163) (lf 105015911211163)) (lf 1941739) (lf 819754091852234763)) (node (node (lf 15235063971) (lf 126451891093576) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 828755800662294560) (lf 15235326147) (lf 15235326147)) (lf 16510730462) (lf 9060679752)))) (node (node (node (node (lf 286739) (lf 1080989263955099748) (lf 286739) (lf 286739)) (node (lf 125905692565637) (lf 1080983765390327898) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177349128326) (lf 8781442903887011250214) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3195149)) (node (node (lf 9887652997286160605194) (lf 8412535038512355262492) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 6936768500368374268044) (lf 7674566185375712411656) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14698569923) (lf 3547567)) (node (node (lf 29138736029701) (lf 864790089333997620) (lf 29138736029701) (lf 29138736029701)) (node (lf 101716973740181) (lf 6125012663782550487052) (lf 101716973740181) (lf 101716973740181)) (lf 6912794663) (lf 125353654517784)) (node (node (lf 846764701413228684) (lf 8855419042361449857082) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738356211759) (lf 828750302432985110) (lf 35738356211759) (lf 35738356211759)) (lf 16040943791) (lf 837769595577647158))) (node (node (node (lf 1335443) (lf 131950456012912) (lf 1335443) (lf 1335443)) (node (lf 12416589991) (lf 6493884492663606050824) (lf 12416589991) (lf 12416589991)) (node (lf 14698537163) (lf 7674755355251759988778) (lf 14698537163) (lf 14698537163)) (lf 3162395)) (node (node (lf 1433745) (lf 1080949679992668188) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 7674593206973476683784) (lf 11745452199) (lf 11745452199)) (lf 12765570287405265141786) (lf 3318163)) (node (node (lf 100065692762246) (lf 1026919679140855860) (lf 100065692762246) (lf 100065692762246)) (node (lf 11437512780695877238806) (lf 7010528436916257636364) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 8121098343) (lf 981870490002604060)) (node (node (lf 10671579287) (lf 981890277923536960) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 8191246163922941165590) (lf 1581121) (lf 1581121)) (lf 974947) (lf 102263910105146))) (node (node (node (lf 10000375941) (lf 100063611633688) (lf 10000375941) (lf 10000375941)) (node (lf 58826892337187) (lf 7453151213295266594824) (lf 58826892337187) (lf 58826892337187)) (node (lf 114362766885004) (lf 7674737355146901635140) (lf 114362766885004) (lf 114362766885004)) (lf 3244331)) (node (node (lf 2214731785) (lf 8043591158634331406380) (lf 2214731785) (lf 2214731785)) (node (lf 16174686381) (lf 8781442887394336833544) (lf 16174686381) (lf 16174686381)) (lf 14967070879) (lf 3391859)) (node (node (lf 120407194837147) (lf 1035927976699035702) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526453) (lf 7305586274501646270484) (lf 12953526453) (lf 12953526453)) (lf 130307900137643) (lf 864785695783780396)) (node (node (lf 106113677893777) (lf 8053768264) (lf 106113677893777) (lf 106113677893777)) (node (lf 869299194305118384) (lf 7453250302382673575962) (lf 869299194305118384) (lf 869299194305118384)) (lf 7986798679) (lf 9060401224))) (node (node (node (lf 79791760533807327459983364) (lf 1080983764853276696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 8781325793804024987656) (lf 26941055131685) (lf 26941055131685)) (lf 16040714443) (lf 3408183)) (node (node (lf 1543675923) (lf 1026915279752052780) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 8781541966586139164680) (lf 12282405043) (lf 12282405043)) (lf 15504007331) (lf 9060286475)) (node (node (lf 2214830101) (lf 1053942376416755766) (lf 2214830101) (lf 2214830101)) (node (lf 855787295844155546) (lf 7010528441314304147476) (lf 855787295844155546) (lf 855787295844155546)) (lf 16175177901) (lf 864790088797028363)) (node (node (lf 12013887651) (lf 1026940568519524438) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 855785095008075808) (lf 14161633475) (lf 14161633475)) (lf 135255903944894) (lf 125351037157387)))) (node (node (node (node (lf 1106053) (lf 125352379449355) (lf 1106053) (lf 1106053)) (node (lf 10846928735012479320070) (lf 8855491123045232099428) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453701) (lf 7674737338654227218470) (lf 44535120453701) (lf 44535120453701)) (lf 3211535)) (node (node (lf 10537246853) (lf 8412553052910864777244) (lf 10537246853) (lf 10537246853)) (node (lf 8707709974640019669132) (lf 6493992579054663139336) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1613973) (lf 3260743)) (node (node (lf 12147925139) (lf 981883680853655604) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 7305604284502109274124) (lf 101716973625493) (lf 101716973625493)) (lf 131407143526567) (lf 131950455947288)) (node (node (lf 2214846487) (lf 1026922977675739194) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405487) (lf 828753600967917590) (lf 106115691405487) (lf 106115691405487)) (lf 1974385) (lf 100064618528822))) (node (node (node (lf 872488965) (lf 85766739034136) (lf 872488965) (lf 872488965)) (node (lf 12416491657) (lf 7305541231908302716936) (lf 12416491657) (lf 12416491657)) (node (lf 129207314800843) (lf 7453340386469849055280) (lf 129207314800843) (lf 129207314800843)) (lf 3391773)) (node (node (lf 1695883) (lf 8412697168098940895260) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 828755799051681800) (lf 16040452263) (lf 16040452263)) (lf 122060489179290) (lf 3424613)) (node (node (lf 13745439023113) (lf 8855491096656953032756) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669479) (lf 7010555458514021908492) (lf 135802102669479) (lf 135802102669479)) (lf 7584129097) (lf 1035913685531148316)) (node (node (lf 14966579351) (lf 8855419045659984740416) (lf 14966579351) (lf 14966579351)) (node (lf 1441187619047604256) (lf 7305631313796454940698) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1666396739890462770) (lf 1035930175722176523))) (node (node (node (lf 13221798021) (lf 102262634922008) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 5903633718300100444168) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 5436465223) (lf 3391789)) (node (node (lf 5436088337) (lf 819749698234925100) (lf 5436088337) (lf 5436088337)) (node (lf 16174817457) (lf 909828288926007304) (lf 16174817457) (lf 16174817457)) (lf 1712289) (lf 3375481)) (node (node (lf 120409073901723) (lf 1026920777310191670) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576050203) (lf 6493947549655459119124) (lf 34638576050203) (lf 34638576050203)) (lf 129207851638955) (lf 981879286095626284)) (node (node (lf 864779649745649808) (lf 1080983764853276744) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 869298094524989600) (lf 891813891624452122) (lf 869298094524989600) (lf 869298094524989600)) (lf 2023607) (lf 125353386082376))) (node (node (node (lf 106507) (lf 1080990361923141656) (lf 106507) (lf 106507)) (node (lf 1351106279510458404) (lf 6272586614173472079880) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1712335) (lf 3440955)) (node (node (lf 10403094675) (lf 8855464070661142249516) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 5682263784414951669772) (lf 12550856883) (lf 12550856883)) (lf 1876069) (lf 94567060045848)) (node (node (lf 88521223397525) (lf 8855301948771138011194) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685107381) (lf 891813891221798932) (lf 12685107381) (lf 12685107381)) (lf 1957999) (lf 98961818288139)) (node (node (lf 29140078338083) (lf 1080989262411497558) (lf 29140078338083) (lf 29140078338083)) (node (lf 1614019) (lf 936849888300892192) (lf 1614019) (lf 1614019)) (lf 3293443) (lf 131950724382806)))) (node (node (node (node (lf 1597573) (lf 1080990363466727526) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 1080990362460094566) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453641) (lf 8781442906086034505770) (lf 44535120453641) (lf 44535120453641)) (lf 3326223)) (node (node (lf 139275) (lf 8412580074508629049372) (lf 139275) (lf 139275)) (node (lf 4228259887) (lf 8781388844198808289288) (lf 4228259887) (lf 4228259887)) (lf 65427317907527) (lf 3342667)) (node (node (lf 12147925125) (lf 1080962874132201524) (lf 12147925125) (lf 12147925125)) (node (lf 828761849185206420) (lf 7305631306099873546252) (lf 828761849185206420) (lf 828761849185206420)) (lf 1108016365720846502) (lf 774704900767711243)) (node (node (lf 6375596059) (lf 1080966173204283450) (lf 6375596059) (lf 6375596059)) (node (lf 12953575599) (lf 7010555464011580047382) (lf 12953575599) (lf 12953575599)) (lf 132507192107185) (lf 1026920779927552054))) (node (node (node (lf 1409392645) (lf 94562832187416) (lf 1409392645) (lf 1409392645)) (node (lf 96768164659336) (lf 8781280757807751200776) (lf 96768164659336) (lf 96768164659336)) (node (lf 14027415693) (lf 882809992917844030) (lf 14027415693) (lf 14027415693)) (lf 3227941)) (node (node (lf 1433759) (lf 8486529180390187106332) (lf 1433759) (lf 1433759)) (node (lf 62126769446957) (lf 7453250292487068925960) (lf 62126769446957) (lf 62126769446957)) (lf 52232909938767) (lf 3391851)) (node (node (lf 1261021641035644936) (lf 837769594302578742) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076653869361651925158) (lf 7305793435686459179020) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1925227) (lf 85770967646236)) (node (node (lf 18143888220177) (lf 1026926276210622528) (lf 18143888220177) (lf 18143888220177)) (node (lf 106115691421857) (lf 828752501724708890) (lf 106115691421857) (lf 106115691421857)) (lf 1859795) (lf 102262634921995))) (node (node (node (lf 319495) (lf 5771952152) (lf 319495) (lf 319495)) (node (lf 102816082649251) (lf 6493929528659879837704) (lf 102816082649251) (lf 102816082649251)) (lf 7449731147) (lf 3178801)) (node (node (lf 11879456909) (lf 864785691287486508) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 7305766411889671651336) (lf 1466419) (lf 1466419)) (lf 7181475939) (lf 3506553)) (node (node (lf 8043618172539944263818) (lf 8855419040162426601526) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1414162721943142426) (lf 6493974571253223391252) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1062978719843958954) (lf 1053936880133685292)) (node (node (lf 6644097059) (lf 1080989262411497544) (lf 6644097059) (lf 6644097059)) (node (lf 6644359235) (lf 7674737332057157451802) (lf 6644359235) (lf 6644359235)) (lf 1933500) (lf 126450682888203))) (node (node (node (lf 1155211) (lf 6715389547731715719196) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 7305604282303086018568) (lf 97318390292645) (lf 97318390292645)) (lf 1712273) (lf 3277119)) (node (node (lf 12013723795) (lf 1053936878858616876) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 7010429357724455305228) (lf 12550824083) (lf 12550824083)) (lf 130307497435301) (lf 102263909990424)) (node (node (lf 103914386186389) (lf 1026922976333332538) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559213) (lf 7674737328758622568468) (lf 12953559213) (lf 12953559213)) (lf 132507192090831) (lf 1035926877187244043)) (node (node (lf 15369281699) (lf 1080992560946430038) (lf 15369281699) (lf 15369281699)) (node (lf 1613957) (lf 828755800930730020) (lf 1613957) (lf 1613957)) (lf 3547567) (lf 1026940571136852058))))) (node (node (node (node (node (lf 155659) (lf 119856096542810) (lf 155659) (lf 155659)) (node (lf 12148056197) (lf 1026940569861783642) (lf 12148056197) (lf 12148056197)) (node (lf 98531217785703672605851654) (lf 7674737337554715590692) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3260681)) (node (node (lf 80999653353768227677749252) (lf 810733699665920028) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511117) (lf 7231844327605877866504) (lf 103915728511117) (lf 103915728511117)) (lf 1794259) (lf 3440961)) (node (node (lf 1220629) (lf 8043618184630142189620) (lf 1220629) (lf 1220629)) (node (lf 1387137825643986964) (lf 7305586270103599759372) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 129757741613220) (lf 119852807421963)) (node (node (lf 103914386137229) (lf 1026922976333447226) (lf 103914386137229) (lf 103914386137229)) (node (lf 7084401006900703232156) (lf 7305604289999667413014) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 16175194287) (lf 98964099989515))) (node (node (node (lf 1204363) (lf 126453166309478) (lf 1204363) (lf 1204363)) (node (lf 11879637157) (lf 6051162634893771505672) (lf 11879637157) (lf 11879637157)) (node (lf 1663051) (lf 7453376411968333201450) (lf 1663051) (lf 1663051)) (lf 3293463)) (node (node (lf 1187979) (lf 1026906483658915868) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 7231871349203642138632) (lf 11879702699) (lf 11879702699)) (lf 1794139) (lf 3490139)) (node (node (lf 84022336846697872777953286) (lf 981883682867068980) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 7453232280287582666764) (lf 34638307581975) (lf 34638307581975)) (lf 7584145509) (lf 837755301926486044)) (node (node (lf 10805829783) (lf 1053947873035092032) (lf 10805829783) (lf 10805829783)) (node (lf 12819292335) (lf 936849887629803542) (lf 12819292335) (lf 12819292335)) (lf 1085498367919390896) (lf 100064887242806))) (node (node (node (lf 10000343173) (lf 1080962874132037656) (lf 10000343173) (lf 10000343173)) (node (lf 32438747504683) (lf 828743704423596040) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906513037) (lf 936857586492899398) (lf 15906513037) (lf 15906513037)) (lf 3309863)) (node (node (lf 2214731789) (lf 1053928082765594652) (lf 2214731789) (lf 2214731789)) (node (lf 16174686383) (lf 7453277314084833198088) (lf 16174686383) (lf 16174686383)) (lf 1827023) (lf 3408241)) (node (node (lf 85232590957989897410068490) (lf 100061330079798) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115288719541) (lf 6272568606372032331796) (lf 106115288719541) (lf 106115288719541)) (lf 1630361895557480490) (lf 819749693805658123)) (node (node (lf 106113677910173) (lf 126450683002952) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557171361) (lf 828755800259641370) (lf 106115557171361) (lf 106115557171361)) (lf 8121147495) (lf 1035933476740448320))) (node (node (node (lf 1630343) (lf 131948912115736) (lf 1630343) (lf 1630343)) (node (lf 8633913990596238000266) (lf 7453160220494521352200) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 16040730831) (lf 3473717)) (node (node (lf 11879587985) (lf 1035922479140896812) (lf 11879587985) (lf 11879587985)) (node (lf 3959873587) (lf 7453376393276635529224) (lf 3959873587) (lf 3959873587)) (lf 15369789603) (lf 3383707)) (node (node (lf 2214830107) (lf 8855473083357955145782) (lf 2214830107) (lf 2214830107)) (node (lf 102816351084699) (lf 6272640663966070390804) (lf 102816351084699) (lf 102816351084699)) (lf 15906726061) (lf 819754097556504628)) (node (node (lf 11476983971) (lf 1080992560946430024) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 7305676353091263610912) (lf 13624729795) (lf 13624729795)) (lf 16510730430) (lf 9329115208)))) (node (node (node (node (lf 548883) (lf 1080989262411497483) (lf 548883) (lf 548883)) (node (lf 125906229436549) (lf 8634112179761805312100) (lf 125906229436549) (lf 125906229436549)) (node (lf 126457193447558) (lf 855785095410728998) (lf 126457193447558) (lf 126457193447558)) (lf 3244301)) (node (node (lf 86321394720901) (lf 819740902141902876) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709976289488486564) (lf 8191075019440519381000) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14698569875) (lf 3162439)) (node (node (lf 10182728842672787832836) (lf 8043645206227906461748) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 99517816152213) (lf 6272586616372495335436) (lf 99517816152213) (lf 99517816152213)) (lf 56631493189671) (lf 126452897726488)) (node (node (lf 846763051944411276) (lf 981886981401952314) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 96111964126363120197550110) (lf 7231844335302459260950) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 16040911055) (lf 864791188308672523))) (node (node (node (lf 1597587) (lf 131949449314315) (lf 1597587) (lf 1597587)) (node (lf 12416508041) (lf 828739306377019400) (lf 12416508041) (lf 12416508041)) (node (lf 15772278987) (lf 891813893100847152) (lf 15772278987) (lf 15772278987)) (lf 3195163)) (node (node (lf 1695889) (lf 85769960620060) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 8191102041038283653128) (lf 12819226795) (lf 12819226795)) (lf 122610245066907) (lf 3342687)) (node (node (lf 100066162565254) (lf 8634112153373526245428) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015777091763) (lf 7305676342096147333132) (lf 105015777091763) (lf 105015777091763)) (lf 7584145481) (lf 1026906483658555403)) (node (node (lf 12819095707) (lf 1026926274868330560) (lf 12819095707) (lf 12819095707)) (node (lf 35738356162593) (lf 6051252716781923729434) (lf 35738356162593) (lf 35738356162593)) (lf 974931) (lf 981886982677020730))) (node (node (node (lf 11074117765) (lf 102259413696536) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 7674512142180183867400) (lf 58827831877675) (lf 58827831877675)) (node (lf 129756332376204) (lf 8191246189211708604484) (lf 129756332376204) (lf 129756332376204)) (lf 3260715)) (node (node (lf 3288473609) (lf 8486313016404165951532) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607917) (lf 855785093397463048) (lf 132504104607917) (lf 132504104607917)) (lf 1827025) (lf 3424627)) (node (node (lf 102814874558611) (lf 1080963973643829302) (lf 102814874558611) (lf 102814874558611)) (node (lf 105565532897460) (lf 5903651739295679725588) (lf 105565532897460) (lf 105565532897460)) (lf 131407411962059) (lf 94567060275244)) (node (node (lf 10805813393) (lf 1026940568519524424) (lf 10805813393) (lf 10805813393)) (node (lf 869299194305118368) (lf 7010555466210603302938) (lf 869299194305118368) (lf 869299194305118368)) (lf 7986798647) (lf 119855827861576))) (node (node (node (lf 9740205138888510980100) (lf 119854821228568) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 5903651732698609958920) (lf 26941055131661) (lf 26941055131661)) (lf 14966972615) (lf 3522871)) (node (node (lf 1812111379) (lf 1080958476085805100) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 8191264170624869285896) (lf 12550840499) (lf 12550840499)) (lf 15772442819) (lf 9060401163)) (node (node (lf 2214830093) (lf 1080963974181027894) (lf 2214830093) (lf 2214830093)) (node (lf 846779546229620890) (lf 7010555462912068419604) (lf 846779546229620890) (lf 846779546229620890)) (lf 1941733) (lf 864790093830291508)) (node (node (lf 15235113123) (lf 1035947767908483158) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 882806692772347936) (lf 15235375299) (lf 15235375299)) (lf 3187075) (lf 126452897726550)))) (node (node (node (node (lf 1138821) (lf 125353654681700) (lf 1138821) (lf 1138821)) (node (lf 10847144907794593103878) (lf 1053967665184194660) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4899528773) (lf 828759099868315690) (lf 4899528773) (lf 4899528773)) (lf 3244303)) (node (node (lf 11610988677) (lf 837755300651417628) (lf 11610988677) (lf 11610988677)) (node (lf 8707709976289488437388) (lf 7010501413119470108680) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14094467220) (lf 3293511)) (node (node (lf 99516339626117) (lf 1026919677798449204) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915996881045) (lf 7453178237092054122508) (lf 103915996881045) (lf 103915996881045)) (lf 135805726941383) (lf 8053260295)) (node (node (lf 6375612447) (lf 8855473085556978401338) (lf 6375612447) (lf 6375612447)) (node (lf 106115691405471) (lf 7453250300183650320406) (lf 106115691405471) (lf 106115691405471)) (lf 7583965233) (lf 100061329932299))) (node (node (node (lf 1409359877) (lf 1026906483658555416) (lf 1409359877) (lf 1409359877)) (node (lf 12416589961) (lf 7453115184498247565320) (lf 12416589961) (lf 12416589961)) (node (lf 8634058124478159274122) (lf 7674737344151785357360) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3211553)) (node (node (lf 1302663) (lf 8486484144393913319452) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 7010528434717234380808) (lf 16040583343) (lf 16040583343)) (lf 120410617757850) (lf 3539301)) (node (node (lf 18143619768329) (lf 1053941276905127988) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642841255) (lf 8781442889593360089100) (lf 105015642841255) (lf 105015642841255)) (lf 8121000009) (lf 1053928084040663068)) (node (node (lf 14966841503) (lf 981890279936835648) (lf 14966841503) (lf 14966841503)) (node (lf 175926222913568) (lf 7453205266386399789082) (lf 175926222913568) (lf 175926222913568)) (lf 2023651) (lf 1035930178205564986))) (node (node (node (lf 1105927) (lf 105557948629016) (lf 1105927) (lf 1105927)) (node (lf 129204361732267) (lf 6051207670890045292552) (lf 129204361732267) (lf 129204361732267)) (lf 6376005711) (lf 3440941)) (node (node (lf 5436219409) (lf 837764093523214380) (lf 5436219409) (lf 5436219409)) (node (lf 16174686353) (lf 936849886690279432) (lf 16174686353) (lf 16174686353)) (lf 14899871904) (lf 3408249)) (node (node (lf 120409073868947) (lf 1035927976699150390) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814629418) (lf 7305604288900155785236) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1071986469458690250) (lf 1026915279751708683)) (node (node (lf 2617548835) (lf 119854821228616) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 909828290133966874) (lf 4765294659) (lf 4765294659)) (lf 16577781943) (lf 125351037042699))) (node (node (node (lf 221195) (lf 126451891093528) (lf 221195) (lf 221195)) (node (lf 1351106279510458380) (lf 6493947543058389352456) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 16174948559) (lf 3473723)) (node (node (lf 12013707411) (lf 1026915281094344748) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 6051198665889813790732) (lf 12282388643) (lf 12282388643)) (lf 1603336999258325028) (lf 94567328481304)) (node (node (lf 88521223397517) (lf 864793391090106426) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685107373) (lf 909828289731313684) (lf 12685107373) (lf 12685107373)) (lf 62129856929895) (lf 981883680853491723)) (node (node (lf 55528894341157) (lf 125352379449430) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543875) (lf 7305766425083811184672) (lf 15369543875) (lf 15369543875)) (lf 3318163) (lf 9060679766)))) (node (node (node (node (lf 1138823) (lf 1080990361923141643) (lf 1138823) (lf 1138823)) (node (lf 12282355879) (lf 1080992561483350122) (lf 12282355879) (lf 12282355879)) (node (lf 4899528713) (lf 891813892698193962) (lf 4899528713) (lf 4899528713)) (lf 3195157)) (node (node (lf 253963) (lf 8486367050803601473564) (lf 253963) (lf 253963)) (node (lf 3154468903) (lf 6272640657369000624136) (lf 3154468903) (lf 3154468903)) (lf 52232641372183) (lf 3359063)) (node (node (lf 810733704834072708) (lf 98964100153396) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 846776247694688404) (lf 7453205258689818394636) (lf 846776247694688404) (lf 846776247694688404)) (lf 1071983720075411622) (lf 774704907143184412)) (node (node (lf 4228112407) (lf 105558888218688) (lf 4228112407) (lf 4228112407)) (node (lf 12953575583) (lf 8781442895090918227990) (lf 12953575583) (lf 12953575583)) (lf 132507191877809) (lf 1035927976698888203))) (node (node (node (lf 2483134469) (lf 1026915279751708696) (lf 2483134469) (lf 2483134469)) (node (lf 101166211170440) (lf 5534689829625983565832) (lf 101166211170440) (lf 101166211170440)) (node (lf 15906463941) (lf 891817192172601406) (lf 15906463941) (lf 15906463941)) (lf 3309861)) (node (node (lf 1695903) (lf 8855464061865049227292) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681342992) (lf 8191120055436793167880) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1576312102153994270) (lf 3441003)) (node (node (lf 1269787) (lf 864791188845625398) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925142) (lf 7453376395475658784780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 61030076604459) (lf 85769960259595)) (node (node (lf 35736342732825) (lf 1035933475465379904) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691389105) (lf 7305649328194964455450) (lf 106115691389105) (lf 106115691389105)) (lf 1859763) (lf 102263910498362))) (node (node (node (lf 581639) (lf 119852807815192) (lf 581639) (lf 581639)) (node (lf 129205167022243) (lf 828744803935240200) (lf 129205167022243) (lf 129205167022243)) (lf 6375989319) (lf 3211569)) (node (node (lf 14026940557) (lf 864785694508711980) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 7453340364479616499720) (lf 3691421747) (lf 3691421747)) (lf 7181492323) (lf 3539321)) (node (node (lf 8043618172539877081226) (lf 981884782378696758) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105016045559963) (lf 828750302298767380) (lf 105016045559963) (lf 105016045559963)) (lf 1071985919098699946) (lf 1080958476085461003)) (node (node (lf 11208532131) (lf 125352379449416) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 7305649331493499338784) (lf 13356277955) (lf 13356277955)) (lf 16577847487) (lf 126453166161992))) (node (node (node (lf 1269899) (lf 6862963500321660567580) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 7453178234893030866952) (lf 97318390292621) (lf 97318390292621)) (lf 16174948497) (lf 3309887)) (node (node (lf 14161207443) (lf 819754093060210740) (lf 14161207443) (lf 14161207443)) (node (lf 6863008549520194945170) (lf 7305577262904345001996) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 129757741859012) (lf 9060286488)) (node (node (lf 103914386186381) (lf 1035930175722291258) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559197) (lf 8191246162823429537812) (lf 12953559197) (lf 12953559197)) (lf 132507192090799) (lf 1053941277911760948)) (node (node (lf 125905692565667) (lf 128650914381910) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543813) (lf 7010528450110397169700) (lf 15369543813) (lf 15369543813)) (lf 3383707) (lf 1035947767908483083))))))
set_option maxRecDepth 524288 in
private def p20291 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17722bec57d018533ce0e180890c1a18da660c4e30ab932d6237840a8d8b1b140354c6b85c20d5a59fc50d167d1b9e18186630d0a0ec2372c11103f600ca148c29107551b8e0d9812e8dc3157427184f104211b6e2fa866085230adc2f2428d8522176c14646d38aca1772368c56f18c91b3e655862519691816302806a8d9717f42da43e58c9a01aa087c037021e01aa1f1c3e507c6170a364c6650cc11b1630186c18c1a02221a1c60f01110cee19d85bb068518ce6798632857f01d415f408b80ea022a323c05d0c8d086602e82188bdf01ec2f746bb88b6330235cc19518d5197e0ca865e80df0164037406b80b201aa036c05900d9050e03b8142842b017410a414580ee05120a3c077028d101e02f8406810f01d4043440580be1012204c05f081104a602d8128824f016c093442b80f610aa044c0750111023603a808c8d6b1b6c36746b18db61ad232ac6e50ca918d637286348d1b1b4c35c463d8da618f2309c6e10c251a2e346868a8cf71a3433d46698d1a19a232dc68d0cb51a9e35886a68d5f1b2436045f58dce17d2356c6e70d751a0634086ae8c7f1ab431f46ab8d8a1aaa31dc6c50c7517c637185f08b6b1b442da45f58d9616d2009c5f5002517c62f88012995701746554cb581e2016c65a4193832633f266bc1a919ad32260408c88990b02046424c878102321a112c065044909a6040826884c3020413042638102098a132c08104c9318e0408c6284cf0204133412f80c604ba098c0630261026e03e809a825b018c096412b80c604aa62ec07f18b9056e03f815a82b301fc0ac440f80ce103a208c067082131ce1f38c729a03012c6374c5580ca315267fc56f0bb933f603b80ef02c6050a32ec4ef0065187e01b80cf0cba043e30186e30c3e043a67dc2790cce1966364865899f3033c32e4cf7888e17725b1c5dd0ade0d341084b1f870215cc1474b01963e05940b18b00963f2c7c0b48b6299eb0df46304cf38cfe0e42209c067082533c61bb836c99df15ec2f5467f8d5a19fa34ec6810d3918b6370862c98d703b409981268c33012c635421780ba085a052c61901491a4e07484650185022e349808a99db0b140614ceb858e030a66ac0df03211a3e3478600843308640524cab853e32aa65fc081054e030a168c2d1018532f60528cbf025110de041843699670c9c0064cad995a10da326c6050c9917be06784590bdd32b601280c28d9b0a7c66a461d8c3a029232fc059026e04a22f7c41f00b217ba309c6130149191e65682168c4f046c24b46098dca1b342da403980b200e4035400d80b218243568647042a00340018cb28c13016430486270cbd086665e82188cfb1b1433e469b8026029434d85f08ca31ab43284ce980c606d409546998d021a62349c6930149185630a80a4999332741db425580f20952339c6e50ce50a1603e80dd050a332264ec6d90d0d1a8e37286a28ce3327433846d98db61b6230dc61b0149339e099830499cb0b841824ce387621a0e341867099c3089c19e469f8d3e0c0a66fc1d107a1337623d85a699b70b841814ca981b632a266cc4670185185e06c861699af0f0407081d499a70b8466946498dc2192266ac0a5197a32aa321c6d30c85181636986048cbb017432e4cd3860607ac1ac4cd18dce19c2667c3e108a5333603a82730115332e0238c6e8cbb00dc035460d8dc61832160c65d05813326027809a8c971b8c3254cbd997a190a663c1d107a9330e02e8cc29973029404486938c261b84305461780fa011404d45f38c2e02922f7c0a50c26185c2f785f30c021a4c65c806e998b1b4c3494cc383b6085a660c3db093e102232fc06b0002049a15fc087057e1834371865e997732ec05246238da6188a65fc623197b1b4c30b4cbb8c3231d40934cb9800a101a65bc3f709fd32a603e81811951188637086208c631b143184cb58332049a317c6e30c5d1a3e370868e8d371b8c30a46458c621b1434d415d80fe0572312c6250d8a1912659c12700d632c631086e10c0131c60418c708bef17dc3234caf83a2135a35ec6e50d7932b632380a50bee186a655c1db04291976052865d0dc2184a654c04d0135326e1fd84fe82bf01fc0af466f8b02179a2fec5fd0cdd07ae64d867083d307a40f585c2994f02442294c95992a19c2652c2e119471764182869f8dae198e37286628bff1a7c2ff86d50bb132861c185dc993f0bb418d41e383c600ca341c5ff0d0532762ff8683076519ae34186658dce19aa2fcc665076617e43434c9b8dce198264cc2df0609325e092832a8d9f1b3c2da462b88fe169a2fdc5fb0c55325637386d499271b9c34f4c9186d60db417d8262991f13cc2e14c8d8db61992164c2d90592030a279c02d005e13ca645c091039e0632644c1ef0562098a643c2af04c132161568262990715bc1fd844a99031594219844a98ff0dac1b7808103c20abc1314c7d869a31ee1bd831898f30ddc1b74c7786fa1772205c067081531d6362862483c7078c0f285c298e7019c234840a98e311ac21b4c6f81c201c6030807098db039c16d440d88c6019c1ef840c98d70184072807098d315cc633c3850bb931961bf85dc98c7079c13046b38dca1aca630c5730bb9317e2e485d898bb040c0ad4c5b8b96176262cc489091600ca62bc2e707160d5a62ac1e7055a0892629c2bd04e9) (ReplayFast.packedGroup 6 0x1f4040802900fe2d2c127880115ea2d445818b0902661c4c37c86c104221c340fb8b0a90030d340a08d1b0ef205040138017023e2d2c127826b010601f4040802910021c24360810b04221ff40fb8b5902ca2bda5a8c26f04e205ac5d98231175d2bd603e807f15ea09bc1388b5504622d426d9c07d01022ca40b48b6a9b6309c41368b3498071b5c3318cda962301f403f827104da2c42590cb2104de300a5d8c08300fa11ec2274b5b849e2d2e0408bb1169605940b48b5a96972ec403e808115f2058c58d480190021cda5a3c107031d2d165a38af307822d2a579cb4315e605945a24b47968e0d545a14c978ba2325a5a9c7bf16a636a43a081411b5f201c68dc08300fe346a6d4c37f03a2366a5a9c07d00fe2d4c3a0837f069a1e246d88daf0ec636a4041807d010201fc5dd81f7102e1b04415824f161e09cc5e24bbb80fa020403f8b0b177209bc5dd4db1869a1e243d382e70106005c040802903e6336c3308cd106ba36843b18211049e1b044154daf86fe01f4040807f051a36a61e5818c96a736a46d7816100fa009c00b808100fe0d3438d811f0f12042c57a8b5104e22d4a6d7c16100fa009c00b808100fe08c41a6871b023e1e240858af516aa09bc5a94da98ec601f40408da90ec60df403e8081046215cc1494dad851a1d8a6d5c7410972201a6d4c2cb051936862b9837d00fa02046d04da78ada0a4a6d2c24f06ba150c6d1c6af0ced2ec603e808100fe2c3c5d8816b16a534c622c8d30900305044004d07810602046834da185960a4a6cec5cb1b39367e339866c9b3b0cac2ec85fd0dbd1b26364832a9b3701f403f818c9b33009c058813083db07b40f785c29b2f170c0f7836e8c3701e414c861a9b2b03240698a249b2706bc1b281589b23039c6c7c1a90185363621f85dc9b17039c0d5c1ab01853626153827d03c209826bec1a91af9361e5f88c2f187e36160d482a907860eaa6c1c3cb078230ca024c04900e1278e29b853313c5360629685310a5227726bfc4dd09ed35e66bc80c300fe0dba64ecc9d18b534be69784048287066407881429afb0aa41d54d7b8ade13fa6bcc081055e030a6bbc5650ab135d6080815e9ae717c43014cbd80b632f2326c64d04a935c61378d6f83b609526b6c055006511a60d680fb02610f9e23483e69ad70bb41c1831a9ad306bc1b282af0755359e1b28c869acb32343434d6387260bd41b44d618132064218cc2030631357e07a81589ab315842ee43e787ce104a6abc5690b55354e33483029aa30bbc1b74d47890e125a6a1c4871a770fec24b482585aa169240fc37b04120c8240cc37b0bb9202e176831c8fff0dec18d47dd886612da3acc3fb0a091cce21984b08de3054425946a989ce00ca1dec3bd06091a9608c84968cf7139c2728032877b16c42ec42d1890e12c210bc7dd0d4a0b443ff84c3077a1aa433d807700f2209410b84b30bd60e242ee835b1a8d1a961de86a50d5e34ec3ee42d185a2207c1de86a50d5e196437888191a7e202c2b785dd0972355c39946f185a2354c40f42d1842e350c26384c9077a1a943578d3b0cb21bc4039807500f211ec2d382b9058609dc3ac42c385860b426a1c3bd0d4a1abc69d8217077a1aa433d85eb071217746a184b90e65085e1de86a50d5e085a412c3bd0d4a1abc2dc82170bc91fc63cf84d68f8b161c2c280c30f3e120426b477d8b0e030a1dec7dd1aa21df42f483890ad617746ac84d703720ef43e287f1104a35762e485d9193b32741d94d5988f61f723cfc1cf0392030a3bec8250baa1e7c2dd87dd1aa21df42b585dd1ab2085c2f5847b09ae169c0d483bd01ce07526acc8250b8a1ed635f86d90bb11df603a80791ab21ed42ee85690ada34ec40587590d86196c13c81f303ee1df46adc11b063d1ed61bf83791a861f141c587b49ab319d436c8c5a9aaf01d403c837f070a1f143ac8d55857a09da6a9c07700ea01e425c87330aca17741bf8383070a0de43e2877d0eb21ed417082bd06ba09dc32c86769aa301dc03d84bb09861ffc3f88d4f890a12b26a6c5731a970ddc2ee47dd904a1f7440f4d498cb609e23eec5390fb9351e1af87b49a8b096c2ac4d4380ee01e41bc835b0f693506170835c9a7f01ec03c8d389a7b0b2c1e6446588ca1204061421780f601e42ba857b042d34ee03d80790ad2158440588191a7313742a342178a8a206202ec46d0b25002602e8697198a17dc2f98009042d34de03e80db018534d62ed844a9a670f7c2054ccf999e10da698c3db083e101c347c68f00dd021e0b580868cff13a42ab438f853a0ebc30d867f071d34be347806c9a5b0aac2cf8d2b88ce164a694c07f098e130c061802102b5349e0d680fb02b134962578c5c9a47067c1938126998303d40d2817502b132d61ef8cb48d83158c660464182b2057408184b0842b085436086409a4311c41f8465d89e21972289c5130a2e170a68dc487096d16762ce82da85130a2468d4d1f8baa179268ec5db089d346e2b582da87d70fac1f485c29a330e0c18c4625864e03b46558625024d0f261e485dc9a2f16142f24d1585da0c62689c0630366030a1e2c3c50bb934461558cfd05b5343e2b2855c9a1b19ac1d84d0b89c613fa684c5611a0f15ec2ad4d05817a0752362c0350d89340e0db83aa872f0e5c0614693855206dc3494cfd8ad6)) (q (ReplayFast.packedGroup 6 0x32ca5e0ca7d175f0ddc0ac4b7f8ada17725b3c0a9002a2eba572c37d052d2b8e2c485e694a32944033806116ce2b8c2678aeb082e12545724ae394a22d9c5718b7e957302e40308021002a008c189811f092a0e141bc826115712b8e030841b082e12545714b7f96ce2944033806115d2108424a8ae093f317544fc4b67884629445b384cf092a019c212841f18992d9e033841f092a313a528ca5100ce01845258b67084a2df25b3c06714a2133c5bf4a51883e2942362c1650d8929460308a5100c2133c5b38a4e977b1a546628c750be6001c0944bbb882e2b8a5dcc4e10a012ed61508cb29767198c1844523904614dc1fd88088a3f148c2db851e97632e8c09b8bee975f061c04d4ba7983e09bc6174b9997322ed40b48b1c973305ac0b18b149717019c0318b91026a2d825c1c4330aad2dbe0eb88ee93fb174c4fe4b6d86260dfc1a74a6f96da28940b48a6e96db05ac0b18a228bf317e46724b6b80ce018420d8ad296cf019c030841b14952d962b484fe96a7018c0308b528dcf0b7c3734b638db60c0a5acc5650b252d4e5a88b53148e018c0308b558266297a5a9c06316a201845424b5196a204dc09c8b4896a32d7c09a8b8c968f04d45d34b458ad63282547c06300c229ac547813314a12c461c28d609613198c18249fd80ce01942c0852293f3019403183a105ea0d124f8c06700c601845d28ad3026e2fc24c4c06700ca181e270852080db0194031839b067500163038695083a1014002806c91df0a6c323466b8cd60eca06cc1ad0255011602280d900e1104e2388412916713a42af47f581de05a40a247998baa179a257c4af02bd1a9e04d867986f217721c8c4ab028d068e0d182a50721171606d8177013516c61f785c28b5b06340c880f502bd12b62e385c90b9617144ac89f9095a27c426185e90bca0e241d085750b1226244fe84870b6216b425984b1027e109c1ac8da30a8116be09f8427096912b62e385c913f2172c4ac85b10b8a16bc2d688ef074e0ea41d08989095a19e426387f50fe6030c25384b911660244645879902bd19e63fa87f30b8a17942c780c3097222cc23e87f0895b1fd43f985db095a17942ba858f0b122c4406144ad8bb60e243fa87f30976131c2f180c3161213a433f8559084e09141ab86790d4e12b409f814111661e7c048818908fa12542294b0988fa2c241ac86790d4e12b425c84271166024422748ef8b9216b42e285b10b96171c4fc87f50fe625642f485e70992131c2ba85910b12030c4778989168a0de425c88b2968b0bd425387f50fe60da4061847d168a098c049857316152d16016822302560d12477c9fd1622176c2b988ef1b4a04fc0a08c8b11652c4623e89fd094e2c246d288ef01262c2e667844e961311f4253813f028222cc0488ccf0ecd2c0e1a583ce95fb1ab43304af986e6358a57bc1d308fa135a57ac4270a81200e031812b004e030a400c3730bb91ff62c087e98ba617923ddc5d5073617a23d9c5db19bd1ebe21984508f470bcc08a831e8f331e7c08981908f1b15dc26f85408ef30e142b9809905251d9e23e80911a3a322a35bcd530d6d1cee370873780fa0204165873184060a32393c20306411b863708da90e4e12e468d87ae8dc31b846d78da909721d02396c3890cdf174c33747258712179a384c27316551bde041807f09691b8637986f71b521c243928d1b0f320504041807d002e020403f8bc71626093c13887a3177a159440c86e08e131bdc6d4872d0e1212e468d808300fa11443b583fb100614cc3fe47098dee36a439684b91b321bcc68d82e7016a00ac00b87310e1213543f487d1081631bc0928ba514be10745d347318bb61bcc1e783891a36367438481250fd11cb668d872d0e621bcc041808100fe159439b824f178e12a46104731810601f43b584510e760fec29987308eab158468347458ad2177237dc5790b491bde68d8755097236a438f46f396a61bcc3b38da10e9236a41a687450dee0b9c37d871e8ed715ac5d847678de62d4c03e80810e960b3c3dd853305961ecc391c20505190b3e1be807d01020b3c6d3471385be042c182470d869a047a37ec2df0e260c1a37cc07d00fe063a379cb530de61e341a686fd0ed60b7c37c87270df7042c38983048df31dac16f807d00fe0dfc62d86d70cc62d1c18246f39b520d341358d99002e00a437c83cb07820f1c37986fb0e1a2c445b18bba8e1b009c00b811f00fa05041aa877915fa09bc5b746fb878e0f041e58027002e047c135807d010200a438687670df6042c57c8b6b04e62d8c5b2470d804e005c08f807d010201fc38681411b661de457c82730e451de668d870902161de2391cb4516da2d94193822916cd1c365878b83178a2f241938273178208a45dc46f380fa020403f87250e460b9c379870d06ba2c3c5e2867504e61cae6468cda8e1b09ac0418017010200a41278b110e6e2eec36082108de71bcc04180810e560494400824f06aa1cdc360870c9003020c040807f172e134425a8b9909561cb2386c72304d601f400b80810052084439881f716422ffa37cc34d16a6366404180810df21c94391870d049e1cdc360873103ee1c4c66d470d8e461c3467287138cd21b7c62d470d8de6029c00b80810e1a2e2c092872a8e1b04cc09c807114b51be60138017069a047c1358d990106) (q (ReplayFast.packedGroup 6 0xf2c08780b901520a22087c0b7015207540c285dc81ab034c044806701aa2fc40878beb032a019c01b8b1d018a065c1a18067163a03140838b8b0245065e0338b1d018a018c5c8806517c6041c5c5803702c22e640cb8bf7033e2ed20cbc021016e05641a880671b262f9c0cb827104622f7a0cbc06500ce2f8c0ed829f018a0f9412a410f8112019c03180d5172203b40328be3020e034c5c580b7004233e414d86010c9218846918bf7021e05840cb8b1d1732364c0ac8be706a235c20cbc0d301aa0656033842508462fec2228bf8821f019c0318b9101da041c5c580650c3e2f8a06ac1c3032a0354069808900c6019c5d580ed02720334087419581aa034c0448139019a02dc054806700ca018c010801502c205ac0b181c3182a2eac5a08bdd032a026c0ac826b06a2065c142827f180e30a401c81d7053e19320cbc021016e05641a8806300ce2eac0328c15186e065c67c8cb30c02312c3248d931ade30a20e1c42501a5065e033802105360a8414f8c331b26306a0c9c5c90bfe12820bfc0b70152008400a817f175e026a06ac0d5032a018c0338197099e2eb2091c0370c09035606980890272033401b80d50c0a18e206ac0d3011204e406680b700ce01940318021038605840b580d5164a2e64583815902460d7c1b08b3b0c4a2cba091c0670112034c06a816b0bba110c2118b3c81ab111421e8cf70152058400a809b02c604e40668037016e019c032806300ae0084141828b06ee05645ed8bbf17962f645e18b8707b200e4076854d0c05034e0338061011202e4054806315a62994076812307222a2409981950252188c31c80d515d2064c06380d3146a2b1467b8447078a0a1c23d82da83270184033806314ca065409981c3032605ac67b8a3481ab0184033806314ca065407681330252188c31c80a9002a03540e1819302c205ac51a8c610135153603c81db0be10e46030806709aa13445748aeb0dde1fdc1c88ac50a6e14c429c87eb0fde1fcc11883b989c215ac280439180c2019c0318a650342115c0328aa900ae0a6c06b8b68834702dc010817906be0562091c06100ce1844574808900c629940768ad30772049409981231512134457584570c5e17742b9845700ca019c0308aa9017202a431b81a305360a841518ac51b06167457641a38d0201940338061155202e402b8023014a17cc318867d0c8632ac55d826104c60d442a6854b15ce2bb41c881a314fa0d9456e46818172019c030802300f201ec55d8ae70a9a098a31bc0b90152019c03080d7158a15ac1e582da8c5f01940338061155202e405b80a900ae008c1e381d5030a0de41c28a3504c201d406586cd15750ee6317806500ce0184554806314ca2b4c05c80b70152008c38c83b90bba0f1c0ea838306f20e140bc834f04c229f419186cf157518be044806100ce2b4c544861115d203540c985dd0e320ee62b585390e29064e030806700c629940ca80ed00ca2aa405c80b700ae1a040e186390c6e188c31786b91a460c8c56e83b907560d441af819314f91a06033806102d628d405b80a900ce0184010801502c2058c5e0809a8c230184033806314ca022426a8a8902661c6429885390e1e27f438a459b87f613fc210c5bd092d105624384b1071f10e424b40098a1a0a6c06980090812002c00888ee842b28cc10a8ae0811328fc1c7806700c202240c38ae11512135410ac42115d1061e0308417150e1354519408b80ea0a6c064861c81132a9c51f838f14a2019c03081970116291c5698ad108be105456b81870112085451740898c22018402b802100ea031c020861d05420a7c5678ab5011205840b28d9314f1061e030806715a6018c52f849f08be1a02045caa7147e0e3c528806700c2061c570808b1495116e67b84d68117019c030842115d2022c51a8215888e17745f78b6681170184033842115d2065c05c8023018e010404585dd06262fbc527816106f22db4130832315760a7c0ed8214811702e4033806100ae008c2b985650876098c5738abb08b60a7c045826f04e22b141188a98830f0e3c51f8a5103722a9c25d806700ca061c26b86950a1a127c3f787f70a3e14e42cd87f29467106c5dd4187871e28fc5288aa7030e177234ac06300c2105c531418788be065c030850d082e29241898a4f1572061c1bf8079053e28cc1a780c70d292a9e51f838f00ce01940308aa9082e2a9a51fc423147d293e0108015023d01ae300806a947f107c1c78067147e29362128c4c947f019c1c7841f00c62ea426a8bf9026e1c64355c5310a7214dc38787150e1615a427084fe8d2b0c8c10c438f892a0e3a25fc06300c2065c0d08a54871f29441c78b4d147e107c24f81a108be01940308057149e291421c850d149a1aec34a86ab097d28fe0308063083e28fa5b4c61d0d031a0425f4b4d88360e3e033838f092a2df40338061084a292a362c24f18ad0e3e528849500ce110c2ee84d516c201840338a4b00c62d3409b80cd034212ec05b8439088a11ec5bd8aff00f6116c01a86c516ae0e3c320816119e50e3e0308067149603340318b4d00ca2da405c80a900ae0d441b9837706be0b6c5bc8b71064e0e3a362c1370d89328609b8b608d8b03343624c4f893e1fcc29c87f6984315cc16d4bef804200541c08385023d2f2614f8cc2978f162433f4bc5833e) (ReplayFast.packedGroup 6 0x15bc40042198216189206dc2190dd6036a39cc17b06d91c6627685c28e2b0134387c0dd01351c2e05d83688e0b01c4121470386de0dac15782628deb0b7c65146ef824a07dc5c940db8ad619e406d46cf820e2c2206dcd4b0ad611ec26b80db017e1b3a10cc2190dd715ac40046bb991a1ac418386bb09ed1ba627381fd0a0112762ec81f3093908662438219096615ac0aa847b09ae0754372c0e70b551b3e05784610d9b075426b46bb87e6041c24b46b98ada352a355c48700aa1aa602984968d4f16ec29046a58572169a34fc2f506e1036e21b8ccf003a036c353427f873209fa34dc4b30d3316e42f4469585be173c2fa468d8a0e14041ff86a88d030b541e645f38d1a17ca33ec5d7068118ee27085d70c7519460fb862d8c5a316a16bc2d7018519363da8d388c9311ec26b464588f6168a321c2d719d518fe34586c28c7b07dc2d8c2df06050fb61f685b08c730b7c31c463b8442148231cc1f3060518de1d0862f8baa17a213fc27f0bd118b616f869e8c4b12742ec4623822600ca310c5330a6e247230fc1251b39186e29985371159184e21b846108a51846299853513d1183e1fe86a48c170d2c19d460581ea047a301c38b1939180600487e48bff00243e045fd84420cf22ceccc90bb10fbe1f784368aa30e842ea85ec83d707ac635454d8ba614920d1c5750345148e2e387b50f1906b60d680fb02b512fe0f98504828b0e640a244178596105a257cc8d061112765d986d6876f35941db44999a8207ac66d4457834a030a221c0090ee1108e45785331159105e1028296855b002439441e783ce0ab413441458bd617a42e98144857f081c37240d181920afa002c0d100090f966d88b2087b306c469441878b7e061a1e3c03f19990f1629489e287230aa46c8405181ba014206cc0fb01b10d0e0678d9485470d3440f41a185de0682081c1b102050a860d88d2485371544644428b855a318a144c04f04210a1e3d8828380ee01e46a0427f8b760da2135c1f704f108660a880ee83f334fc0fb8d490d85077e17a833c83bb15bc3bd85650f0234fc35f86d90eea317c3c341d78732179a0e2c39b0f31068e1c4879883430dd41b4418786d60dc41bb8c8882ff16fc290416b89c6158c280416385de0dd41b5414588da0ac42a98592828714d42978539142504ce434852d10c504a629385350a662792087c9df1b022762081c103095d03be24384b281db06c46af40d58b860f8c069c4ed006502ee0f38c84814b347c1d540898aca13bc2188556810f0e145bf406b83be0892028c27f007b014404d402580ee03c40cc869a8047012c038400d817602e42b58b588013003420f806b099e13540318061004a00340448a5514d612fc06a85dd007a008c0048a20807b117c0318061088a05fc531843d14a60f5c53380ef02c612ac2158645028900260318061004a01ac00680d50bba13542678a6b097e295404480b7004200f4063816b082e298c004826b070a0ddc04381590c16294c31684390fea12ac533400980c20094031806514b20034286845f01a602e4054800914ae075c5b7864714ba0a8c1e282db0b3e29b2004c061004a018c0328a59001a143422f80d300ae08c452e8009053623bc24e8499014a086417481dd0b6a18ec2fe81c5075e0caa06ac4430d2901ae0318061004a0034035841b14d1022e307863d03f100960358089001a00940458133030d022e38c86ab004b03b4069800d011201940308143025204d4012808b15021434291408b80ca018426a8aad0a1a13443f7849f15e1009609a8061004a15ac2218a8d09a2313c57840258a12019c03285d30a4213a409a85dd0922041c032806100ae00945408a8d088a10e4267847b144a2a2c54780d508b21aec0d08a830d32022a012c0bb016e02a401284d509a20f1c0ea810f02f2113c0cac4b3086d050e044813302531c641fd85370e15008e03b807500f202e405b80610042008c0948a2314560d84130838502b104a603b807b00c205fc21e8a7e82470954328861a81ab02e405b80a900c200841e285dd05b60e14143837702b229bc39e85390e71034e044810701a62d4c030800d00c6035452f841d09aa2d1a06ac06101a6022409a810716a6135406a40ed88360032069c06b00c2034c06acb6b15ad034e030806300d6297c0068703093e133c56c406b883e003201bc63f03f10036044806300ce00345d280d3026a035401b84d5188e0344035800d01a602240318067174a04d407680d509aa311c06884d11892068422b8123071206e405480150c4218b40938323025230bc6c383c306a206542ee81a306f20ddc5ea809b028605a459c412980ce0194609806100ae008c15c829b0c2601e403a8077183e2ce45ea82390502359a091c06300ce2e940328c1300ae0cec61f82a1064e1bac65d400d8112034c06a84d5024602e405b80a900ce019402b8283026a03b43748289078207542688161084a305461b8c510536033c67c81a10c020034310862d0c260c8c09484bd07560514382815117b90a26141806700ca109460a8c3718960a6c0678bc48507019c03184251755070e15e83b68247048c1e58194832f108c5264195817202a42b58c208247048c1e58067017202dc05480630046075426a85dd06f20e141308231084a2eac6038b41185204d413886f48247)))) (q (q (ReplayFast.packedGroup 6 0x107c3478404800304dc002841d18ea197c00780011a5d0ede1db8ce4975713ac2054ba9808e01c218cc38106312e962e985910bcd2e4e69685ea97170e046304b87870217725bec4c909ad2dee0e98b6a96f30b845b8c10b19451df62c2877c96df0aac6c54b6b873e0e740614b6983a60f425b1c4c309ad2d662ac828b0a492d5603e808308a12c9603f8083096d2c8e2eb82210fed2c1e2728cb69607093c6354a8788022a1a19fc5bf0b6e0cfa57ec5190b852ba61bf81d103212b862eb852088b7100422d4aad890e122c0af41ff89ce07fc28045838af2160c13442f985f2057a542c1a9031129a6019814f14a509d61278274948f2d445428b55148d289657e8542943b09b41d8499f87f2122424b496b80fe02041b74959964630141378c008e13305c3848bfc87cb0f9460c8b2d04e62ffa49ac5b90fed23ee639851e8f83093c1ab47a385de0c6a3a7c1af02bd069e1a0833d036604aa0a4c1490316069c082414d829a12ca39cc5d708d2170a2f7c2990bdd1ab63568542884b0d0407fc0ff0b85106e20d842515a5044608880328d9f0bc4179803288b70e0c1fc845a88d30bdc17c803288b7046c3d1831f05e200ca1cbc2ff0b8503de07b80f90b850e5617c833c87270e541cb42a78ace31da0a8cb71089d052e1bc815103a20e4c0a8845b0f820a9c234814a854f110c0a5c14b054d116e0a8860108b6052e2dd8da903a20de451f839913c6179c0a583d1098e0aac5b1445b8c020a9e6d481d106f20e645b7893507a20da426382d3197d054658e815082ef267c49f812510ad05460a882f505ba05dc3e0862108d20a9c36786d712b1054658e8a2502ee1f040a8853311f505460bb815108b6137429b85330e72272c4ea8b07129d1ce629b853311d11c0e004874e88d300243c986510e9d116e3e0862102ed103e47c81f712650bee0f9823882ef2c740bb418187be103a0bbc7c1144a0d3c300837908d205dc2e082dd0b760bec3078211054e041c24a81810bd2179c267857508b61c0c12e8af1084e091439c844c8e071afc64683050ddf24e429a891e88b723f449b896d13fe1bbc43c425d89ba15020c0c2a70b821bc42dd837907460e941b18c8b0302366c0c680c3098e116a0c0c4d509a2060412e85e4854f17041bc86f915c1060624a818108990976236870282ef0de42ee87c1144a0d3c3008a6916de05dc1b480bb12d624d426384cf054e064404a80910892097406142a786f20da405d836b02a2046424a817b089a10dc018826304220a9c11d496b86f2073c2688b6b05b6293a0bbcb6f06f229a451283a316ce05dc4b581cf09a20b6c5278aad048628740354aad89a234046378497003616e45b48224949f0904024823a82ef0de45348b6f07462d9c249849502ee178426b81cf02ea332c16d8c7f048528762e98b6892d70e8c5b78379032224d404884c71af124d65b7837916d62d9c26b417786f229a45b78b6702a22ba42e1817502ee135c23583ee8f830de4177811b06360d343e047eb8a5628723e0cb1d12d60bbc1bc811b063e07cc5278a69144a2c9449a80090f261d3c55687c118b61b643f5496b86f20bbc08d831f149e29a45928601126b07ec5ac48fb926a23ec328896a87270e4c58142d78ffa19bc16b83a308c90b5e3fe85810cde131c2d483a305ad25662ec85c90b9614cc4ac46f189861bc23fac37902961fd25b8c46b199d2dbe1bc83a502960daa5b6c4c70bd51f163e285e496d70e8c1b482b10bd52da62f284d70b1e1e7a519c3a314660da20bbcb67089a05dc04884d7098e030a5b3c47d08ea030a570cae1092d2d8e16980c2951f0e246ce40d389d6034a276c4ed151d1c2e2448b468d6f1adc6bf41df874217540ef415182a20de41b584870e152d665a08b4d98b22d1e1fa8496968307ec10380328c9b109c3264b3d8ad6114a59dc5810ffa169434985a2964b045c103831e82470a640914b21848a15d42a14b1d8ad619e2385cae90bc21bc2350c3050d42128a0efc2f50e16077a584c2df16c5293e1bc802d149d2c1e0fb82df090a174436d85b08e07020c65646b585be174435a446988d204b401682fd0e052bc626e854295d3365c3814ae18c1e0fd452646298cc618a2567c0ff02592ae62e985e6955b00243f04aa781760cc41b44a3f873228fa547c21d0a4129260f08a48951b13842814a8b8ad2141a544c04b04792a1e1058506950315bc00e809507fe184a536c2df0b960ca23fac0b10fe91bfe00486fe94d729341b44a6980fe00a43814a678226125a531c4df0aee150a52fc5391231295e49a85391235294e1b5836d01022932528c07f01020db2527c14f0e0528961bc878d029e0de43c68a25029604aa526c2fb05fa00ca4a0c5d90b9617244a04a3f86da0dac04085bb147d184e309845094930a9c1314a3f873232441b68a338562179a512c2f507421754385834485370da414d85c293c70e642f441cd839a0f4240fc5d70442138428e425d892e097462c422384461fde290851d08e2102a3fac0bd036e32423f9c56f0cf11fbe0838ca28fd70af41bc86570d0e314c13d8245010a0da40c8838903720ed23dac3890bd51e3617a83a106d51e0617a83a106d103562e980d48d43198c350427f84fe14cc29c89da84ff285429b89e6828b0dcc0a2827e8eeb0af40fb86e68e7b) (ReplayFast.packedGroup 6 0x174c28d85810bfa0eac0658389030d094603e808104e60944513826d1459094613782711529061e03e80810f4e1e244188763057a2acc51682710dcd023601f86c1010601f4040807f05260f943d3882b0f960dc40c38d990f7e0df41c58a7b156e28c456f8ac314c209441278253019202320c3c6c100fa020403f836d0956061c2ed8763177208a455a8a2f04de2b021b8c7cb0f4e02cc040802900fe209c112864b0f7e0dc41b685c10c29192e1be838b0a1a2a921bec08100fe2aec6428a7c852701f404080410dc215c41be829287cb1b0441587a70166007c0158017010200a403f85f70f9617f43b183e5044a08ac5dc83b90bb620c452982bd0f7e0e2c1278c1887cb17dc3d383e5104e120e2708bac87cb1f2c040807f09060f941c587bf06e20db42df864a89071b0441584df0f96020403f81f304121e242d883e50cc20e2c34a87bf09060db430ac3790c1b2c946d545fd80fa020439145f7878e035a22fcc0d0a1a30e201fc45f007d0f9603e808117fa08d41f245f186ee0a4a2ccc39905961b8229fc0b301621b841d543e5851a0f943b1417f8b7605fa0c3c51f010201fc1b881870d4d117e053801700e10d5611587088687020403f83a10d3d00fe01f8c62833b020455a40d78082101c3704041810201fc1a1403f8a120d54040807f0ba62b7406b866f033a205c41588310a6a010402f803f080e0d0c370440786fa34f201fc81706021f2c22f84ab007d017e11085210b7e0cf2020cadd1056205c180866f0ba6142405a80b30162029c1e387cb08be12ac01f82210a4216fc4018344807f1efc02f808300fa01cc040807f0f4e0b7c6cc838b14622b7c53d8a61156e11641ed80f104a6101c34885f1008200fc35b44ab810201fc678445f8f9620c405980a7002e00a416d876304222fec15e8a94878f020403f834b0de60d0e1b9836c833b19bc2e9807f102e20ac3c48163033a1cdc1a685fd0dc1067641885350a121f2c1a1834903390d0e03f81630f7e017c041807d00e602043d38d99071628c456f8a7b14c22adc22c83db01e2093c12984070ec61a4410185f1007e2a5a0cec2ed0166029c110831905b6090206bcadd033a20ac0418081156a2b5406b853f15b5035e0ce808315aa01fc53c85e30dee2b6440340cb810201fc1ba8d50818f01f40638a2d0686035c26a8a38818f032406580c715921354541419d95ba14241aa808300fa01cc040807f102e20ac26e8a3d0aea178c2c088310a6a0f1c53f8a37157a150457786bd033a117c36384ab15560a7c0ed86470192032c2cc44ab810601f40408229045a18546d643c795ba20ac51e85e30dee201c284807d08b20f6c20386910d2e18342fb8a93179229c42558a3b155e08a41168a9b078e2b2a538c07d00fe29cc5118229045a29c41e38a769527020c040807f14ea2afc2558c74947b01f4040851f045208b4146876315d628f429f827394562a4c1398ab2947b28f4566827315392bae041807d010228dc30a8abc95bb174c2748c2886ab318c03f8a7d01022aec05980a715d6174c57685e30b022b74637883106aa176c3df88011a961f2c16d8763057a2b12642c35515b92bae03f8a7d01062baa63ac4b5100d31be03f8a7d01022aec00f802b002e2b7452983550f7d2bb60408abb01062b9c576851b0a7e13a44154c63904e205c29587e695d712d457588068d1b15bc346458384420b342b6823d008a0a342d585a501ca160c00d807098a70dfc3a2442187f6108434747198ba61c62628c42d098212c2360c08101061b02147c38104060a3a627c42704b931360708048989721240fb88729893161c2d24c3f85c230de127835c86cf0d9c150829a872b0e546744425867a0d040d98425025517f617685fc81db12dc07684b08e4b15d43924c298b12146a610c4e10ade326a572c2050ae22b9260dc2050ae214025b7c47316dd305e1a7823a982b11cc235867e9827174c2c4851c80b7016402d805f14c9303e2ed818c917b14cc45e4c078ade141a07cc0f501f212ca602c3491a29300623d844a97ff15e433f4bfd987e14346074b618b2611cc2f44463856209a2208c46308212d5e62b838b19c52bfe5b585e882cb2bfc5b0816516ad2fee40b876303ee1e22045c03f04e6022c1e34bf986f60c541ea40d1806a03425fbc37f03192fc60f6826097df06bc1b2864095b312ac56c4aeb95d612ac5734beb83da321a5a1c2e706b106d60da812e94832d0c09b8a40961f01e403b8b0e97cf13ec4ac4be38ad220925ecc56317b12f7e26184b297bb03cc096439386e60e4c0d08cbf07992f6e15a806a92b30154108469d86ea0c7a325c5db0a0118761bd83471a291856122827112b110ae1e481d484cb06940ac408d87b6116402f807b0332187430a869d0c9618342158255028202320f7c26504c207bc2ab4bd989c615625e5c57b0b492f165dd8684978715ec2ac42fb85720bea5e0c56d18ed2efe108823c80db0d2c0364bbd8b9232923acc4e90eb12eee3398bb2828b15ac0a24bb585be2dc25d9c2e106b12ebe032806306920bb42ea8340807700ec0374bad8ba61482037cd7300dd1ebe173838b06511e8e2e18493063d1d662b38d44882f0df420b468f8ade1d621e3c0c9078d197e2b287ae83ff15c40ff401186ea1e8a002c05b1779000e001801108b2)) (q (ReplayFast.packedGroup 6 0x1dac01f80590fc614c4610882080b31dac01f8003102214dc3f1403f800614cc29c852d0fb230843ef403586fe33f2015c38302361be2012c37312d5000e00180b50056102a001c0030ed6059200bc0cb0e75000e2848003019600fc034807d01021efc00b87a7004a147c02c805b0dc21d8c29f87cb0716017c415824f006a2cb202fc083010222ca01ac035018a020c0408c251a62308a02dc07d0102080c18c822d051901662dd85bf0a35009601f80690006005c065807d010200941c0820300b500966cc87a70f7e016405980a7010601f4040807f0dc21d8c29f87cb0716160441882db057a2f3c60c8c33166a30d45ce824b048e11641ed80c5006a009200bc0cb0f7e0d2417682210632147c5708241047e1d8c2ba84d909d20ae40f9882b04ea093c35686528007000c03787cb0696005c2eb839b00bd005e01f80d10ec61e24040800300de1f2c57c87bf05c20d2c03480170052209c0b282d5048607cc10886c117c620ac2ba84df049e0e6c6d285430d021afc361837f191a196c3a0830702d209e2068c003007e01bc3e5834b00d201f416582cf15ca090441888170442149c413406f8ed60eb4001803f00b201a405a80b3014e020c03e808100fe20c4037876305b60af406888270a4e205c360882b0b2615dc61d8c39183a2f4c59b845f08b20f6c1278249049a031401a80250f7e2e7c19c869e81a3005c01485d70442181c5df406f906201bc40b85350fcd01be2b882051772059202dc5730529007e1278b56800700fc3c487a705be016403480b1010601f40398027002e1c6c098801f0e82047c0858c990cc2199406885f700b60f040378b4916ea2bec5bb80f10005016e1c4808300fa01fc5a8813902462d2c579805b077e2c040cc81370bde2d72068c017004e047c0588131014e0d3c0ea8a46803f00fc3d3871b0162009c09880b301a21f2c1a7801f1b360de43df83ab07162fb409b8ba0803f0d3c3e587a70e3602c401381310242007c1bc81830f7e0e2c5d0813516e5007e00f802b002e01fc52987bf07162e8409287f882431e243d3871b01620b7c059838907560de437c8107060a065c3fc40d182c200fc03e8081075a17dc1bf8d9b07820f0c0908c1f185e2ce414c826f01a1048601f841f0fcd01be02c808300fa01cc03f8b8517ae2c4c5ea8121000704941ed80c5006a107c001806e827301a40ce813502722e020ceca41169d065e2e881250d91031e2428694811b107c0cb405b8b9e0ca4195850d194100fe01f81db0bfa023436080811056209c3b1819d00b61efc1278237045615a42d580c7046a1864283405b8686016a0cec03f03b617f43b186c11056016c1a187bf049e08bc1288229033908be03e8081045e0d52115c08d104e00fc360882b016a02cc0408593106215dc615850d1815076e0ed803f00b602340b282cd0ec6209c360882b0102089c1198237049e0d0c3df41db807e02340b28569030f0fec2834165904e20c429787e6818f30242868c1e811b016c31d803e80b700fc02d808d09c2306c06381650166029c16d83b9044e120a0b2c3990081031e27080c718361b82063c4e1016602c41d58c1b0166029c33782da811b016c01f86c1016601f40408029044a0234063816503b614fc0c38231045609cc11b825304e21d243a5864b0e99094e54c850d152108de55d850d153d08ae29f80810f6e1e843e3881b0eb6093c1c58ab683b700fc05380b3018e016c0b282db0ad219e4065808d00520894058807d004e005c03f81870462047c0ea81db0f8e1cd43888a6f037e290a0edc07d010201fc139822b0a1a2aec54c81db149508ae03e808100fe2a7c5488a4503b709c4537871e830f00fc02d808d016600a4112882715461434569416580b6035e2cc85f6818f00fc2b8805b0d8202d405980b100fa020403f841718360b342df85b70b2631e41d585e6811b01f4040807f011a15c420b8c1b046e16fc63c80d6811b08cc11b80b3014e023416d85690a0216f406380d7816602c41d58029044a1e9c3e587bf104e0e2c5fe40c78ad219e4306408d810201fc06b83bb0dc20dbc2df868e80b700fc046818704a6016c1cc8253018e032c1c480b30052089403e80810f4e1e243b188270b9e0b7c60b81f3046a16c43308665065214345d38b3882472e640b240c780fa02042b885f080b700fc2fe808d030e094c1158351016600a411286c10162020c0398027010201fc09880c704aa1d6c136805b158a2b1c5598a771542297422c829f03b60664323405b80b600fc36084f5010601cc040807f057609bc15e812314ea2af452d853b033211642f9426d810601f4039808100fe28ac51b8a35144628b45148a2103b611640cc88ee84ab01f4136825504e728d42868a2884db2b142868aa084ab016c05a80b3010601cc040807f0246142c2868a9f155629cc52c8ab104de0a6422c81990b261654160412380b6020c040807f15ce2aec53e8aa914ca0a7c0ed826f033203c43ae82550246193c2148631028d094e05980b100fa0eac572853e845702cc0148187044a02341c4803f00fa020406583990f221dbc3e382df0b9e17f411e874d03e60c0c33086650652143455d8a3504de2b120c3c08d007e061c2fe853f07321f2a0c3c03f09c2174c290818704561a3a0c3c03f011a02cc05883ad09c2) (q (ReplayFast.packedGroup 6 0x1f523efc38b143a315a3e5c1f30c59142e0838420864f14b440443258a66149c41142fb870a02642b9829680c717fc032806300c20024300832507e60bec3ef87cf055a1bfc0df850b171a1f2c3c9832719391f7e22182fb0c021ede3db810700121f342e48bbd19461ea416f89f90f250bee19283f30c0200242ff80b7015206e40ea87cb0f261f3c17d84428f9f046c1c187c7892e170418d43258bfe0c943e381b90c021f2e031806506760e240048d5d0f990406031806102010c9637f8009064a1f543c980630f9a04941fd8ba28f8f018c03087b7092a2b445d886fe8f6f018c03087c6864b00243c986010bfe018c0308325092a1edc0dc87c7948e1bfa3dbc00905f6110c00886030f510bee2e585d90dae198c032806105be0c0c17d859c8f4f0ab425c87ce864b00243e6860100121e4c2e580651822018c5d18327187a176436a832500ce310c24f849b188a17d429485e30bc2136429287da8833295420c8b908f4315b45c34795827e2f7a2a6c4e90b1215323c8c5bd0e651e0e1ba8cfc8eff121c62e476f8b92172c3ca461196d613122cdc56f0b35115e1d0837c857f00bc0108737057e301213fc99d0a6a26120b2c27f142e184450f407f80fe115a007c00f001605923aec07500f62c5a247cc59092d12362e1848f091a00ca34ac5bd0d2915662ed83a10f022c842f342598ace13c412c85588e4f0e04393475b889206421b1c157091e0412062c1af06c603123a6c0db05a11d2e2f38b6f0bd11d2603c8075165d0f361cc8236868f1eec1cd834707991cee23d85ab089e037401e4737869235aa39ac5c10912122c5a08254807b113c01e844a8e47130c1f2471f8baa130c2f4464f8bb6193c16682ba8c9f0e1432788c88e230e9c5d2470988521492327c3850c9e230429a88ae8c9f0fec2ed864e8ddf04fc37746d98bb60b34102816b0db2169237bc1410ce11b662ed82050c9e355c0ff86d88de706c40ae4671871619c434846ef978a0eca36cc4450a291b2644784b912bd1b1e0d482908d8721bc356c4b910751a9e4c784b9112d1a7644884b912e51a5e45084b9136d1a1e460853511910ef61d986850d0e198c36c83bc8d2b0414069426f84de21ea348c38b16851a0e31086ee8d03031464781588cb706bc148464f840a141a325c5bb0b8204e230dc61b117d18ee2df85bb0a3a0cdc2f346318b1235da0e6c37f039917f62de85fc829713d40a545f78bee19ba094c0e9025118a62b58c008c4713a460941e583ca2f9a30cc561178518562b18d0a8c1b15845ff460b80ea2c3a2fec48d126917de4fe8b3a8be70dcc51f41e380d60902029c05303c517c608c811301a517be3fe84170cdd17b61c5858e8b9f15bc1fd8b0716ca16f427384970c1e188a2e6c5730cf116d61c48c968b3f0d2c26245998cb209ea25bc13f096d163e1738c968aff0884305455d926e295c2ae87fd126e24bc298891a8afb0ad4120401d891200745a3455d88f615722bbc3a70f3115762b5877f0f06168c2d584c309921df42a8c0dd02a114ee04981508a37132426382c90bc61df40e983d2899b133425a84b1035e16e42f645198186132c2c584b5096219042dc85bd13c615442f68d690abd145614b828d06ee118a286c1250781142e5f08b95026e2a8a284c2b304490a4e1cd8292898b0f342f444ab8aca19e2115c5630455120e173860888bf2bc439586be831306440c48379155907a6110851903b607a417f445585a60f52000c455000110ae26d85cd0b690a06073842a845f138c128856f0456197c0f0804f050208ba22cc5d3098e163c2f243cd879e0f345b785e6851f11ac147442987d6102a20bc2b31a0510160568d0487d315ec0e243e58ba617a2148c2910bd10f6e1278a62878b150c6d183568783042c09d862919310ed61a68010852b1574220829482870e2c62b86830769043e0878143077614dc2988a108777050c1dd8a18829b13140a643bf8aca2e0a1ddc4f502861faa133c03104c2099c1588088877310cc68443b78ace096c1bb829486fb15ec2f3437189122c8a1aac2c718910cae2bf857c8653140c28385bf0bb60c7a183c3fd092d0be60df810b076d09c613885c90b8e27bc2e58953103e27b429b89c2859f0e140c542c1859a15b415dc47b0b550a7e0ed834085330e041018c0485270dec176861d068e33841e6428f87c210da139c5db161509c62e485c704e212b42c089ee84e314e42e489c2803b00bc00e811e8357020c23581aa84df2324085893884db0bd417c42558706356a129c03309e2097c128c4331a1d08be04d80ad01be32041314095812a2d34117424d81be026a125c09507fa1142124c571040a2ee2123c2b71b1d08de1bf83d0846706bc54241298556167c16d410f821e0f1409489ea845f01f41bc809514d1049e177869c8073049c65880388457138c282419981d206620cac54f032907b62b2867e83b7145457e419d8bca16dc2ab4199855633620b2c005080904e60f6826881e334cc078840a81ff03f407f413180c2038c061412387c635b2090c56d059a0a3a035c06b048504065d88ad081e30fa424b40d1898e345a007ccbd000a003c20240c582020562040c0e5175101be26e80698b962c2202fc2210481016e12782bd16ad00fe2b7803e80b3316c64a8c56807f0fec5aa40038006) (ReplayFast.packedGroup 6 0x344438246f9806e0f7415985d509260cbc2e185f1021d128601b85dd07ba0acc1d386f9094219c622c810e89431ce42d78cd501850ace1a782b287bb02c405e80bf035e06a439c8447181d0ace1d580ad056604361548a4e806f046c1c1802b0bba00dc08682cf87ca043a01bc11b071200dc4c189eb10ce272c62f86d50cca163c39b894e83b30e0c2ee802b0236043639a8109892e13443ad403782361cdc01580130e6a046c24b83830bba11240c8818f037204fc2998985135619c44a8401392fa277c4ee89a310c21ca448b82e1138a17243eb87d318be1b5c36a86df1946198c3398c930d16041c084810d19b60b3c1c4838b129617542f484bb0986273c24286090942128c0ec83dd19ce004c0e18036859f2ecc1d982cf07611ca64e2897d10c2046c4ef8c5f0daa19943ac838b0e511d662c787298e6e252a16cc4c905b22da437642d985b20b243768b6c8a1b0b4c39442a18542056c17e829a80af130c02b42d78ffa132416b44b7837e1432247c427096d0026004848e80ff002403f461180121842246c00909191a56004869480a70024029473580121cd23a5c0090e9517c600485f08a37002428d44c5801213122e7c0090b9d190e0048642835700240d5473980121fc2069c00901a50cae004832a812b002404a41238012048a0ccc0090331091e00482468e67002439c467b801219ea394c00919d91c360048afe8e07002453546ff80122daa37ec00916f50e4e00483928ddb00243be42d780120b5a367c0090d9d116e004845a8dcf00245b34469801211a2350c00916811a4e0048a4c81ab002406a468d80121a3232ec009197d19060048d78872300241c84601801234da2d7c0090f3d119600484648a33002434942c980120b22061c009018500ce0048032899b002462c43bf8ac217da1dcc379010e35640a542c389861cca12bcd4d0956052a031c0090ad615ec3aa84330772018c1df84cd04ae0b0c3158518877f15ac2bd843307720efc0f785b7055e0df22d0cc730a490306004837f0986346c65785dd0b42120423c8b6b0f65018e00480c1015e02fc0314359898601942f48575071209742d783588bff00242ea85e907521f122fcc3831ab1167e2bd84c300ca051467785b90baa18646b48bde8abf06fc08585f8878b0b9c26e824f078914ee19986e288c7190425a4251898610cc0a28733096a09442dc8d690bd1110e1d8824505721de2174c5d505d110d62ba8c4e87b300242e9845915fd0b3e09f82bd03720b3c47243d780121dac23d856b09920b0c2d3857b0a761df2134c26908c60abc2f343d58532252a1e4c0090ed611ec2b5857b0b4e0f2426484c70c850f362748b58879315ec26b8cef0bca17546be434787161b9a193cc7316b10c962b28bc685d70b2c17d42e980120e6c2cf42ad92fa14cc4c142938baa0a4a151c94f0a662542129c9a90a6626aa0cec0090ac215ec2d180610eaa06742ab86930b6e0df20dec0090baa0d1a0acc4e90b12157a0abc43304a22fbc25a414589861e4209ec84303ee2182088c88703ee229a080c0090fba055c12940ff8ace352a067c5c300db002432e40678b121d62032c4c30bc9018e21a851880c315845e5405793c616e41b984b1028a177201dc5890fd100e606780388043002408b8110802b03cc095400d81fe04aa004c063001a0dfc0e885dd002a002408d875b0f9d002600a8063001a074430080090f6e1dc200ac063069a110c004834b0f26180403082cb0e0600341bf85dd0ca21f52006c06300c2015c00a80210076047c37f8b53078613441e483e5001a17aa02bc6ff0c02018c1a5876f001200ec3c980090e522ed4221403b80c2018c16a806700ca0d3401d82a30ffe05fc02b882d064a204a02bc06100c60d341bd803b0642019403387ff02fe01b201dcbaf0c021dbc00485d90daa1b7433285fb0f261bfc004810700c60d341bd805700761ca202bc009037204ec09287cc8077018c004810700ae27c41e7849507121bb43e68101192e04941eb82eb05d204ec09e81bd007501b6104806305aa0564036832702b314a4299881c80db018c16a820910190186030806d0c010186030806306f60d3426a83d4816f159440c406180c2180405b806d80c6002437f84430f9a0564036879282b3317c36a86650b92002403182df176a049464b8729055a0e2411b40b780c602dc010837b069a0f64008831b02b217045ef80090f4d0186300806300ca01841e68caf0d4209021e6c3cd03e6018c01080150bfe047c2688bf88d43018c01080150e1917fe004810700c6046c1ec844306961bf43c943cd820e018c03280610042005411c834b069a00243c98443023e172c65281d1079a1ea21ecc37f198d0f0608d8808855b018c0dc81d107821ca205cc12505be1a82054c07b00ee2e22031c063001217fc05c80b70152008437f87f906921e4c3f287db03aa0ab40df8c9d07120e2c3d4837502c6056c3bf85dd07b22d8c3f0c43b09611f6e3fc8b4500121fac3ed87f900121f841c185dd0a4e1f562b787d4901309542e084968ff31fac03180090fb6110c1a787f9020e00243f285c70bb21b5c33189f90f52336c0f98421001214a43ea48038ae2319a3fcc06300121fac3ed834f0fca171c2ec86d70cc6110c67289f90f511fae300800913fa174c3f089890a66))))) (q (q (q (ReplayFast.packedGroup 6 0x1e043c6863706ce1e62094c5d51102229c0098893079222ac1278af11a7215d43cc806507122294254835a82132d14009408f805607642ff4013811e004c08481bd13d622b425c89d5098633d43dd88e9129e04a4328891c837b004c0478109084612e429987e713ae130c57b83d9021d065626187d08313174c571412990ce004c45687e3011e0dec0de894f0252272c1c483991306163c3368673168604fc0a080e513a904a61a68129098905de09f814101ca275a0a1cbc70ba60c9a09ccb610bcd042604780130fb2277445389df0972273c24384c305860b4457b89db084e0f6429189d8814f254462f8946811f023c10e409589260454053408f8212025404789eb1396219c62f81bf0dae1b7c35e868b07660e2425c89d50986121c16182d10bd610d44f3408f8212025404784b9021e14cc2e9886913ae01940df84c3090e0b0c1688d4d0aea27a421388eb04ba18fc0e141098026108c04a40a781a6170a04ac08f13be004c45389dd138a21842e481bf0b3a0af46a688e4811f029c04a823b0026050c12981770baa004c0a1810f011e1c4411081090c4604e40b2818913d6272c4338c5f037e1b5c36f84b917ca19cc35e868b13aa0ecc1a98358831314cc43481bf17ca093c47582990d060be408582b90b2e2d7c02f808117e90036006833a82ef004c0a1818912e226ac49f817712820b9c36b8d9d0d7a06541c484c304a217ac1688435134d06260098143011e0a8c173838b03ca14cc43489cd037e062211dc0130846050a10dc5291151050e4be89df13ba268c45389c510c2317c2e481bf02861b7c2ce868b057a0ecc472838b07a9029e053821b043b094c4d1421b8baa004c047834902861a0c1708423043621a42af83890bd212e426189d6843714cc2568b7110cd050e4ef88a7138a218448b85c916f103962438bde814f004c1a78b8b021e023c22c80a701ca0594151825305ce0e2c0f2853310d222bc47581bf049e0af40a140a78b12029a108c105060e00ca0f2c9eb1396187c4334195913212e44d0415f815a0ad4038823c814f02242058adc814b26144d5838b12a10256052801309a21014020809502be31b405385e907ca16ec2ea85930aca17741c381e3189a332c18e40a7802610140af8c6d09a2025402080a50352029c0ea83ab0aca038402f859282bf004c26880a50ae60b3c053c40509a2025402084d50352177c0ea83ab0c02029c227845307c212441fe84690b86153c0ca85931a4e0a7a052c013080a01042688095014a0b3c63680130352335c2ef83ab065e0cc4214810f047a2b841a4810909da07943548210814b004c20284d1012a13540208573170e0d3c2ea85e9071206a419786010502113c22983e10922170c2a78195027204fc14681f3011e334c48b8621123d02562f581a90149010605780bf03a9004e009815f073201041bf85dd04ae12ac0e889df138a276c04a85c903b6245c62f8ae90dae041c65186bd0b660b7c4a585d50ab107d61e1874a82bf004c081c1030226057a0f4c39b0a7e1bfa0afc37f0bba15940e881db17ee07d43a7815f03d213241f241f589862d8c21d82d083d31d3c0af80bd017e078626485930bd5076e6d48091088e32bc26384c901861bfc16287b282070dfc2ee837f03a22ba40c58449088e125c0818cae838326140358cd28377057c5fb4013802606ec12b89dc8377004c0dd8257134506ee00981e906f2076c12b87d90fae277c43088e5138a273c15e85c918be167436f81b90d160ec41c48095122e06ec4a585d505ea1e640878109053506ee15e8c5f0dbe1a2c1d886d5192619942e4859d038206ec24282df0c5a04941c6852d03ea128c19684bd0c8d02561bc82ef0236068412a819103c202520f4c5cd0025076e24386f08173174405c41898cd6163a0bfc4330649043649d88d70ca22412072c97d13b627744d1894b00b62392035c06b123d038e11f80e30475012e11f823b0096038e0718070811f0ab44c2403782361cda009c0370026131c26184c9011e044c08c815f0006039408785d3174a17c42f380c302fe0434290417f843a13340f440e58026178c2f0808f01ca043c11085f10a3904366398766811f000c086808f0f32175400984c90986131c0878ba5044216240618109092e32d4147817f068a03643b341098b7a0dc2047c129021a000c0478ba5021d023e08685e7006e004c1a781090992130c26385af0186043c2c481db0b7a122c24481890fee023c10e803283b7030c24b8cb5051e13b44ac82330436076a119c23b026208fa10dcd750ecd04262648108821b004c26385e10bc6039408782210a3e18ec21440e581ca004c2648417075602b408641838b7a17043844109870a319c0848aad09a2062a072c0130bc617842638037069e0cc419784290a3e043a035c1f711d5004e167801301ca12542ed812916aa01aa094c5d3021d01ae00980e50306135c040849302260e1401b85e5056e04a403583a90dcd01ae15b834f048207a403540138006004c1d383a90ce21b9c39c4013806e004c1a786e3056606a41198045148e21a4299886681cb000c2ee84a118d20f74089812b023200dc15985d50bca0e9c24a84930df2086c2df82f7066e11a410880e508da3482072c73901860394094823884370d042e181e9043615242c98211015e) (ReplayFast.packedGroup 6 0xce6270860707be1fda199c5030b7e17541a2821f0271012e199833900950f2632184811aad0ee62b78012876b14b429c89a487270e9c2c3879886530d24104880b092a0ca21c6c38d0a5a297a1c6c91d0a6224c2194c20906510dc61fd861486bb15bc2cd8c070226014a1adc49d180d0d66245834086a715c463b4341841607f401943298006140c194833b89ca139c10e422389c2175c0018a8d08020fe411182b2866f02fc23986cc80a72c1c00184ff0b7a16dc02943318922170a197c0030a0e0fdc346432788fe11dc061432585aa355a009c0030026086e2ea80d104360c8e2ea83a9099217a217cc2510ad60be439d4303937214c44d142f98aea2bd20f7c1ef0ab503b624380ec85370a6c1a042f7899a170a167c5610af2168a15fc4870b850aee2ed85aa8567133439942ad874e030a151c5db0b490a7e06c816285370bb4199812b01e60c6a146c56b0e7509de28c85a2843b047410e425d8a3e14742378baa84a715ac2a88128827b000c09e42518ad6191202ac0551511090623c823b8082135a10dc6430251004e009853700c503c63dd84730389004e087801301e222fc11d821b0f7508ee00989f510e2175c07888bf1376317c0df86df0d160ecc1c485e90437130c10d421d822a00ca10dc4b9140908660e9834b05a60f4a0f2c4b9131506f644e84b9136103c60878459002627d42e485d7044206f44958219140a12140f28c5f1326329436b82e1020e182426c80f115c108662eb84c30bd218dc2fe83891326317c5ef86d7027e2eea009c5390025079617a83790f1a0e840e0c0d9068906f62eb838305da000c15f83490442069a029c053092d05562438c5101960bbc1b98c7d069a31fc0aa8393032f074c22a4177857205da0cac2ef069a0c620bbc38900d5050e08d83b4822315e441240c185aa04a2047c02b0e6901be165806b83a208da034c5a10cfd018e009808f0dd6018c4c289df0fce023c00982411782254447582e700d222bc0bb8cfd06f6247c035806f0cde279426d84b913ae121c26186bb19de19d461f89e880df247c5e08389038101a603189850026023c3f3824112a20b9c4e685d11782277c060837f014a275c6ac891f00d612144f48cdb09ba1b6a031c08f00c61bac00940638432023c00981e5032e06f403480630f7606541204063802601bc08882e700c6050c17381f7060614a43308cd10436174c2c0866f00ca0e2458189d2843727844e88c3f090e1e520a1c55d04362452031cbc1043a018c0fb85290286274210ec5610af6174c27483270c19050e24384c317be33bc09f838919a5018e03189148223252426187fd0a522532037cbc111c6130c3fe852911cd01a6009808f00d21dac1204069843207940de8013011e2f0410e823b00d212e444388a3022222ac242806e80d3004c10c81e5037a023c5e0821d047612e400985610af6221c4518111090a01a429484d9028622a211dc4b91115087625c88808437093c24384c317be0b4409f842706ba368c69c41978026023c10c8197043625ec26187fd0a5225fa10dc90512f21eb4009808f1782086425384850436176c11d821d04831eec0e2834b0a3508ee46b81f70af60fa449d80690a5213640a1897e84371eb45e08d59043608764bc88d712f624144c0893b090a07dc037421b87361eec16c81c4843306f448b897d03ca229c4e285c905c22dc443041e5811e00d400941bd811e065e1bd8cfd002502961bd8cfc811f023c0528868811f065c009808f014a1c0429482d710c5065e0528860827b15ac2fb410d898e0f5a047c08f014a004c427810d058220f2086c8430e022184009813d19b614a4330886319a219bc2fb83890ac231ac1278864811f023c00987a1014a21742e48861107a213c25c81bd10be219426182d1049e1932047c0a500261e8442b8835109e20f4086808f0bf21b5c42588650ce61b12086c0a518be2172052c0a5002612e4086819703b2275a0cbc013021a1ae405284b9032e07644e788e3122a09c40fb821883b3167c261874c832f1e0c009410d814a12e40b08013021a275c24384c30ad611ec6288bdf0c921014372807e821b029425c8013021a268c4d084c30ffa14a44d2410d814a12e4009810d032e270c26187fd0a52271a0cbc1bf0b92167415c81298ad60aea086c0a5037e12e40b08013139e25f4301847b0792121c2618b6312962f7c3fe81a50baa1a02084c57b0b45029e1278af0814b004c3b58109014a22bc45388991146029c16b821a814f317c36a86650dae198c44388a70026224c66d85ed03e6044444588810b06086a052c013163a029c19181290026021c08688eb123e02944e6863d05be065a086c0a7064604a4009808718b6043436b86d50ce619940de81d911ba194448641d98bda315c470824f139106f61e48012814f04a400980870772029c1e480130ed606f2094c0131346277c48b89c502520b7c0928b1d1b3a0e2c4be41bd8baa03442ff84c9098615ac23d815101221bb42bb80c2814f23fc468893b014e07dc60141298026021c3ec89df11ca27144a58c5f0baa17fc2b5847b19fa2c741e486d701a21324261827312fa276c32a80850122093c13b86ed0d4904260098109115e22644518c5f0dae1b5433986bd0cca04a444585ed0f06224a094c0130f42175409483750742)) (q (ReplayFast.packedGroup 6 0x25606586e080e301c4639808d811a018a00bc29306f61f1c1878209021e005c04a42b190f614d4439421d8d9e087214fc53b053d09861588260871b074c376431b81960bbc246427d84fa292214dc2ed0bae0a6a038c70f089901260248071023a0c820f4c37b092a004464f86e1092a0fd40f4421d843a0c6a0dac6e3036a17a2120c2ab0b2507fe25c8a0a81ab00fc1fd80d481bf18a421b8c710481013e210803f07f615bc4cf8613009e00240ff809b015e037c21b8c82829305244d6436787421c7a1b1c5d500c90d7626c84be86b707cc13c416782ce1a42106c42107f607fc1068008868b190c2d3433b89861fa20f4c1e90635052625c889a82330464089867a811f023c313412d897220ca015c209005503f6096812f01fa05220b6c16d03850ca6347803f06761082142c57509861ed2119c837116222742f6889483d31704142415f9a36057a086c32f0465040e1cc81e8819b130c0864001819a0002015c329005503162dd80c4805700ac081433988f62cf2199c0770eb90cc62e58bb4865f00fc2e742a194a21c0a0cac11b00560d341504045869a1c9c08e819505960112194c02b08b5060e2dc818283cf0fc42dc8520808b080c58f81e7008906862e081a0808b0c641018239008a01c439880ad0c9503162e080c517bd0bde2e982f68607170424584890d420c7212ec5810ba61ff42f7825c81a7034c3d142f781a60bda150c73505410bf62e08b4705090086015802107ea1f3a17dc88d0972256a179c48709862f7c32d85e885b321fc25c88d883cb079444a42a1968e0082142c2f1043a0c1c367423d82ba08420d0c2f105e60c341838b470065058e2e983750342058c1f283670bcd088e1d283a30c81085636385e8812b174c1a68c7d0ffe081c04a420f83a22ba407a8bf684030b9c61b410382360f0424b820f0205057e26184590fd2164439c4143828614b445e415587320f920a1c8c30a5222fa09ecb9307a1045e2f182d880ab171c02a40d58b7a299c33d405385fa0d8a010c053040e07ec01040538706346419081170d9d00861c180210d9e0c6a025c05301aa043c025813384120fec60340538096014c031804b01aa04f400983810ada048410182cd18aa057c14b40558b92172c4ab40538ad60fec2cd8a8b022a014a025c20100c6095410080d5009605541c681430b962ed4099404b8402035410a89190a52245c2b4805501aa085410089190a52245c2b4801311fe157446582230cf2314c482804b1219088e10a820101aa24642948233122d0856160823d0446171c10a423d8402018a111c01301aa080411e8223129908f6473894d0ca22762100c0d5002614dc29882010aba0e344818929047a1d1462986d906f2244c467804b121508f62988537046624a2100c5310a7214dc06a8201142208f412ac3fb06b908f610080d50a7214c4461801312ce172c5da887484030354100813d0a6214dc00983850e8a25842e585d90dae198c298853700262584166863905f504f610080030b9e0804298853701aa004c4b08b1d02520b5409e420185820804119c56908f60fec0948453050a2a2a111c5cb042b0fec2cd810706b50806298853701aa004c4b080030ad61cec128812908da0b54321813d0992036a0aac8a90a5a22b20a1c013129a14b44a7413d8a6214dc06a88f3141e264402583028207080426640d59842018c06a824901aa04f429c85370026258c67a89bb18b61b54332887113ea17b46a6899281ab308406a40c58986031206ac1430206004c29c813d0a6e000c4b189bb02aa22fc1bc89f5042a0bbc08d873504aa125c63f814f040e035210ac01312c621c40928c5b0daa1994256800312560d3c16f862d192e0cb40f98389042611641f28ba50fea08ca0aacc5b0dbe1a2c25c8a0510e206fc1d983890e45050e09e80130a6e14e40818c21142a258c47a8993009626ea062c0c50bd1040e09e85390a6e004c6108963020605540a1892b03a220041b985cb0dea041c0ed819082ab04f429c8537002630844b1810310e2172c30d8bb5097224ac0aa8a0484170dcc2e983990be6015c4f185e7030f06c41504103984204f41058103030d082e001837b069a01662e9845900b1061e09e85390a6e004c4b1861b1256172c5da887082bf011411e408d811a0852082c41b15ae107c6234059898a184437e84548097093c02c40138006004c2ea804b09c6158c30a8b07080211a42e186e90999012e009804b01b315c402ac205030d012e198804b067203641cd83a107ae004c194838d03fa000c10584cd0baa015427c84fd0b86002416e87ee81b30c8c19c804b066217542f481390bce130c056821f05620aac06c8a4f0d3e0d2c00983290ade01560fe8003041613342ea8b070bba0d0423483870226057c24b404b8772004c1118331065201541cd83a107120f5c1c680030dd21404283832f0bba2a1c26685bf00960e1c0898105027e176436b86df0ce61a2c5d9833307620d142968539057a239a1a2c9970a62260a199c3b512e90cc61e4801284db13941e9415f89f60cc206cc0d904da0d1202ac5d50bd2179c09c82ab043e057c00c805519d20cca099c13310cd0f5e25685c90b8e14e44e343c986461754001839301a20f2406143d5898e030a1e9c3f71af50ce600985d504420ce400984e11af5) (q (ReplayFast.packedGroup 6 0xdfc6578af707b211d4024402b8aca0ddc12d83b7012e024c09e807d0d260a841588223005610bc2ad41b1870e17720d3c53709ea018a0d0c48f1a71065e017815a822304443068579044e23ea0c8c3230baa00ac2f28799098e0ab201bc5d50b12088401b41638baa115a088c5610df502562b08110801b0e6c2ea87bb02b207141a5858d043e02540064159869608841ca857e829b0b4c16280d70185052615185a9090211e408185eb09a60f42099c4e90c6104be0048c16824f11fc1294123815e0cda090c05703b104765e381bd02b1046e6d48c510299046615b83d0822b0de40ef40eb8bca34ac26b40dd85ea07041b540d38b7a046424b40cb8baa04e204dc1d1041e06ea04ac34b0b6e16fc1cd8149027102362cc866680e3072c1c6406986ee096c14a405f82d6012a02dc513011901562c48bd880a7133c37383a70bd1013e1f384130ab500de2748068805716342c580c280430e745d240179a86013a00ac6150095004605e80bf073e0782004c02b002a032c1778009023a045417b84930e31002601585d3002a0bbc1ba80cb0022049c14f81fb04060b6c1148c7f002e00240a786a102460fac1f681e6802f0054093820703f6032c015831b09d6014a004c0150056174c1778375024e080c00882db03f6098c00b8055041208c411a820703e6032c16b84590bba28cc0b180090dce1124061838907e603ac0dc869707661a14359822500b1005602d802105da00ac110867d006e349c0728021006e005c01585d705da016c110833d0cfa06cc14c8425034e0a6c00a85bd09d2009c2ed84970476175c110833d0cfa06cc0a484591a26026c06e861700bd008602d802100562e2c0f685d3002e0bcc12e80550d2e025413382bd00e21a9c1278b570d91023e36585ec80b7016c1a483830bba00ac2e980170236023c22482e70321016e02d834917160c2c369830d0056174c02a801703421d043b187bf10560b9c5ad405b80560d242e9801705e60d24015801704ba016c2e981b106920c54114802b040e174c0da870b0fee000c34a405b80560d242e9801705e600ac2e9805500b60c4c08a811d1b56034a02dc121002e0d2401585d305ce11645c581ed085204cc031805500b606d418f870b0bb610dc2288d350c2e133c1f287e9071215d40cb82d90d0e14d4097419791be26f44a28977078a2702097c1ff037e08fa090c3490056174c0d88b8b03da06d400b83e3092a08ec248831f0e32176c108807d0162113c267829081371b9c227402b80560dd467e823c8057015404d8b4500560eec031409b850208f42b5809b04060e0418c8121059a16ec2df82f104d20abc14b40df8ad615ec3aa83270689026e04d81e50479026e11e828108f61dac2b580170136130c5b180ef080a01040d2807f0c8603840f1409b99fa005c0978317023a125419c809b0062065a04dc56b01be0ce42bd87150c56026a097c76b08f615ac00b82fd04860c740fd85a3025e15ec055823b0079065e30b8715009a08e40cb809a847b04cc087412f86060bf4385812f04790a065c58281062233f41408209021d0a061948cfd062615ac128847b05860cac2618b6301de0694140812886571614385856b086e1cea194c329021d0c8625c886e820b041403142338af608cc1be430f88da1792173c4d10429014e09380530d410b6646081bf140e23044ca86f712c9016e42a887b1082213442d805b10f10abe2bd85a7087a155a0dec54b037906c60ae81af036217a2126c8550716213202acb8b00a908ce68185e48437184c026824d0136112c05783ee80ab04cc02a41e58ed6086a0b3c3230dd9015602582c300a905262ea83a7043e0cf202ac01300a9017638f832309860d8c1d3805d08c501560b3804b00aa0e0c3694055802e012c02a81438ba6162427487e9157207942648525075631cc157815880ab005c025814500aa052400b804b028a050a0f2c5890ba600ec20b85e6837b2fac2f34167861e012a0a4c1bd0bb21b5433286d70ce6079417d823302ce180a0a1c14300aa1a740a489410dae0b6429489b285b312e4242889f064222220f6c5650ba616240f68c730799050e02a85d90dbe1a2c17382d9028612e44c681c3037e2142173c2e7065612e4299886c865714cc41c42e780aa176436f868b0daa19941738143097206fc0e1860312b90b9e17384b9037e180c46942e790fa17b444142c38af609420abc2e7071636720a2c4c3028a0b0c0ab86988643136c241430f86ea1b4a16dc2290c45098e05e8263056105360a680c285630da40d7836e8527357c077428f8bba133c3f04267910a12e4478426186560d12121cb550485078e2d2857d03c508ee1f08439051e08ec21b42438606125a11fc419171d02de2778267016d079e27581e6844b35fc0b2421d8aca343c130855683d307a415841ff92de049450041e98a7214dc4384197815a08920cac0bd01560b6a09ec4ef016f10c468740a58972282204ac8c90972283202cc8c10972281a00bc195069a005a024c6ff0279005e1bd8017032e0122022c56508a1005e05b837b008a005c30e8c7b06420254178811d043a0fd402c8017047d01c60ff88c680b3005c63d837b064204742df804500b2090c281807080b3005c63d804505e2187404a837b09aa0f3c02c8508802f029402281e9002d) (ReplayFast.packedGroup 6 0x204062848701de0b446a382bf1a861c6403181af084e0fcc220843f1b1a1364061835f070e014c148851503e6016c00981650a821afc64686b1061213dc496405b80120e1c00981e90c9e09bc08585351259011e020807f0082011c27085d3018a0afa023c4c301f20024020833b092a0204062811f008e121c032805a8103010403fc15f090e0196020833b0b22130c1f28d1b011a2f7a029c0e701d22d8a020c04116c6014c261841480a701fc0a2807f00822d8c261864908ea01942dc8bdf051e014c2f581af06be357a029c04116c6130c324847500ca16e425884390012346c029807f0102015c69681b1056a0d3c0c7823880cb02942c9806480ff01045b1807f0b722f7c0be828e80ff01045b180a5098617a468d807f011b06bc373407f8082029426184b500fe10cc075407f89861922020cd1b098601fc02081cf02ea2f7c25a85b9014a025c0584041898601fc07c8057015a010410a85b90379010626180410b7212c41f385b700fe02b400480f9011a015c26a834f092a063c3478104808301fc0048057014a01940208495024203b42c940ad898601fc1918637052501fe68d84c300fe175431b80ad0162031424382bf037a051400b84f2815b01fc0d1836280ff015c057859f098601fc0d480bd00ca16e42588bdf01b602b40ea817919f902f603f80af0352015c15b8121075501fe057807f025102be6a1810e80ff039c26185e90bd616e415584b108da346c261807f048e1a6a02bcd1b0986015c05780bd03961bf401081d3018617a42f585870b1a16e45ef8cc103a2005c08740bd815e33d426180bd017e17aa05ec4c315ee046c5b180af0986015c68d870d0b7212c45ef81b9017a357c1c741b9898602bc68d83d9023606c626181450c92164a08dcb63098606c403585e90bd60aac074811a836302bc67a84c3017f2bdc08140af815e11d45b140af817e015c0e880ae8347132c23682d08343249c45d871312bd062e3e5868e81cb03940c58848831f121c2598d470d5618120c6c12b032103b632f84871a8e03b43ee418b8a72210a0c1c4c709920b220bdc4c9072611920a6c56103922f62010c1d30396008422c80c2828313240a640fd97ba2b3c07e411b8b72046a02ac589004200ec2e9805480d308140344109821204fe1fd8014825711f46534109834e24aa076c04d01ea05ec08f40e5908e21242b581a70096211408481e3033901562b18055182a0a2c0c18bf0819b17b46cf86c4816316bc052c4c300ca0adc2f4408d808e002408f40238046125a043c2750e56195a042c1f300bd01be02589c112da0e2c4cd405d810a231402e899900de26fc25c8a0913f600241b3893310ee12dc4b44085810e01744cc83790da60212043c05d0b9a266202ec0b1010e01bc4df805d12d20e2c00480991265021e462806f137e01744b4838b00120334499405d81620d4404680a5118a12e4504808700b9029663480b0811b0234052838901620024499806f137e026604c810719ca19843318cd10d0a110c635409981320e14588818f03721bba046c8c5014a0e24004808d126503362af8876814b0334462871f014903360d980b18162043c00489330162284c2078cdb0cc2334447c80cd01ca286c127812b034631aa072c0cd072617541a8857b0ac20df40f785e5075211ac06f40cd801224cc0588a13081e336c3308cd111f20d4403789bf12d2315c3628245143618642b085b706aa08ca058c06f00120d442b782550361021e35c8087071201bc4df8999071625a4066862e810f15b40438d4b01621e8449940b193322314046c08d0cc233940858876811b33445d9813f02820394504406f99ea03b450d8009011a284c0588969126601bc4f289fb031628240c680571331062e26e84850d6a1afc17c83ba81db01bc46280ed014902360468a0900de062a046c08d01db01bc0a2408d801224cc03788c511f202c44b48a1b0e7a266412789fb002e21dc0768713084e199c33086af0cca1514142858e80df023447c81a10cc233440d588f914360214037899883431b4450980b10c7a25a20c6c8f9049e24cc16f848709ba103c35d86750d7e0684100418b89722312095c8f9049e24cc207845e8163209c006408d801224ca037c2e1049e30fc1ab813f071201ba042c7f30296284a037c06b03a20dfc0c58107031a021415c806f11f233fc50981f7011a0c22014c6c10019009e1cd834b080e0d2c012800d0052009c04180b102560cfc10e402586e60bd401282e883f70ffc1158a8083d707ac67240698ae2138c034822a83cf093c5128ce483cb142c67241e3887218520f0c5890095077e22c83230e22030a0ecca2b165e107459941c99b1216920e2c64f18c10706420824f10a902b605680ab075506f6268826509650606625884082cf0914531411d87ce10440c0844a81e313841368b22806f08842c4854d0fd211bc01b40af898210b4231403d8aca02bc2178475007900de11085d5006e15342c4856718e6060c08e400d838a0e6c07883230432059c00680c2837710bc0f74151890215ac048815080a70c8c2ea8052830b07240e78184836b159408441858aca06142278083085e09820d9c56518cd06ae2b28c64819f1334067413d8992026a04bc1ab061d024e23784710bd501f60448d7704be00ca024cda903a2)))) (q (q (ReplayFast.packedGroup 6 0x14e40428772800f001c000c0010dae036c62f8796800f036c00382170a62018c002811f00d2003c0058750801f00243b9400b81b6017c0f980ec800f036c000866d023e001c00486230212084c53683890311001e08f8073077d001606d8015000a0004342811f000e0ec41c4800b0f7215ec3378055042e14a43d8400b81b6005408f83ad0a5a050c10b4007823e036c15c80610f7214e43d54005800219b408f80db002a01e400285cb0f5e2d5c10982b9000e002403086230f0a14b410b400780f2036c00a800500ee12640f980010b962d5c15c866d0f5e084c1d6812e800b00243b2807900ee12640f980db00be0012000c009000e07cc000800b0056047a005c00703e619cc06d805f034e0532003c00700a60002003c0db002619cc331801500ee001a000c009001e000432a80db001600bc3af85330ead00be00a807500f235543c281f7101d002e32a800a801f195408f84e30d1e07cc004800b825a198c06d87430b62004c3a34007800e1a44141815e800f1da42d8878a8003000406d810d0246055a000c0090016001c0008655002a01d403c81dd0e8635543c286790242039a005c053000f0024000876900ee19cc00a8691000204a43b2400180020c04339811f000e07cc091816b0299001e339828301b6198c2d880130f15000606d8663000207cc2d8800707f6002a003c663000207cc18481070e1601cc02984971a8e122c0078341000d003e255811e8003047c2b2805300020ff4115800f086619e4003c65500ea01e4003400f87fa047c2b2865500ea01e41258045009a351c003c00704d61d4c25c871c800f1fec25c872e800301cc33180eb023e15940008031005e1224044843109de0fd41f880cf0a2e0472000c66301b6014c00082df001e01cc08f804f04be00cc16f8007013e01dc03d8107022603d4079830900a232a430b871500da2edc0548a7f17a204dc01c406d823e155434780f70baa0012028c073023e097c01980f5002a0eb403b807506662c4c2a98555011a2c6415980f7042e0cd41f380ef1619013e16f811f00e6013c050809d0c1603d4036868f00a1028608f807300ee01ec03c8bcd1a1e03d4036409d823e110411580518252001600280da809f0b7c06d800f8842002e0948005834e1e6a000c0530cc6195408f8073060a041c21080010b7a133412f811f002a036c03a8079034e1d5c6aa8619101d0006331801501b60c14083807300a6047c1d684970002097c01980050882002c009808c8017005403b807b17ae17141b2814f00a203e2002c11f00ee01d40028b1306c21b4a002c0db002600541d6808c8003198c1828107092e014c36a811f000212ac08f807500f601e4598842f0cc600541828107092e01cc0758d33020210e43058b2b000a01b4019815b03e206bc0d2822d165a2c6c1d78b28800b01e403a860b035a2c143a480150cc60c141d68153000a2c6c0ea80e103b228ac09a807e800b198c351807700f6339c002849f1a9e1c1a002c0db013a002c051809f0142001400785310811000608f856501b601cc03b807b00f211042228bcd1a1e30b42e284d909d201b45f48217009e053c07d85c7184e185c5cb85f5157a126c00040eb8b820b7418281070e160c1c349405381fe047a01fc107007d00560298073023e158400a85f7042d005600a80db0a62018a029c05301b6051400ac053002a00243c280db0026017c3d281f3040a03b43af40158236036c1928be302da012c0098015012a10e42068445042e2f6c075416d80be036a029c0db0a72014c03140ed80ea01e4076405381b614b410b824900a5057e004876482af317c3f640538236036c025852d00a6085a0a6c2870ef505160d3880e825b01d403c82788253004c06d4123834e036a08fc04b01b5046e06d801300121db406d81a700961e3c3e184e3031503b667d85b081cf1ddc25c872081b700ec06d811f0e7d036e06d865319a203b43de837919fe095c40a40db98d21d8406d87c900ea01e46aa882f021a205413580e681f331045f983af186103be2888b1481b7048c3b080f9105203bc40a811b00ee01ec03a8079103220043c387bd187e19dc32c86af01b609e41ae85468247046c63b411f89722012077c11b01f220a40778c770ec103be07780e6823703e441485db00121e1c6308cff0ec203bc40a40f981ce0a9c3b0807500f215942ee83730f7a0a0c33b865904d6205406d835b045503be03a807903f103b614180e681d701ec03a8b3f164d039e004878681b701d403c826b07f62052064c12502ad03162b58cdc817f03946728080817b0a840cb836c816307a403f40af85a60732056c1c7046d029e07281eb0101008e66580e10045029600e821a812f1bb406185e70552169a046c009069d020604088530076214412a812c810b323404285b08103069c42a407f80fe21941b8806280ff14f40258868807f00fc1064065821224e202dc1870de5015e233812280ab05340b540538b12174c0eb8054808f011c0fb82bd04f6014c0b8830880a7198c342816f0385011e0fb86570cb23234344816d0611010e0fb84dd05c2093c66d84990d6e199c33080430cb21abc668826b04ea150c2a38c6b019205a4152845d033632e2020c0a70e4a1f0201dc4c31a36015c02087fd0ba60cec22c83e5007616442ba8009008e) (q (ReplayFast.packedGroup 6 0x249c00a8807021a15ac5038c6503ee26dc66d86610cca14ac2f6805d12be11643fe804703bd006615e838b003e0d1c3ba81f30032281a007c00d04ae1fcc503400d801a00040d3813f10d6003600a802d0066281c006853514190036160802d0066281c00d800d136e06fc007810b001223c40fb83090cc61a1429581c300ba283400e847b04a20a341678057086d00ce00d800d005a26dc0df800f02160434506803303e60c243318685038608144784033801200741fd856f08421a3c11580d9043500b600d800f021609c40d3802d037e18941de859d0bb20cc45bc8b71053a1b5c36e82e305ca18d42fd813b0116067c0b98633028d00b600689b1021a14e44da400f8012249c138800d121e176436f868b003606fc0168907001a00244878d4d119a070c492810d001d00b6004801b001a243c0df892704e2176436f868b07660e2c00989008037006c45d85370a72012c45a88b9022205aa00dc8bb0a6222da00cc05f02d6282a006c0170032201c0064019802a005c00d8a070a6a006200dc019002e0d4c00480010342199c3578c2100ba0fec2b788f11002263c1ed86151415006600d8019005728340d38a048033006400d81a70096025402785311405006600d8019140e257c16f89f3000200544af800903421984332852b192e1cb402e401b802e043450640198012249449381a7021a248a007c01902c60d0c00740198006012c00c802b034e04844ad857b0ac21e742fb895512c2013c2018485032612ec01e847b018a17ac1c884d68033012c2bd85610006069c3ce80090bba352c00c828912b20ce2001c0090006069c44e89110662216200cc4f1005a006c12c807d070d000e0018531009d000e02585650096006400181a7021e01142b0857b006601840da85b7057203a423086190cba09145ab8991074a13242f540538a72013a028c52f0a720172027c063027e013c457825500c5013e25c803b13ad01362b2858b0375011e1c983230076037c0a84045833a012a01fcc930cca0b7c0638125065a143c252402989b6137c50b4017807e0364014803f0da200ec022804d09ca15bc02384fb0436005a023c009009d01160148045007e0e6c08680f1008e04e2026c03f009a00a4368804500121a3c00b81fd01ee124c1cb404f8ade1a3c21083fb01490136014803f0da2011401d83730732278c2f9805b0bcd00a601f8029007e1cf401f84e30d1e00fc0fe80b7007e1b041ac803f09c6011400485c305fe03dc69d404781660032022c03f0ade16dc27f83fb007d010e2f484730bcd00fe01f81d11b520dfc02180ab073e02b42648b7d07b217ac3698d2c800f07446d4806b0072131c0034043807e074401d8043008a17ac2638038808b36a41ce83990dce026c657809107a9010e0e8837f008636a43738caf098e178c05780c280870aac08c403f99ea010c3758043008a1b8402384c70992060c01f81170b0e119415d4047808a1b84021804700e205246c285ea808f1924021c043021d01161cd85d50086003404180b3051a009c09c404383c233d42e985e7073207b4025403f8592052201cc37f046e0f3c1e3850c806716942f382770bc900c616f8c990172198425d86650b6a17a2017caa701b900665e38c7315b900564eb813f00c5002e0fd80d50d1d001e2f5819909ad00160ae815b003202f2000c001000a002c42d801510f200240728717000e0bac420803310e600bc01840338016216c368800680630024072800b10b60054002800705d6210443c88730302052c18480810382199c33082e10cb2334413a817706ad0016005885b000a030443d40058b2a0014058402f8296010c040400583e6002c42d8005005e199c330865919a200c401f800901ca0b841a8801510f2002c42d8841038209d461f87c104f20ae41c4816900d620ea017c1f300120394017800901ca07cc005885b0b620094426400583e6002407284af0016216c1a9800b10b60014018c73d0101001642086bf002a21e4086887b07b6001200ac031002a21cc1fd822f10de1ab4018c01510e6002c368885a802b0054018883b02fe0c8200ac05d002a149c43d40318016216c38d837f05d200c40d988408063213400480e50062020400a887b0c7a149c330805d19a216242e985e7071231ac12281328063002c42d801510f60e64019402f99b60202007c03b0baa18dc1c9832301a2049c061400b8016001c1c2802f16fe21ea005c02f10f6002c08688728017002c01d886f001e052c356400f8002210400480e5001621e426e87170102070402180a703ce15d4007402f801621e400480e5005e21cc018884103020af402380871076052c0404031807621bc2b984b90c9e1772017c03b10de00bc40186ac805f002c43c800901ca210415e8031010200bc0434031807621bc25c87f3107500be2b781f317720174297807e801700ec43786ad00160054017838910f600c443980338a4e062402e4031802a002c017824d0aca1c6c1fd818c805f21ec040800901ca026442082bd07621a1433180bf19b6041c0f98421030100561b885650e3621cc2fb805d0a5601fa007c3890f320932005c4ab000f00ec361400598420172000c0db0026047c06d8005000e14b429c82170002019c3a84001800e036c29c806301b600540008007001201d403c8d550cae) (ReplayFast.packedGroup 5 0x231a005c0030016003436889c0801b000c005810d143e31a447e80090aba004c4cd83ad057a00344b6806f068e0ec40f986850cc60792005c00318d223f4009899b0012157400281f719b619843348665003600640e7800a8033000c00c801b0026266c004855d18d223f400281f719b619843328669007619240a8800b8002000c01d800b001215744cd82e1105627fc24285ed085625b40ef805c8037000c00c80351381006600180130012157463488fd000a07dc01d8a1f00322704632804903b604f200cc00300121574009899b057a0d1c006896c802f00ec04885ac801b0954001882b001a0592009c00306f233fc12b8004800f116438883230076077c2d786e7002d00160038009125a004c4ca84ab003200141bc801d022a259416f89bd11ee006c50c82bd0076002c000881713ee03f42428125173600841c4801f0b7216ec3078369017609f407140219a1a325a00fc1950bce010c3a582410b2204c452381070061007604685d505ea0e84017401b80262c744ca4019802635344ca401382c207141a880050026006400d810e8033004c50c89f711ee0d4401d8001000a26f440b8a17019a2594191804f00a211640ef847d039e005e04882730b59004e4fb88f7000200144de88170026285c066800d12c9004e1a8857b1ab211ec0628185058e2df402680de800f00ec02c4005802a23041bf86d30bba00ec00281d10092076c26485ac800b33d43758009125a286440b802512ca0e641b986d30076285c2f9800b13ee1214009805d002200a435a80070d7e059c002401386e61b4c1cc815508b2082c01084c90071000e0098002802b12e4007c03b0015000e09f81a7002e000c4a1800912220b7c025804f135e2164092853113722a3c0c44003802e013c001804b002a12ac007401580760bea007c04b0a62050c4b040038012000c49080e50192005448440038b96005c001804b0366176436a86650076002c16f800f107e23b42428c97007e0e240c488f2801f005c001804b0c5a172c2ec86df0d161b5c33986d50076002c3ef800f002a261c00d8485007e264200ac017000612ac025400f89560202006c3230bfe05ec263856b008e175404b400b80160034007832f00961d5400a801d077e280a00ac00f0a620052005c019001600aa00ec1a7001d006e01b81428017003c00580190026257200cc053001d002e0078009002a14e4006800f001607cc3168924801f003c4c78009124e201c0068c6911e2000400d8a0d003a0fec2b786d101a6141409589b703e6006415e895f010e0644505401d931e000400d8a0d002a14d4503401b8012003463488f113e6))) (q (ReplayFast.packedGroup 3 0xf2c04985b900460412013c2c505a60b2c16a80b501ae040c01380ca8063319400a401180660042014c5d702b1005600a8031006600a2018c031000600de29a804e806304340108015005100b601880028043013c61080508037002400580030042006c016803583ee336c33386610d5e33441708040803b0b8416f801c80671dac2b5810d000617dc018c0310a56013a002c5d1011d000e00180048003000c000403180060172017c00304fd00b600187888057000c500402980062322012c00311bd00860018762803f000c46d401d800624f200dc0030f7d006600188d4801b000c0a587f30009002e001800b002a) (q (ReplayFast.packedGroup 2 0x1401a802e800b0034012801f000a0062004c0330012005c0088002802f00cc00486828027004c00a401180420192006c01503560124008801518d206ac006806b036e31a41bf81d1002e131c081401180220b4c165845902060f94014814080230b1401880270ade1594008850d0dce131c26b83c303ea) (ReplayFast.packedGroup 1 0x1504aa00b40198003000200dc0154001802a31a40018013006607b400584dd001200542e9800f090a000400d8007003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20291 : (runProg 6 (evenMask 217) (s20291,get4 s20291 0) p20291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h76 h84 h102 h106 h108 h112 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s20291 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4636,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z899,(R (R Z5814 u107 107) u124 124),Z899,Z899⟩,⟨(R u106 Z1758 106),Z7506,(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z3351⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4925 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,Z6780,Z1108,Z1108⟩,(R u112 Z2076 112),Z3613⟩,⟨⟨(R u65 Z430 65),Z5319,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,Z6895,Z1288,Z1288⟩,(R (R Z2608 u116 116) u122 122),(R (R Z4004 u76 76) u100 100)⟩,⟨⟨Z689,(R Z5528 u100 100),Z689,Z689⟩,⟨(R u126 Z1544 126),Z7173,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u127 Z2856 127),Z4299⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4700,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z952 84),Z6714,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u52 Z1830 52),(R Z7646 u28 28),(R u52 Z1830 52),(R u52 Z1830 52)⟩,Z3422⟩,⟨⟨(R u7 Z309 7),(R Z4989 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),Z6807,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2210 u44 44),Z3718⟩,⟨⟨Z496,(R Z5384 u107 107),Z496,Z496⟩,⟨(R Z1340 u122 122),Z6950,(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R Z2663 u116 116),Z4059⟩,⟨⟨(R u7 Z723 7),(R Z5590 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1592 127),(R Z7248 u28 28),(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2920,Z4352⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4782 u76 76) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6732,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u102 Z1957 102),(R Z7735 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3500⟩,⟨⟨(R u71 Z332 71),(R Z5045 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1205 u20 20),(R Z6829 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u112 Z2429 112),Z3806⟩,⟨⟨Z609,(R Z5434 u107 107),Z609,Z609⟩,⟨Z1391,Z7017,Z1391,Z1391⟩,(R (R Z2740 u54 54) u61 61),(R Z4116 u124 124)⟩,⟨⟨Z775,(R Z5648 u124 124),Z775,Z775⟩,⟨Z1638,Z7320,Z1638,Z1638⟩,(R u121 Z2963 121),(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4843 u76 76) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,Z6755,Z1070,Z1070⟩,(R u71 Z2007 71),Z3563⟩,⟨⟨(R u71 Z365 71),(R (R Z5249 u100 100) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),Z6856,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2535 121),Z3866⟩,⟨⟨Z652,Z5494,Z652,Z652⟩,⟨Z1481,Z7075,Z1481,Z1481⟩,(R u126 Z2800 126),(R Z4247 u124 124)⟩,⟨⟨(R u65 Z843 65),(R Z5698 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R Z7413 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u127 Z3256 127),(R Z4502 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4674,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z905 84),(R Z5830 u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1791,(R Z7568 u28 28),Z1791,Z1791⟩,Z3357⟩,⟨⟨(R Z269 u38 38),Z4953,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1118,Z6786,Z1118,Z1118⟩,(R u121 (R u106 Z2117 106) 121),Z3617⟩,⟨⟨Z443,Z5334,Z443,Z443⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6917,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2613,(R Z4020 u76 76)⟩,⟨⟨(R Z700 u110 110),(R Z5556 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1553,Z7182,Z1553,Z1553⟩,(R u127 Z2862 127),(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4715 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z998 84),Z6718,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1885,Z7668,Z1885,Z1885⟩,Z3433⟩,⟨⟨(R u71 Z319 71),(R Z4997 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),Z6811,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u46 Z2304 46),Z3741⟩,⟨⟨Z515,Z5403,Z515,Z515⟩,⟨(R Z1363 u28 28),Z6971,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u52 Z2668 52),(R Z4074 u100 100)⟩,⟨⟨(R u71 Z739 71),(R Z5595 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1598 127),Z7265,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R (R Z2929 u116 116) u128 128),(R Z4374 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4797 u76 76) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1027,Z6740,Z1027,Z1027⟩,⟨(R u102 Z1969 102),(R Z7751 u28 28),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3517⟩,⟨⟨(R u7 Z337 7),(R Z5054 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1217,Z6834,Z1217,Z1217⟩,(R u127 (R u112 Z2437 112) 127),Z3830⟩,⟨⟨Z626,(R Z5446 u100 100),Z626,Z626⟩,⟨(R u84 Z1422 84),(R Z7043 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2746,Z4196⟩,⟨⟨(R u112 Z788 112),(R (R Z5676 u100 100) u107 107),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1646,Z7334,Z1646,Z1646⟩,(R u57 Z3021 57),(R Z4463 u124 124)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4847 u76 76) u100 100) u124 124),Z141,Z141⟩,⟨Z1075,Z6759,Z1075,Z1075⟩,(R u71 Z2016 71),Z3570⟩,⟨⟨(R u71 Z370 71),(R Z5255 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1250 57),Z6864,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u121 Z2544 121),(R Z3895 u76 76)⟩,⟨⟨Z657,(R Z5501 u124 124),Z657,Z657⟩,⟨(R Z1495 u125 125),Z7100,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u126 Z2809 126),Z4259⟩,⟨⟨(R u65 Z851 65),(R (R Z5703 u100 100) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),Z7428,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z4592 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4684,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z915,Z5854,Z915,Z915⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z7589 u28 28),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z3380⟩,⟨⟨(R u102 Z288 102),Z4966,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1125,Z6793,Z1125,Z1125⟩,(R u108 (R u106 Z2164 106) 108),Z3644⟩,⟨⟨Z472,Z5346,Z472,Z472⟩,⟨Z1325,Z6921,Z1325,Z1325⟩,Z2632,(R Z4032 u76 76)⟩,⟨⟨(R Z704 u110 110),Z5572,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1579 u63 63),Z7195,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u127 Z2869 127),Z4320⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4724 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1007 84),Z6722,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1903 102),(R Z7691 u28 28),(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z3446⟩,⟨⟨(R u71 Z324 71),(R Z5023 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),Z6817,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2342 u110 110) u125 125),Z3763⟩,⟨⟨(R Z545 u107 107),Z5409,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1372,Z6976,Z1372,Z1372⟩,(R u52 Z2674 52),Z4100⟩,⟨⟨(R u71 Z746 71),Z5626,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7295,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 Z2941 57),Z4399⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4818 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1038,Z6745,Z1038,Z1038⟩,⟨(R (R u102 Z1975 102) u110 110),Z7824,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,Z3524⟩,⟨⟨(R u7 Z341 7),(R Z5210 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1224,(R Z6840 u28 28),Z1224,Z1224⟩,(R u112 (R u108 Z2487 108) 112),Z3841⟩,⟨⟨Z635,(R (R Z5452 u100 100) u124 124),Z635,Z635⟩,⟨Z1447,Z7054,Z1447,Z1447⟩,Z2758,(R Z4207 u100 100)⟩,⟨⟨(R u112 Z800 112),(R Z5682 u100 100),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R Z1656 u128 128),Z7347,(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u57 Z3034 57),(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4891 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1082,Z6765,Z1082,Z1082⟩,(R u71 Z2022 71),Z3589⟩,⟨⟨(R u1 Z398 1),(R Z5290 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z6875,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 Z2551 121),Z3955⟩,⟨⟨(R u46 Z670 46),(R Z5509 u100 100),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1499 u125 125),Z7121,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u126 Z2816 126),(R Z4266 u100 100)⟩,⟨⟨Z859,(R Z5793 u107 107),Z859,Z859⟩,⟨Z1706,(R Z7446 u28 28),Z1706,Z1706⟩,Z3319,(R Z4603 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4695,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z942 u20 20),(R Z5860 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1822,Z7634,Z1822,Z1822⟩,Z3386⟩,⟨⟨(R u102 Z293 102),(R Z4979 u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1132 7),Z6799,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2200,Z3651⟩,⟨⟨(R u106 Z484 106),(R Z5358 u100 100),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1336 u122 122),Z6931,(R Z1336 u122 122),(R Z1336 u122 122)⟩,Z2657,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R u7 Z716 7),(R Z5579 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1583 127),Z7235,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R (R Z2902 u54 54) u64 64),Z4340⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4748 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1017 84),Z6726,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1951 102),Z7717,(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z3471⟩,⟨⟨(R u71 Z328 71),Z5033,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,Z6821,Z1182,Z1182⟩,(R u62 (R u46 Z2358 46) 62),Z3795⟩,⟨⟨Z557,(R Z5415 u124 124),Z557,Z557⟩,⟨Z1384,(R Z6994 u28 28),Z1384,Z1384⟩,(R u52 Z2683 52),Z4110⟩,⟨⟨Z758,Z5638,Z758,Z758⟩,⟨Z1633,Z7308,Z1633,Z1633⟩,(R u121 Z2956 121),Z4411⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4832 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1056,Z6751,Z1056,Z1056⟩,(R u7 Z1990 7),Z3531⟩,⟨⟨(R u71 Z361 71),Z5227,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1228,(R Z6845 u28 28),Z1228,Z1228⟩,Z2507,Z3860⟩,⟨⟨Z646,(R Z5478 u107 107),Z646,Z646⟩,⟨(R (R Z1470 u30 30) u61 61),Z7068,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2767 u125 125),Z4235⟩,⟨⟨(R u1 Z821 1),(R Z5693 u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u1 Z1666 1),Z7370,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4492 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4899 u76 76) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6769 u28 28),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u112 Z2064 112),Z3595⟩,⟨⟨(R u65 Z422 65),(R Z5305 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z6889,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2593,(R Z3988 u76 76)⟩,⟨⟨Z681,(R (R Z5523 u100 100) u107 107),Z681,Z681⟩,⟨(R u126 Z1536 126),Z7138,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2852,Z4284⟩,⟨⟨(R Z887 u20 20),(R Z5808 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u106 Z1746 106),Z7461,(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z3333,(R (R Z4616 u107 107) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4640,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z901 84),Z5823,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1773,Z7513,Z1773,Z1773⟩,Z3352⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4928 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1110,Z6782,Z1110,Z1110⟩,Z2083,Z3614⟩,⟨⟨(R u65 Z431 65),Z5322,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6901,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R (R Z2610 u116 116) u122 122),(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z690,(R Z5529 u100 100),Z690,Z690⟩,⟨(R u126 Z1545 126),Z7176,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2858,Z4300⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4702 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,Z6715,Z958,Z958⟩,⟨(R u52 Z1834 52),Z7653,(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z3425⟩,⟨⟨(R u7 Z310 7),(R (R Z4993 u100 100) u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1148 7),(R Z6808 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2212 u44 44),Z3735⟩,⟨⟨Z500,Z5391,Z500,Z500⟩,⟨Z1341,Z6953,Z1341,Z1341⟩,(R Z2664 u116 116),Z4060⟩,⟨⟨(R u7 Z725 7),(R Z5592 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1594 127),(R Z7249 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R (R Z2925 u116 116) u128 128),Z4356⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4787 u76 76) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z6733,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u102 Z1962 102),(R Z7741 u28 28),(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z3501⟩,⟨⟨(R u71 Z333 71),Z5048,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1212,Z6830,Z1212,Z1212⟩,(R u127 (R u112 Z2430 112) 127),Z3809⟩,⟨⟨Z620,Z5437,Z620,Z620⟩,⟨Z1392,Z7037,Z1392,Z1392⟩,(R (R Z2741 u54 54) u61 61),Z4191⟩,⟨⟨(R Z780 u48 48),(R (R Z5672 u100 100) u107 107),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1640,Z7325,Z1640,Z1640⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4447⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4844 u76 76) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,Z6756,Z1072,Z1072⟩,(R u71 Z2010 71),Z3564⟩,⟨⟨(R u71 Z366 71),(R Z5250 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1244 57),Z6858,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u121 Z2538 121),Z3868⟩,⟨⟨Z653,Z5496,Z653,Z653⟩,⟨Z1485,Z7076,Z1485,Z1485⟩,(R u126 Z2803 126),(R Z4248 u124 124)⟩,⟨⟨(R u65 Z845 65),(R Z5699 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),Z7416,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u127 Z3257 127),(R Z4504 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4675,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z906 84),(R Z5833 u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z7577,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z3372⟩,⟨⟨(R Z270 u38 38),(R Z4954 u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1119,Z6787,Z1119,Z1119⟩,(R u121 (R u106 Z2119 106) 121),Z3619⟩,⟨⟨Z452,Z5335,Z452,Z452⟩,⟨Z1315,Z6918,Z1315,Z1315⟩,(R u52 Z2619 52),(R Z4026 u76 76)⟩,⟨⟨(R Z701 u110 110),Z5560,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1554,Z7190,Z1554,Z1554⟩,(R u127 Z2865 127),Z4315⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4716 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z999 84),Z6719,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1893 u38 38),Z7672,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3437⟩,⟨⟨(R u71 Z320 71),(R Z4998 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),Z6812,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2310,Z3754⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5405,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1364 u28 28),(R Z6972 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u52 Z2669 52),(R Z4088 u107 107)⟩,⟨⟨(R u71 Z740 71),(R (R Z5596 u100 100) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1600,Z7273,Z1600,Z1600⟩,(R (R Z2930 u116 116) u128 128),(R Z4375 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4801 u76 76) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1028,Z6741,Z1028,Z1028⟩,⟨(R (R u102 Z1971 102) u110 110),Z7777,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,Z3519⟩,⟨⟨(R u7 Z338 7),(R Z5196 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1219 84),Z6836,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u127 Z2441 127),Z3833⟩,⟨⟨Z628,(R Z5448 u100 100),Z628,Z628⟩,⟨(R u84 Z1425 84),Z7044,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2749,Z4200⟩,⟨⟨(R u112 Z794 112),(R (R Z5677 u100 100) u107 107),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1649,Z7336,Z1649,Z1649⟩,(R u57 Z3022 57),(R Z4464 u124 124)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4877 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1076,Z6761,Z1076,Z1076⟩,(R u71 Z2018 71),Z3572⟩,⟨⟨Z386,(R (R Z5256 u100 100) u124 124),Z386,Z386⟩,⟨(R u57 Z1251 57),Z6866,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u121 Z2547 121),Z3915⟩,⟨⟨Z663,Z5503,Z663,Z663⟩,⟨(R Z1496 u125 125),Z7107,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u126 (R u102 Z2812 102) 126),Z4260⟩,⟨⟨(R u65 Z853 65),(R (R Z5705 u100 100) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1701 65),Z7437,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z4598 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4686 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R Z5855 u124 124),Z917,Z917⟩,⟨(R Z1817 u107 107),(R Z7590 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3382⟩,⟨⟨(R u102 Z289 102),(R Z4967 u100 100),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1126,Z6794,Z1126,Z1126⟩,(R u108 (R u106 Z2166 106) 108),Z3645⟩,⟨⟨(R u106 Z473 106),Z5347,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1326,(R Z6922 u28 28),Z1326,Z1326⟩,Z2651,(R Z4036 u76 76)⟩,⟨⟨(R u7 Z707 7),Z5574,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1580,(R Z7205 u28 28),Z1580,Z1580⟩,Z2874,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4737 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1008 84),Z6723,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1905 102),Z7698,(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z3447⟩,⟨⟨(R u71 Z325 71),(R Z5026 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),Z6818,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2344 u110 110) u125 125),Z3776⟩,⟨⟨Z547,(R Z5410 u124 124),Z547,Z547⟩,⟨Z1373,Z6977,Z1373,Z1373⟩,(R u52 Z2677 52),Z4103⟩,⟨⟨(R u71 Z748 71),Z5627,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7296,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u57 Z2946 57),Z4400⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4820 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1041,Z6748,Z1041,Z1041⟩,(R (R u102 Z1976 102) u110 110),Z3527⟩,⟨⟨(R u7 Z342 7),Z5214,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1225 84),(R Z6841 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u112 Z2489 112),Z3854⟩,⟨⟨Z637,(R Z5473 u107 107),Z637,Z637⟩,⟨Z1458,Z7056,Z1458,Z1458⟩,Z2761,Z4223⟩,⟨⟨(R u112 Z804 112),(R Z5683 u100 100),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R Z1657 u128 128),Z7352,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u127 (R u121 Z3055 121) 127),(R Z4489 u100 100)⟩⟩,⟨⟨⟨Z194,(R (R Z4892 u76 76) u124 124),Z194,Z194⟩,⟨Z1088,Z6766,Z1088,Z1088⟩,(R u71 Z2023 71),Z3591⟩,⟨⟨(R u65 Z415 65),Z5298,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z6884,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2556,(R Z3976 u76 76)⟩,⟨⟨(R Z673 u30 30),Z5513,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1530 126),(R Z7128 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u126 (R u102 Z2818 102) 126),(R Z4267 u100 100)⟩,⟨⟨Z864,(R (R Z5794 u107 107) u124 124),Z864,Z864⟩,⟨Z1712,(R Z7447 u28 28),Z1712,Z1712⟩,Z3322,(R Z4610 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4696,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z945 84),(R Z5864 u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u52 Z1824 52),Z7636,(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z3388⟩,⟨⟨Z294,(R Z4982 u107 107),Z294,Z294⟩,⟨(R u7 Z1135 7),Z6803,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2204,Z3666⟩,⟨⟨(R u106 Z485 106),(R Z5359 u100 100),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R Z1337 u122 122),Z6934,(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R Z2660 u116 116),(R (R Z4044 u76 76) u124 124)⟩,⟨⟨(R u7 Z719 7),(R Z5582 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1586 127),(R Z7238 u28 28),(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2907,Z4347⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4749 u76 76) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z6728,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u102 Z1953 102),Z7722,(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z3472⟩,⟨⟨(R u71 Z329 71),(R Z5034 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1184,Z6822,Z1184,Z1184⟩,Z2401,Z3801⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5419 u100 100),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1388,Z7002,Z1388,Z1388⟩,(R u52 (R Z2688 u20 20) 52),Z4112⟩,⟨⟨Z764,Z5640,Z764,Z764⟩,⟨Z1634,Z7309,Z1634,Z1634⟩,(R u121 Z2957 121),Z4412⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4836 u76 76) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1058,Z6752,Z1058,Z1058⟩,(R u7 Z1992 7),Z3534⟩,⟨⟨(R u71 Z362 71),(R Z5233 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1232,(R Z6847 u28 28),Z1232,Z1232⟩,(R u57 Z2509 57),Z3861⟩,⟨⟨Z647,Z5482,Z647,Z647⟩,⟨(R (R Z1471 u30 30) u61 61),Z7070,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R Z2769 u125 125),Z4236⟩,⟨⟨(R u1 Z823 1),(R Z5694 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),Z7377,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z3208 126),(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4901 u76 76) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6770,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u112 (R u102 Z2070 102) 112),Z3596⟩,⟨⟨(R u65 Z424 65),Z5307,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R Z6891 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2596,(R Z3992 u76 76)⟩,⟨⟨Z683,(R Z5524 u100 100),Z683,Z683⟩,⟨(R u126 Z1539 126),Z7152,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u127 Z2853 127),Z4291⟩,⟨⟨(R u84 Z892 84),(R (R Z5809 u107 107) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z7469,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,Z3337,Z4627⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4643 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z903 84),Z5825,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1787,Z7516,Z1787,Z1787⟩,Z3353⟩,⟨⟨Z247,(R Z4935 u124 124),Z247,Z247⟩,⟨Z1114,(R Z6783 u28 28),Z1114,Z1114⟩,(R u57 Z2095 57),Z3615⟩,⟨⟨Z436,(R Z5328 u100 100),Z436,Z436⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6905,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R Z2611 u122 122),(R Z4018 u76 76)⟩,⟨⟨Z692,(R (R Z5530 u100 100) u124 124),Z692,Z692⟩,⟨(R u126 Z1546 126),(R Z7178 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u127 Z2859 127),Z4303⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4703 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,Z6716,Z969,Z969⟩,⟨(R u52 Z1837 52),Z7654,(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z3427⟩,⟨⟨(R u7 Z317 7),(R Z4994 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),Z6809,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2213 u44 44),Z3738⟩,⟨⟨Z503,Z5394,Z503,Z503⟩,⟨Z1355,Z6964,Z1355,Z1355⟩,Z2665,Z4064⟩,⟨⟨(R u71 Z733 71),(R Z5593 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1595 127),(R Z7250 u28 28),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R (R Z2926 u116 116) u128 128),Z4359⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4793 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,Z6735,Z1023,Z1023⟩,⟨(R u102 Z1963 102),(R Z7745 u28 28),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3503⟩,⟨⟨(R u7 Z335 7),(R Z5049 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1213 84),Z6832,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u112 Z2431 112),Z3823⟩,⟨⟨Z621,(R Z5441 u124 124),Z621,Z621⟩,⟨Z1393,Z7038,Z1393,Z1393⟩,(R (R Z2743 u54 54) u61 61),Z4192⟩,⟨⟨(R Z782 u48 48),(R (R Z5674 u100 100) u107 107),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1643,Z7332,Z1643,Z1643⟩,Z3018,Z4451⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4845 u76 76) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1073,Z6757,Z1073,Z1073⟩,(R u71 Z2012 71),Z3566⟩,⟨⟨(R u71 Z367 71),(R Z5252 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1245 57),Z6860,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u121 Z2541 121),Z3875⟩,⟨⟨Z654,(R Z5497 u124 124),Z654,Z654⟩,⟨Z1487,Z7083,Z1487,Z1487⟩,(R u126 (R u102 Z2806 102) 126),Z4255⟩,⟨⟨(R u65 Z847 65),(R (R Z5700 u100 100) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),(R Z7424 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z4506 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4682,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,(R Z5835 u124 124),Z909,Z909⟩,⟨(R Z1814 u100 100),Z7587,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3373⟩,⟨⟨(R Z271 u38 38),Z4960,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1123,Z6788,Z1123,Z1123⟩,(R u121 Z2126 121),Z3620⟩,⟨⟨Z454,(R Z5340 u100 100),Z454,Z454⟩,⟨Z1317,Z6919,Z1317,Z1317⟩,(R u52 Z2623 52),(R Z4028 u76 76)⟩,⟨⟨(R Z702 u110 110),Z5563,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1558,(R Z7192 u28 28),Z1558,Z1558⟩,(R u127 Z2866 127),Z4316⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4722 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1001 84),Z6720,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1899 102),Z7673,(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3441⟩,⟨⟨(R u71 Z321 71),(R Z4999 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z6813,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2321 u61 61),Z3756⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5406 u124 124),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1365 u28 28),Z6973,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u52 Z2671 52),Z4092⟩,⟨⟨(R u71 Z742 71),(R Z5617 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1606,Z7275,Z1606,Z1606⟩,(R u57 Z2939 57),(R Z4376 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4811 u76 76) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1030,Z6742,Z1030,Z1030⟩,⟨(R (R u102 Z1972 102) u110 110),Z7798,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,Z3521⟩,⟨⟨(R u7 Z339 7),Z5200,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1221 84),Z6838,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u127 Z2443 127),Z3835⟩,⟨⟨Z629,(R Z5449 u100 100),Z629,Z629⟩,⟨(R u84 Z1431 84),Z7046,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2755,Z4204⟩,⟨⟨Z798,(R (R (R Z5678 u100 100) u107 107) u124 124),Z798,Z798⟩,⟨(R Z1654 u128 128),Z7337,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u57 Z3032 57),(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨Z163,(R Z4880 u76 76),Z163,Z163⟩,⟨Z1077,Z6763,Z1077,Z1077⟩,(R u71 Z2019 71),Z3574⟩,⟨⟨(R u1 Z389 1),(R Z5279 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),Z6868,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u121 Z2548 121),(R Z3927 u100 100)⟩,⟨⟨(R u46 Z665 46),(R Z5504 u124 124),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1497 u125 125),Z7109,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u126 Z2813 126),Z4263⟩,⟨⟨(R u65 Z854 65),(R Z5790 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),(R Z7444 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u127 (R Z3263 u125 125) 127),(R Z4599 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4687 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z938 u20 20),Z5857,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1819,Z7613,Z1819,Z1819⟩,Z3384⟩,⟨⟨(R u102 Z291 102),Z4973,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1127,Z6795,Z1127,Z1127⟩,(R u108 (R u106 Z2177 106) 108),Z3647⟩,⟨⟨(R u106 Z476 106),(R Z5355 u100 100),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1328,Z6925,Z1328,Z1328⟩,Z2652,(R Z4038 u76 76)⟩,⟨⟨(R u7 Z710 7),(R Z5575 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1581,(R Z7217 u28 28),Z1581,Z1581⟩,Z2878,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4739 u76 76) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1010 84),Z6724,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1911,Z7699,Z1911,Z1911⟩,Z3452⟩,⟨⟨(R u71 Z326 71),Z5030,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R Z6819 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2345 u110 110) u125 125),Z3778⟩,⟨⟨Z548,Z5412,Z548,Z548⟩,⟨Z1376,Z6983,Z1376,Z1376⟩,(R u52 Z2678 52),Z4104⟩,⟨⟨(R u71 Z749 71),Z5629,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z7300,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4403⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4824 u76 76) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,Z6749,Z1044,Z1044⟩,(R u7 Z1984 7),Z3528⟩,⟨⟨(R u7 Z343 7),(R Z5220 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1226 84),(R Z6842 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u112 (R u108 Z2498 108) 112),Z3858⟩,⟨⟨Z641,(R Z5475 u107 107),Z641,Z641⟩,⟨Z1461,Z7057,Z1461,Z1461⟩,Z2764,Z4224⟩,⟨⟨(R Z805 u76 76),(R Z5684 u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1658 u128 128),(R Z7355 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u127 (R u121 Z3057 121) 127),(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4895 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6767,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u112 (R u102 Z2058 102) 112),Z3593⟩,⟨⟨(R u65 Z418 65),Z5300,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),Z6885,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2560,(R Z3982 u76 76)⟩,⟨⟨Z679,Z5518,Z679,Z679⟩,⟨(R u126 Z1533 126),(R Z7130 u28 28),(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2825,(R Z4279 u107 107)⟩,⟨⟨Z869,(R Z5804 u107 107),Z869,Z869⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z7448 u28 28),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,Z3325,(R Z4612 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4698,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z947 84),(R Z5866 u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1825,Z7642,Z1825,Z1825⟩,Z3390⟩,⟨⟨(R u7 Z302 7),Z4985,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),Z6805,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2206,Z3670⟩,⟨⟨(R u106 Z486 106),(R Z5360 u100 100),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1338 u122 122),Z6939,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R Z2661 u116 116),Z4055⟩,⟨⟨(R u7 Z720 7),(R Z5584 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1588 127),Z7239,(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2908,Z4348⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4772 u76 76) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6730,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u102 Z1954 102),(R Z7733 u28 28),(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3491⟩,⟨⟨(R u71 Z330 71),Z5042,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1197,Z6823,Z1197,Z1197⟩,Z2412,Z3803⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5429 u124 124),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1389,Z7009,Z1389,Z1389⟩,Z2719,(R Z4114 u124 124)⟩,⟨⟨Z769,(R Z5641 u124 124),Z769,Z769⟩,⟨Z1635,(R Z7310 u28 28),Z1635,Z1635⟩,(R u121 Z2961 121),(R Z4415 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1060,Z6753,Z1060,Z1060⟩,(R u7 Z1993 7),Z3545⟩,⟨⟨(R u71 Z363 71),(R Z5235 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,Z6849,Z1235,Z1235⟩,(R u57 Z2512 57),Z3863⟩,⟨⟨Z649,Z5485,Z649,Z649⟩,⟨(R (R Z1472 u30 30) u61 61),Z7071,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2770 u125 125),Z4240⟩,⟨⟨(R u1 Z827 1),(R Z5695 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1675 1),Z7378,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R Z4495 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4922,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,Z6772,Z1103,Z1103⟩,(R u112 (R u102 Z2071 102) 112),Z3610⟩,⟨⟨(R u65 Z427 65),(R Z5308 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z6892,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2605,(R Z3996 u76 76)⟩,⟨⟨Z684,(R Z5526 u100 100),Z684,Z684⟩,⟨(R u126 Z1541 126),Z7153,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2854,Z4295⟩,⟨⟨(R u84 Z894 84),(R Z5811 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z7502 u28 28),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,Z3339,Z4628⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4644 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z904 84),(R Z5826 u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1788,Z7547,Z1788,Z1788⟩,Z3355⟩,⟨⟨Z268,(R Z4940 u100 100),Z268,Z268⟩,⟨Z1116,Z6785,Z1116,Z1116⟩,(R u121 (R u106 Z2115 106) 121),Z3616⟩,⟨⟨Z440,Z5332,Z440,Z440⟩,⟨(R (R Z1312 u28 28) u58 58),Z6910,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R Z2612 u116 116) u122 122),(R Z4019 u76 76)⟩,⟨⟨Z695,(R Z5553 u107 107),Z695,Z695⟩,⟨Z1547,Z7181,Z1547,Z1547⟩,(R u127 Z2860 127),(R Z4307 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4704 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z997 84),Z6717,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1871,Z7667,Z1871,Z1871⟩,Z3428⟩,⟨⟨(R u71 Z318 71),(R Z4996 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),Z6810,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2295,Z3739⟩,⟨⟨Z514,(R Z5395 u124 124),Z514,Z514⟩,⟨Z1358,Z6965,Z1358,Z1358⟩,(R u52 Z2667 52),Z4068⟩,⟨⟨(R u71 Z736 71),(R Z5594 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1597 127),(R Z7252 u28 28),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R Z2928 u128 128),(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4796 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1025,(R Z6738 u28 28),Z1025,Z1025⟩,⟨(R u102 Z1966 102),(R Z7749 u28 28),(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z3505⟩,⟨⟨(R u7 Z336 7),(R Z5052 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1215 84),Z6833,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u127 (R u112 Z2435 112) 127),Z3827⟩,⟨⟨Z625,(R (R Z5445 u100 100) u107 107),Z625,Z625⟩,⟨Z1421,Z7041,Z1421,Z1421⟩,(R (R Z2744 u54 54) u61 61),Z4195⟩,⟨⟨Z787,(R (R Z5675 u100 100) u107 107),Z787,Z787⟩,⟨Z1644,(R Z7333 u28 28),Z1644,Z1644⟩,(R u57 Z3020 57),Z4452⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4846 u76 76) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1074,Z6758,Z1074,Z1074⟩,(R u71 Z2013 71),Z3568⟩,⟨⟨(R u71 Z368 71),(R Z5253 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1248 57),Z6863,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2542 121),Z3881⟩,⟨⟨(R u46 Z656 46),Z5500,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1490,Z7095,Z1490,Z1490⟩,(R u126 Z2807 126),Z4256⟩,⟨⟨(R u65 Z849 65),(R Z5702 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),Z7427,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z4508 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4683,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z910,Z5853,Z910,Z910⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7588 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z3375⟩,⟨⟨Z284,(R Z4964 u124 124),Z284,Z284⟩,⟨Z1124,Z6790,Z1124,Z1124⟩,(R u121 Z2128 121),Z3642⟩,⟨⟨(R Z462 u42 42),Z5344,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1322,Z6920,Z1322,Z1322⟩,Z2629,(R Z4030 u76 76)⟩,⟨⟨(R Z703 u110 110),(R Z5564 u124 124),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1574,Z7194,Z1574,Z1574⟩,(R u127 Z2868 127),Z4319⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4723 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1004 84),(R Z6721 u28 28),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1900 102),(R Z7690 u28 28),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3443⟩,⟨⟨(R u71 Z322 71),(R (R Z5000 u100 100) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z6815,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2334,Z3757⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5408,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1368,Z6975,Z1368,Z1368⟩,(R u52 Z2672 52),Z4099⟩,⟨⟨(R u71 Z745 71),(R Z5619 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1614,Z7293,Z1614,Z1614⟩,(R u57 Z2940 57),Z4392⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4814 u76 76) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,Z6743,Z1032,Z1032⟩,⟨(R (R u102 Z1974 102) u110 110),Z7800,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,Z3522⟩,⟨⟨(R u7 Z340 7),Z5203,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1223,(R Z6839 u28 28),Z1223,Z1223⟩,(R u112 (R u108 Z2485 108) 112),Z3837⟩,⟨⟨Z631,(R Z5451 u100 100),Z631,Z631⟩,⟨(R (R Z1443 u76 76) u124 124),Z7053,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,Z2757,(R Z4206 u100 100)⟩,⟨⟨(R u112 Z799 112),(R Z5681 u100 100),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R Z1655 u128 128),Z7344,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u57 Z3033 57),(R Z4482 u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4881 u76 76) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1079,Z6764,Z1079,Z1079⟩,(R u71 Z2021 71),Z3579⟩,⟨⟨(R u1 Z392 1),(R Z5282 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),Z6871,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 Z2550 121),(R Z3939 u107 107)⟩,⟨⟨(R u46 Z667 46),(R Z5506 u124 124),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1498 u125 125),Z7119,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u126 (R u102 Z2815 102) 126),Z4264⟩,⟨⟨(R u65 Z856 65),(R Z5791 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),(R Z7445 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3318,(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4688 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z940 u20 20),(R Z5858 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u52 Z1821 52),(R Z7633 u28 28),(R u52 Z1821 52),(R u52 Z1821 52)⟩,Z3385⟩,⟨⟨(R u102 Z292 102),(R Z4977 u124 124),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1128,Z6797,Z1128,Z1128⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3649⟩,⟨⟨Z483,(R Z5357 u100 100),Z483,Z483⟩,⟨Z1331,Z6926,Z1331,Z1331⟩,Z2656,(R (R Z4041 u76 76) u124 124)⟩,⟨⟨(R u7 Z714 7),Z5578,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1582,Z7232,Z1582,Z1582⟩,(R u52 Z2897 52),(R Z4335 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4745 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1013 84),Z6725,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1923,Z7713,Z1923,Z1923⟩,Z3470⟩,⟨⟨(R u71 Z327 71),Z5031,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),Z6820,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2346 u110 110) u125 125),Z3783⟩,⟨⟨Z551,(R Z5413 u124 124),Z551,Z551⟩,⟨Z1378,Z6991,Z1378,Z1378⟩,(R u52 Z2680 52),Z4108⟩,⟨⟨(R u71 Z751 71),(R Z5630 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7301,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2955 121),Z4404⟩⟩,⟨⟨⟨Z88,(R (R Z4826 u76 76) u100 100),Z88,Z88⟩,⟨Z1053,Z6750,Z1053,Z1053⟩,(R u7 Z1986 7),Z3530⟩,⟨⟨(R u7 Z344 7),(R Z5223 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1227 84),(R Z6843 u28 28),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R u112 (R Z2504 u110 110) 112) u128 128),Z3859⟩,⟨⟨Z644,(R Z5476 u107 107),Z644,Z644⟩,⟨(R (R Z1469 u30 30) u61 61),Z7061,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2766 u125 125),Z4231⟩,⟨⟨(R u1 Z814 1),(R (R Z5685 u100 100) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R Z7356 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z3059 121),(R Z4491 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4896 u76 76) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6768,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u102 Z2059 102),Z3594⟩,⟨⟨(R u65 Z421 65),(R Z5301 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),Z6887,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2585 u54 54) u58 58),(R Z3984 u76 76)⟩,⟨⟨Z680,(R Z5519 u124 124),Z680,Z680⟩,⟨(R u126 Z1535 126),(R Z7131 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2826,Z4283⟩,⟨⟨Z882,(R (R Z5805 u107 107) u124 124),Z882,Z882⟩,⟨(R u102 Z1744 102),Z7454,(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z3326,(R (R Z4614 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4699,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z948 84),(R Z5869 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u52 Z1828 52),(R Z7645 u28 28),(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z3413⟩,⟨⟨(R u7 Z308 7),Z4986,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),Z6806,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2207,Z3716⟩,⟨⟨(R Z487 u76 76),(R (R Z5361 u100 100) u124 124),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1339 u122 122),Z6940,(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R Z2662 u116 116),Z4056⟩,⟨⟨(R u7 Z722 7),(R (R Z5589 u100 100) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1589 127),Z7247,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2914,Z4351⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4778 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z6731,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u102 Z1956 102),(R Z7734 u28 28),(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z3495⟩,⟨⟨(R u71 Z331 71),Z5044,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1203 u20 20),Z6826,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2426 u48 48) u63 63),Z3805⟩,⟨⟨Z599,(R Z5431 u100 100),Z599,Z599⟩,⟨Z1390,Z7016,Z1390,Z1390⟩,Z2735,(R Z4115 u124 124)⟩,⟨⟨Z770,(R Z5645 u124 124),Z770,Z770⟩,⟨Z1637,Z7313,Z1637,Z1637⟩,(R u121 Z2962 121),(R Z4416 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4841 u76 76) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1067,(R Z6754 u28 28),Z1067,Z1067⟩,(R u7 Z1995 7),Z3546⟩,⟨⟨(R u71 Z364 71),(R Z5245 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),Z6850,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u57 Z2518 57),Z3864⟩,⟨⟨Z651,(R Z5486 u124 124),Z651,Z651⟩,⟨Z1476,(R Z7072 u28 28),Z1476,Z1476⟩,(R Z2771 u125 125),Z4243⟩,⟨⟨(R u65 Z840 65),(R (R Z5696 u100 100) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z7404,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u127 Z3255 127),(R Z4496 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4923,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,Z6773,Z1105,Z1105⟩,(R u102 Z2072 102),Z3611⟩,⟨⟨(R u65 Z428 65),(R Z5315 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1282,Z6894,Z1282,Z1282⟩,(R (R Z2607 u116 116) u122 122),(R (R Z4002 u76 76) u100 100)⟩,⟨⟨Z686,(R Z5527 u100 100),Z686,Z686⟩,⟨(R u126 Z1542 126),Z7155,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2855,Z4298⟩,⟨⟨Z897,(R (R Z5812 u107 107) u124 124),Z897,Z897⟩,⟨(R u102 Z1757 102),Z7503,(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z3341,Z4631⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20291 ok20291)
