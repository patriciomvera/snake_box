import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s44542 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162391) (lf 8191327255104513048646) (lf 90117)) (node (lf 85232590957989897477251082) (lf 1035930175722176523) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 104466155389082) (lf 8412553061706957799468) (lf 104466155389082) (lf 104466155389082)) (node (lf 1777753) (lf 7453223270889304653832) (lf 1777753) (lf 1777753))) (node (node (lf 79791760605869319544422404) (lf 3244363) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10805813401) (lf 128650914381835) (lf 10805813401) (lf 10805813401)) (node (lf 47834058006599) (lf 954873077803057204) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376005665) (lf 7305703363693911605260) (lf 6376005665) (lf 6376005665))) (node (node (lf 2214731789) (lf 3449251) (lf 2214731789) (lf 2214731789)) (node (lf 2751766537) (lf 1026904285441196056) (lf 2751766537) (lf 2751766537)) (node (lf 129206509478091) (lf 8412679170193105797178) (lf 129206509478091) (lf 129206509478091)) (node (lf 8121098341) (lf 7305766419586253045782) (lf 8121098341) (lf 8121098341))) (node (node (lf 47832446984211) (lf 125351036780555) (lf 47832446984211) (lf 47832446984211)) (node (lf 8781505959783715651750) (lf 126450682724392) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912656949392) (lf 1035945570093285462) (lf 114912656949392) (lf 114912656949392)) (node (lf 2023603) (lf 828759099599880230) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1335429) (lf 3244321) (lf 1335429) (lf 1335429)) (node (lf 18143888236565) (lf 109960223506504) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732696719070564040734) (lf 8633995055385167888428) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 119311441764553) (lf 7674638242969750470664) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 1400971) (lf 3424597) (lf 1400971) (lf 1400971)) (node (lf 12013854883) (lf 1035911484024356888) (lf 12013854883) (lf 12013854883)) (node (lf 127007486173379) (lf 116555749425204) (lf 127007486173379) (lf 127007486173379)) (node (lf 15504023779) (lf 7305631310497920057364) (lf 15504023779) (lf 15504023779))) (node (node (lf 11879587985) (lf 9060122635) (lf 11879587985) (lf 11879587985)) (node (lf 129204361715875) (lf 6862963500321660567580) (lf 129204361715875) (lf 129204361715875)) (node (lf 42336231399437) (lf 8412679177889687191624) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630363545429098570) (lf 999900282681540634) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7895918115861830975622) (lf 1053936879865249836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12282388643) (lf 109958679560232) (lf 12282388643) (lf 12282388643)) (node (lf 14430134419) (lf 1035953267077333092) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 7674755353052736733222) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483101701) (lf 3178801) (lf 2483101701) (lf 2483101701)) (node (lf 1302559) (lf 1026938371845161046) (lf 1302559) (lf 1302559)) (node (lf 12416589985) (lf 8412697176895033917484) (lf 12416589985) (lf 12416589985)) (node (lf 1558295504352788506) (lf 7969885227341442498568) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 6346382602072256233604) (lf 3375457) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1026915284114751620) (lf 8486340027006813945880) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 125352782102580) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876132) (lf 972878684514615316) (lf 1876132) (lf 1876132))) (node (node (lf 12013756563) (lf 1035911486239457304) (lf 12013756563) (lf 12013756563)) (node (lf 3288702989) (lf 954848890426392604) (lf 3288702989) (lf 3288702989)) (node (lf 7449747535) (lf 109959216758856) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574823) (lf 8781397864592202580000) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10330573015638421438472) (lf 116557292929076) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105015777091763) (lf 1053962166686400552) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295908500) (lf 5903624711100845686792) (lf 14295908500) (lf 14295908500)) (node (lf 3260675) (lf 8191246178216592326704) (lf 3260675) (lf 3260675)))) (node (node (node (lf 73735) (lf 3350935) (lf 73735) (lf 73735)) (node (lf 12819095707) (lf 119855828156506) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 1053936879261270060) (lf 14161633475) (lf 14161633475)) (node (lf 8523603999) (lf 7453151215494289850380) (lf 8523603999) (lf 8523603999))) (node (node (lf 1187975) (lf 3162479) (lf 1187975) (lf 1187975)) (node (lf 100617059360931) (lf 8412670144302153367576) (lf 100617059360931) (lf 100617059360931)) (node (lf 972891882211819656) (lf 963870384271835190) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 135805189808295) (lf 8191093041535610290198) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 117108525703317) (lf 1035913685262712860) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154468903) (lf 819749693805658152) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 8412697198885266473044) (lf 16040845519) (lf 16040845519)) (node (lf 131407344681134) (lf 7453376406470775062560) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 119309428007061) (lf 981884783385329718) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653869361651925158) (lf 8456699944) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 8191029983444245594120) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195149) (lf 999917876880851032) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155655) (lf 3293463) (lf 8191327257303536304202) (lf 155655)) (node (lf 102814874558611) (lf 102262634921995) (lf 102814874558611) (lf 102814874558611)) (node (lf 483373) (lf 837764096744439852) (lf 483373) (lf 483373)) (node (lf 5973401673) (lf 7010510420318724866056) (lf 5973401673) (lf 5973401673))) (node (node (lf 684626317392527492) (lf 3391821) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1335331) (lf 9329115248) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 109958679560244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 193520355377184) (lf 972854491232108556) (lf 193520355377184) (lf 193520355377184))) (node (node (lf 3288473609) (lf 3219847) (lf 3288473609) (lf 3288473609)) (node (lf 58827831877675) (lf 1035911485232824344) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416439491) (lf 1026922978078392378) (lf 120410416439491) (lf 120410416439491)) (node (lf 8120999977) (lf 936831191234412566) (lf 8120999977) (lf 8120999977))) (node (node (lf 84023517546404981246148614) (lf 7516520459) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 91882494582086001678942224) (lf 8456142888) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5704933443) (lf 8634103167064992415834) (lf 5704933443) (lf 5704933443)) (node (lf 135255098540210) (lf 101166210383910) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 1335431) (lf 3227941) (lf 1335431) (lf 1335431)) (node (lf 18143888187405) (lf 112158239719435) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325087) (lf 7896161321232462676012) (lf 12819325087) (lf 12819325087)) (node (lf 119311374647496) (lf 891813890416492552) (lf 119311374647496) (lf 119311374647496))) (node (node (lf 81000833945388945089052676) (lf 3424599) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8338730055520019054755) (lf 7895981166252251250712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466154191170060422) (lf 1026938369496236084) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15772475619) (lf 6125057704176870785044) (lf 15772475619) (lf 15772475619))) (node (node (lf 1204243) (lf 126452897726475) (lf 1204243) (lf 1204243)) (node (lf 8633859947400709554314) (lf 837755296490618908) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495237412451287052) (lf 981894677983346760) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411962059) (lf 8191327230915257237530) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1253401) (lf 94567329038380) (lf 1253401) (lf 1253401)) (node (lf 837769598262853778) (lf 112158239719464) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1744981) (lf 125352782200932) (lf 1744981) (lf 1744981)) (node (lf 206716307161176) (lf 7305703380186586021930) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 4630618117) (lf 3326257) (lf 4630618117) (lf 4630618117)) (node (lf 6375612447) (lf 117656804786262) (lf 6375612447) (lf 6375612447)) (node (lf 104465954111648) (lf 981879284820557868) (lf 104465954111648) (lf 104465954111648)) (node (lf 120410684874907) (lf 8781650052977196253192) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 139275) (lf 3514795) (lf 139275) (lf 139275)) (node (lf 30239321546787) (lf 7527172385566955733016) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535120437257) (lf 126452293746740) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 7674737328758622568468) (lf 7449927719) (lf 7449927719))) (node (node (lf 46732801122323) (lf 83571944390680) (lf 46732801122323) (lf 46732801122323)) (node (lf 95119232770189) (lf 963856090620674076) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 963882478497087564) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324327) (lf 7305703374689027883040) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 119307280507029) (lf 126450682724363) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015777091735) (lf 1053967664244621352) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232775720983) (lf 828743704423596040) (lf 52232775720983) (lf 52232775720983)) (node (lf 3350935) (lf 999903583229689918) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122439) (lf 3195205) (lf 1122439) (lf 1122439)) (node (lf 14966841503) (lf 125353654681700) (lf 14966841503) (lf 14966841503)) (node (lf 46734412161093) (lf 963870381587218484) (lf 46734412161093) (lf 46734412161093)) (node (lf 69825364418639) (lf 8781316788803793485836) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1302667) (lf 3342703) (lf 1302667) (lf 1302667)) (node (lf 1035923583015338118) (lf 954846692342661144) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118761216090248) (lf 1035927977370370102) (lf 118761216090248) (lf 118761216090248)) (node (lf 1108012517094375590) (lf 7453232285785140805654) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7822122132367603810436) (lf 85769960259595) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468967) (lf 981879282806915112) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418185) (lf 1035944470044786772) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584210993) (lf 6494001601647080685604) (lf 7584210993) (lf 7584210993))) (node (node (lf 119309428007049) (lf 100063074762763) (lf 119309428007049) (lf 119309428007049)) (node (lf 9076653868811560468630) (lf 1035922479140732972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976631447) (lf 6125039683181291503624) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326221) (lf 7453376422963449479230) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548875) (lf 3195163) (lf 548875) (lf 548875)) (node (lf 120409073901723) (lf 963880280480464968) (lf 120409073901723) (lf 120409073901723)) (node (lf 368669) (lf 7896107278036934131756) (lf 368669) (lf 368669)) (node (lf 5973385289) (lf 7674593206973476683784) (lf 5973385289) (lf 5973385289))) (node (node (lf 900803498022609030) (lf 3178833) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 2886000675) (lf 702645112269930520) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 1035940071326974004) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6913040483) (lf 828744804740546580) (lf 6913040483) (lf 6913040483))) (node (node (lf 5436219409) (lf 3408255) (lf 5436219409) (lf 5436219409)) (node (lf 90068884532267570048622602) (lf 774704900767809564) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8043708269824413548682) (lf 1053944575440011322) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7583899689) (lf 8191327228716233981974) (lf 7583899689) (lf 7583899689))) (node (node (lf 118207768879251) (lf 9060728872) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702701) (lf 100063611633704) (lf 11879702701) (lf 11879702701)) (node (lf 5839151123) (lf 1035947768579670106) (lf 5839151123) (lf 5839151123)) (node (lf 8121147479) (lf 972878685722574886) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597579) (lf 3260711) (lf 1597579) (lf 1597579)) (node (lf 88521223397517) (lf 1035944471588290644) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911309471) (lf 954857686519414828) (lf 105015911309471) (lf 105015911309471)) (node (lf 119311374549144) (lf 1071957875511640072) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 112709673787525) (lf 3342681) (lf 112709673787525) (lf 112709673787525)) (node (lf 55528894308389) (lf 774702706844860440) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120453701) (lf 1026940568519524404) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772442787) (lf 7010510426915794632724) (lf 15772442787) (lf 15772442787))) (node (node (lf 5570224147) (lf 83571943735320) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 85769423585308) (lf 1417261) (lf 1417261)) (node (lf 114362968260748) (lf 1026930674257133640) (lf 114362968260748) (lf 114362968260748)) (node (lf 130857656139978) (lf 7305649331493499338784) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 18143619768329) (lf 94566456066055) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499191) (lf 116555749425192) (lf 1499191) (lf 1499191)) (node (lf 1531272257522516036) (lf 126451891175526) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1720444884563509310) (lf 855785096081817648) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 9463472261) (lf 9463472261)) (node (lf 4228112407) (lf 117656200593419) (lf 4228112407) (lf 4228112407)) (node (lf 5570601027) (lf 1026915281094344748) (lf 5570601027) (lf 5570601027)) (node (lf 120410617757850) (lf 6051198665889813790732) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 253963) (lf 3506533) (lf 253963) (lf 253963)) (node (lf 56628540153895) (lf 900803495874592792) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933703852041) (lf 8053981236) (lf 48933703852041) (lf 48933703852041)) (node (lf 65428391780423) (lf 7969903248337021779988) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 46732801187861) (lf 85770967089180) (lf 46732801187861) (lf 46732801187861)) (node (lf 96768634470540) (lf 1026906485001322524) (lf 96768634470540) (lf 96768634470540)) (node (lf 14027448519) (lf 1035940072535146572) (lf 14027448519) (lf 14027448519)) (node (lf 110620845065368920025317422) (lf 972878685319921696) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 101715094462601) (lf 8053489675) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642841255) (lf 1053968763756265512) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151174) (lf 7969660047360073564168) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3383707) (lf 122058139484228) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 3162439) (lf 1122313) (lf 1122313)) (node (lf 2214830105) (lf 126453166243942) (lf 2214830105) (lf 2214830105)) (node (lf 46734412128261) (lf 100064014286900) (lf 46734412128261) (lf 46734412128261)) (node (lf 122610177982670) (lf 7305604284502109274124) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 1433735) (lf 3391859) (lf 1433735) (lf 1433735)) (node (lf 26940786663461) (lf 963853890657894424) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979623499) (lf 100063612108854) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121016421) (lf 828759098526138390) (lf 8121016421) (lf 8121016421))) (node (node (lf 954848893111279748) (lf 9328558120) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12819243183) (lf 94566053412904) (lf 12819243183) (lf 12819243183)) (node (lf 101553901283135817486237712) (lf 116556689244244) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974947) (lf 7305703376888051138596) (lf 974947) (lf 974947))) (node (node (lf 7969822186296669536392) (lf 900822189115768890) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4228341787) (lf 94566456131628) (lf 4228341787) (lf 4228341787)) (node (lf 135804653068439) (lf 7305631303900850290696) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260687) (lf 936857579513495620) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326235) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8043618172539944263818) (lf 1035937872303685643) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 69823216672815) (lf 900814491527741484) (lf 69823216672815) (lf 69823216672815)) (node (lf 8120901705) (lf 828759097586614280) (lf 8120901705) (lf 8120901705))) (node (node (lf 352267) (lf 3293521) (lf 352267) (lf 352267)) (node (lf 11476967587) (lf 954846689523728408) (lf 11476967587) (lf 11476967587)) (node (lf 118211393167559) (lf 112158642372660) (lf 118211393167559) (lf 118211393167559)) (node (lf 7181492323) (lf 5903651739295679725588) (lf 7181492323) (lf 7181492323))) (node (node (lf 14026940557) (lf 3539327) (lf 14026940557) (lf 14026940557)) (node (lf 102815948431523) (lf 1035913683047612444) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634058124478159274122) (lf 7896161336625625464904) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925227) (lf 7453205266386399789082) (lf 1925227) (lf 1925227))) (node (node (lf 100615985488019) (lf 981879282806915079) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691421747) (lf 102262634922024) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 119855224062042) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 936839987327434790) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 7158066364012550996100) (lf 3195179) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 87971467575444) (lf 116556286296075) (lf 87971467575444) (lf 87971467575444)) (node (lf 1564857) (lf 8412679162496524402732) (lf 1564857) (lf 1564857)) (node (lf 50033349713947) (lf 891787497708224520) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 95118293049477) (lf 3473755) (lf 95118293049477) (lf 95118293049477)) (node (lf 125905692565667) (lf 1035911484024455192) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852103) (lf 1035953265466703924) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876194) (lf 855785094202769428) (lf 1876194) (lf 1876194))) (node (node (lf 14161191059) (lf 900803497418096664) (lf 14161191059) (lf 14161191059)) (node (lf 3020251173) (lf 837755300651417628) (lf 3020251173) (lf 3020251173)) (node (lf 1695823) (lf 1035937873914544200) (lf 1695823) (lf 1695823)) (node (lf 1071985919098699946) (lf 7305658338692754096160) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 48930482233365) (lf 100064618266676) (lf 48930482233365) (lf 48930482233365)) (node (lf 65424633159703) (lf 117655797940264) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530389) (lf 128651317149802) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195139) (lf 891809487940780080) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074117765) (lf 3211583) (lf 11074117765) (lf 11074117765)) (node (lf 10805829783) (lf 119855828041818) (lf 10805829783) (lf 10805829783)) (node (lf 97322144410151951708749891) (lf 1035922480349102124) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 8523604059) (lf 828743704692031500) (lf 8523604059) (lf 8523604059))) (node (node (lf 647199) (lf 3391851) (lf 647199) (lf 647199)) (node (lf 88859811084653856798556166) (lf 8412634115505134338072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614601) (lf 900819989085880374) (lf 114912455614601) (lf 114912455614601)) (node (lf 127008828350631) (lf 7305631311597431685142) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 86321931657363) (lf 837755301926486044) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 1053928082765594652) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 8412679184486756958292) (lf 14966972619) (lf 14966972619)) (node (lf 131407411994799) (lf 891800691847757856) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 101715631349909) (lf 837769595577647158) (lf 101715631349909) (lf 101715631349909)) (node (lf 135802505322663) (lf 128650377510952) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748119) (lf 675614715459846152) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260681) (lf 1071965575314260038) (lf 3260681) (lf 3260681)))) (node (node (node (lf 40134926082057) (lf 3293511) (lf 40134926082057) (lf 40134926082057)) (node (lf 88521357631641) (lf 126452897923174) (lf 88521357631641) (lf 88521357631641)) (node (lf 97926681079912863791333380) (lf 102262098051124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122609909481630) (lf 7453205258689818394636) (lf 122609909481630) (lf 122609909481630))) (node (node (lf 1695919) (lf 3252619) (lf 1695919) (lf 1695919)) (node (lf 3288670247) (lf 981868289167409176) (lf 3288670247) (lf 3288670247)) (node (lf 99740291233317385855918090) (lf 900822187572265018) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584145481) (lf 936849887629803542) (lf 7584145481) (lf 7584145481))) (node (node (lf 30238650343447) (lf 102263909990440) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452267) (lf 112155286732840) (lf 16040452267) (lf 16040452267)) (node (lf 941365585509941392) (lf 1026938370301657174) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 679987) (lf 7674755351953225105444) (lf 679987) (lf 679987))) (node (node (lf 50031738724379) (lf 963872583899070522) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276699) (lf 819749697698054188) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798002144061571222) (lf 6125057697579801018376) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195157) (lf 972891874627551300) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155653) (lf 3211543) (lf 8781650087062056714310) (lf 155653)) (node (lf 85232590957989897410068490) (lf 1035930178205564986) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816283967642) (lf 8486340038001930223660) (lf 102816283967642) (lf 102816283967642)) (node (lf 5973401685) (lf 8191093033839028895752) (lf 5973401685) (lf 5973401685))) (node (node (lf 79791760605869320014209030) (lf 3260747) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 10805813393) (lf 128652189565034) (lf 10805813393) (lf 10805813393)) (node (lf 56630687899719) (lf 981894675969933364) (lf 56630687899719) (lf 56630687899719)) (node (lf 5973352481) (lf 891813890684928012) (lf 5973352481) (lf 5973352481))) (node (node (lf 3288473613) (lf 3506553) (lf 3288473613) (lf 3288473613)) (node (lf 3288670217) (lf 1026904285978066968) (lf 3288670217) (lf 3288670217)) (node (lf 120410282221763) (lf 963872582892437562) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584129097) (lf 8191210135125922136086) (lf 7584129097) (lf 7584129097))) (node (node (lf 47832447049751) (lf 125353654517800) (lf 47832447049751) (lf 47832447049751)) (node (lf 1450033) (lf 128649974415400) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1053959968602800214) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 7305703377987562766374) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597573) (lf 3277089) (lf 1597573) (lf 1597573)) (node (lf 18143888236557) (lf 1035940071326973963) (lf 18143888236557) (lf 18143888236557)) (node (lf 96114251522628260181950494) (lf 918828889500385324) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 119311441764505) (lf 7969786148149640167432) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 1663115) (lf 3490133) (lf 1663115) (lf 1663115)) (node (lf 15235080355) (lf 83570400231448) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044291) (lf 116556286296116) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772459235) (lf 7453205263087864905748) (lf 15772459235) (lf 15772459235))) (node (node (lf 14027071633) (lf 100064618266635) (lf 14027071633) (lf 14027071633)) (node (lf 129205167055019) (lf 8486276978811053899804) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388872717) (lf 8486466154184659615816) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630363545429098538) (lf 891797393312874522) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7896026202252887867526) (lf 1053936877918584843) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12282388627) (lf 109959216431144) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 1053967664647323748) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 8781587019075087368230) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630585349) (lf 3211569) (lf 4630585349) (lf 4630585349)) (node (lf 2214846491) (lf 1035945571099918422) (lf 2214846491) (lf 2214846491)) (node (lf 1515697) (lf 8486484153190006341676) (lf 1515697) (lf 1515697)) (node (lf 122610245066955) (lf 8191246156226359771144) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 7526974222789667537028) (lf 3408225) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 125355399856260) (lf 837753101091291160) (lf 125355399856260) (lf 125355399856260)) (node (lf 4899528713) (lf 1053968763756265524) (lf 4899528713) (lf 4899528713)) (node (lf 1892455) (lf 7969849205141493235732) (lf 1892455) (lf 1892455))) (node (node (lf 14161240211) (lf 1035911484024225803) (lf 14161240211) (lf 14161240211)) (node (lf 3020201997) (lf 954848890963263516) (lf 3020201997) (lf 3020201997)) (node (lf 5302214727) (lf 109959619412040) (lf 5302214727) (lf 5302214727)) (node (lf 62129856897071) (lf 828755800662294560) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 88520954929301) (lf 117656804573236) (lf 88520954929301) (lf 88520954929301)) (node (lf 101717107957927) (lf 119854284357672) (lf 101717107957927) (lf 101717107957927)) (node (lf 14497259668) (lf 6051198663690790535176) (lf 14497259668) (lf 14497259668)) (node (lf 3285391) (lf 7674755358550294872112) (lf 3285391) (lf 3285391)))) (node (node (node (lf 188423) (lf 3547567) (lf 188423) (lf 188423)) (node (lf 14966579355) (lf 1035953265466703883) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 94566053969964) (lf 15235375299) (lf 15235375299)) (node (lf 52232909938767) (lf 7674512144379207122956) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1302673) (lf 3260783) (lf 1302673) (lf 1302673)) (node (lf 127005875298467) (lf 8486457120597125791768) (lf 127005875298467) (lf 127005875298467)) (node (lf 114362699792520) (lf 1026920778115612726) (lf 114362699792520) (lf 114362699792520)) (node (lf 1108016365720846534) (lf 828753600967917590) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 117108257235077) (lf 1035913683047514123) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228243499) (lf 837764092583575592) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 1026937270790029396) (lf 1712209) (lf 1712209)) (node (lf 131407076245678) (lf 7674737335355692335136) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 101715631349897) (lf 1026920779659116598) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361651925142) (lf 837764092583641132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 7305604282303086018568) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244301) (lf 1071975470918910040) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548871) (lf 3326231) (lf 8191327260602071187536) (lf 548871)) (node (lf 120407060603027) (lf 102263910498362) (lf 120407060603027) (lf 120407060603027)) (node (lf 483357) (lf 837764097147093036) (lf 483357) (lf 483357)) (node (lf 8120901719) (lf 747672309497905160) (lf 8120901719) (lf 8120901719))) (node (node (lf 7379382255801213173892) (lf 3440973) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2617548835) (lf 9060728952) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 109959216431156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585318751787155488) (lf 7674737324360576057356) (lf 1585318751787155488) (lf 1585318751787155488))) (node (node (lf 5435957257) (lf 3416479) (lf 5435957257) (lf 5435957257)) (node (lf 32438747488291) (lf 1053925883742339096) (lf 32438747488291) (lf 32438747488291)) (node (lf 129206509461699) (lf 1035930176393625658) (lf 129206509461699) (lf 129206509461699)) (node (lf 6778593321) (lf 7674737329858134196246) (lf 6778593321) (lf 6778593321))) (node (node (lf 84023517546408279848181766) (lf 9329049640) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11216124826914795126800) (lf 1026920777309929512) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5704933395) (lf 1026940569324912730) (lf 5704933395) (lf 5704933395)) (node (lf 2023543) (lf 891813892429758502) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 1946329101) (lf 963886877550231636) (lf 1946329101) (lf 1946329101)) (node (lf 12819292335) (lf 8043735273822407524396) (lf 12819292335) (lf 12819292335)) (node (lf 977398781112287384) (lf 936849886690279432) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 81000834017446539126980612) (lf 3490135) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351717) (lf 8043555118842196099096) (lf 1351717) (lf 1351717)) (node (lf 8486466157489772093574) (lf 117655261069364) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15504007363) (lf 6493992585651732906004) (lf 15504007363) (lf 15504007363))) (node (node (lf 1543675923) (lf 9060614155) (lf 1543675923) (lf 1543675923)) (node (lf 8633913991695816810634) (lf 1026906483658752028) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1495239061920055308) (lf 981894678385999944) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131407411962027) (lf 6125057710773940551712) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 18143619768341) (lf 94567060668460) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187605) (lf 963886874261880872) (lf 3557187605) (lf 3557187605)) (node (lf 48933972369429) (lf 125352782266468) (lf 48933972369429) (lf 48933972369429)) (node (lf 69826438225983) (lf 972870983906525226) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 2483200005) (lf 3391797) (lf 2483200005) (lf 2483200005)) (node (lf 2080595991) (lf 117656804851798) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 981879285223211052) (lf 1597507) (lf 1597507)) (node (lf 122060489244874) (lf 5534689831825006821388) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 253969) (lf 3375461) (lf 253969) (lf 253969)) (node (lf 56627600613411) (lf 7822320290746845429784) (lf 56627600613411) (lf 56627600613411)) (node (lf 5973286981) (lf 128650377510964) (lf 5973286981) (lf 5973286981)) (node (lf 6912794663) (lf 7969885233938512265236) (lf 6912794663) (lf 6912794663))) (node (node (lf 29139004497941) (lf 83570936971275) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390243469) (lf 981870489130188828) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 1026932872743518284) (lf 7449731143) (lf 7449731143)) (node (lf 61030076833839) (lf 855785095008075808) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 88520954929289) (lf 9060614196) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107859607) (lf 125351842578472) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 666607516205088776) (lf 48934106488855) (lf 48934106488855)) (node (lf 3482023) (lf 108863999754308) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1237127) (lf 3227973) (lf 1237127) (lf 1237127)) (node (lf 8191210140627843104918) (lf 1053968763756265483) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55530505183301) (lf 1026920777309929524) (lf 55530505183301) (lf 55530505183301)) (node (lf 105785658223678075989245982) (lf 7305586270103599759372) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 1433739) (lf 3457393) (lf 1433739) (lf 1433739)) (node (lf 1035927981061849222) (lf 8043744270026546003992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 1035927977907241014) (lf 1663051) (lf 1663051)) (node (lf 1108016365720617126) (lf 7674593214670058078230) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 954848893111279762) (lf 85771236081692) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7449600047) (lf 1026915279751708712) (lf 7449600047) (lf 7449600047)) (node (lf 7583965261) (lf 1035944470581657684) (lf 7583965261) (lf 7583965261)) (node (lf 62129856716849) (lf 828753601907441700) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6789122479188201341064) (lf 100064618807350) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416639129) (lf 1053936877918650412) (lf 12416639129) (lf 12416639129)) (node (lf 118211661586583) (lf 6493974564656153624584) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162383) (lf 7674737351848366751806) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286739) (lf 3244315) (lf 286739) (lf 286739)) (node (lf 120409073868947) (lf 981894678989979720) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 8043681230626878980140) (lf 1564735) (lf 1564735)) (node (lf 8120901717) (lf 7969741112153366380552) (lf 8120901717) (lf 8120901717))) (node (node (lf 1138699) (lf 3211601) (lf 1138699) (lf 1138699)) (node (lf 3422871587) (lf 702645112806801432) (lf 3422871587) (lf 3422871587)) (node (lf 113812943986883) (lf 1053954470104891444) (lf 113812943986883) (lf 113812943986883)) (node (lf 7181475939) (lf 7305586274501646270484) (lf 7181475939) (lf 7181475939))) (node (node (lf 9731940489) (lf 3441023) (lf 9731940489) (lf 9731940489)) (node (lf 90068884532267569981440010) (lf 85765396955164) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634004080183119200394) (lf 102262635364410) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8120770601) (lf 8781650060673777647638) (lf 8120770601) (lf 8120770601))) (node (node (lf 100615985504407) (lf 94567060111404) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879686289) (lf 1026922976333217832) (lf 11879686289) (lf 11879686289)) (node (lf 6107586579) (lf 1035947769116541018) (lf 6107586579) (lf 6107586579)) (node (lf 8121147447) (lf 999900283486847014) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1335443) (lf 3309863) (lf 1335443) (lf 1335443)) (node (lf 86322065875085) (lf 1035944469373550603) (lf 86322065875085) (lf 86322065875085)) (node (lf 860289795624386718) (lf 954857687056285740) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 119311240331416) (lf 7305766411889671651336) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 95118293082253) (lf 3359067) (lf 95118293082253) (lf 95118293082253)) (node (lf 55528894341157) (lf 900803493190074392) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964805) (lf 119854284357684) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 8191102047635353419796) (lf 1876069) (lf 1876069))) (node (node (lf 10134659219) (lf 83571943833624) (lf 10134659219) (lf 10134659219)) (node (lf 26941055131685) (lf 85769960456220) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362968260748) (lf 8634112164368642523208) (lf 114362968260748) (lf 114362968260748)) (node (lf 130857656139946) (lf 8191093047033168429088) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 48930482233367) (lf 94567060717612) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638307680279) (lf 116556286296104) (lf 34638307680279) (lf 34638307680279)) (node (lf 1531272257522515988) (lf 126452293828710) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1720444884026638398) (lf 936849889374634032) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 10000343173) (lf 3408183) (lf 10000343173) (lf 10000343173)) (node (lf 6375596055) (lf 1035947770123173978) (lf 6375596055) (lf 6375596055)) (node (lf 6644342851) (lf 1026915281496997932) (lf 6644342851) (lf 6644342851)) (node (lf 999919527894007962) (lf 6124985642184786214924) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 385035) (lf 3309929) (lf 385035) (lf 385035)) (node (lf 56628540137507) (lf 900803496411463704) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436416009) (lf 8456634420) (lf 5436416009) (lf 5436416009)) (node (lf 61029808136231) (lf 7969930269934786052116) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 46732801122309) (lf 85771235524636) (lf 46732801122309) (lf 46732801122309)) (node (lf 95119165653132) (lf 1026906485403975708) (lf 95119165653132) (lf 95119165653132)) (node (lf 14966989007) (lf 1053954471044661324) (lf 14966989007) (lf 14966989007)) (node (lf 110621361578709332299202606) (lf 999900283084193824) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 119307280507017) (lf 9329115188) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015642841239) (lf 126451354222632) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215151126) (lf 8191020976244990836744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 936857586492899398) (lf 3178761) (lf 3178761)))) (node (node (node (lf 22541129293829) (lf 3211591) (lf 22541129293829) (lf 22541129293829)) (node (lf 2214830097) (lf 126452897874022) (lf 2214830097) (lf 2214830097)) (node (lf 55531042021381) (lf 954865381221548084) (lf 55531042021381) (lf 55531042021381)) (node (lf 1004422578034032798) (lf 8781343810401557757964) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1695879) (lf 3424627) (lf 1695879) (lf 1695879)) (node (lf 22542605918217) (lf 963853891194765336) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829174300739) (lf 100064014762038) (lf 58829174300739) (lf 58829174300739)) (node (lf 6913040457) (lf 7305703369191469744150) (lf 6913040457) (lf 6913040457))) (node (node (lf 1237015) (lf 100064618266664) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 94566456066088) (lf 16040468655) (lf 16040468655)) (node (lf 114912858317001) (lf 8412697199984778100822) (lf 114912858317001) (lf 114912858317001)) (node (lf 974931) (lf 7453277329477995986980) (lf 974931) (lf 974931))) (node (node (lf 7969822190145161576584) (lf 900822189384204346) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959775259) (lf 7527091331768779194412) (lf 3959775259) (lf 3959775259)) (node (lf 135804116066455) (lf 7674566185375712411656) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293455) (lf 972886377069330500) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 1106053) (lf 1106053)) (node (lf 8043618171440365453450) (lf 109960223391816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 69823216672799) (lf 900814491930394668) (lf 69823216672799) (lf 69823216672799)) (node (lf 5973286937) (lf 792708305771692040) (lf 5973286937) (lf 5973286937))) (node (node (lf 614411) (lf 3342673) (lf 614411) (lf 614411)) (node (lf 12013838499) (lf 963853888912687128) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 981901273039798324) (lf 127007486189767) (lf 127007486189767)) (node (lf 6913024035) (lf 828747003763834900) (lf 6913024035) (lf 6913024035))) (node (node (lf 10805715081) (lf 83571943604235) (lf 10805715081) (lf 10805715081)) (node (lf 129204227498147) (lf 85769423487004) (lf 129204227498147) (lf 129204227498147)) (node (lf 1679437) (lf 8412670170690432434248) (lf 1679437) (lf 1679437)) (node (lf 61030076801099) (lf 828753601236353050) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 118209782145171) (lf 981879282806915083) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959857203) (lf 963880277192015912) (lf 3959857203) (lf 3959857203)) (node (lf 14295916691) (lf 119855224127578) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 7674737338654227218470) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1089541) (lf 3244331) (lf 1089541) (lf 1089541)) (node (lf 87971467575436) (lf 116557561659476) (lf 87971467575436) (lf 87971467575436)) (node (lf 12819243169) (lf 8634040091381441675308) (lf 12819243169) (lf 12819243169)) (node (lf 1558297154224275530) (lf 936823494653018120) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 112710479093893) (lf 3490139) (lf 112710479093893) (lf 112710479093893)) (node (lf 125905692565637) (lf 83570400329752) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436416071) (lf 1053967664244621364) (lf 5436416071) (lf 5436416071)) (node (lf 15369781412) (lf 101165002424340) (lf 15369781412) (lf 15369781412))) (node (node (lf 10403111059) (lf 954846692946640920) (lf 10403111059) (lf 10403111059)) (node (lf 24741897609229) (lf 7527172387765978988572) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 1053952271484534856) (lf 5436465227) (lf 5436465227)) (node (lf 1957999) (lf 7674593220167616217120) (lf 1957999) (lf 1957999))) (node (node (lf 48929945329673) (lf 102263641554996) (lf 48929945329673) (lf 48929945329673)) (node (lf 11437512784544503578662) (lf 117656200593448) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14497259730) (lf 8456700016) (lf 14497259730) (lf 14497259730)) (node (lf 3219847) (lf 936845484885573680) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3244351) (lf 11074183301) (lf 11074183301)) (node (lf 12819112095) (lf 119855828107354) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 1035922480751755308) (lf 13624729795) (lf 13624729795)) (node (lf 6376087583) (lf 7010429357724455305228) (lf 6376087583) (lf 6376087583))) (node (node (lf 647215) (lf 3441003) (lf 647215) (lf 647215)) (node (lf 88859811120682653817520134) (lf 918817894384107544) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502125705) (lf 918834387595395126) (lf 119310502125705) (lf 119310502125705)) (node (lf 135805726941383) (lf 7969714098252183502870) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 117108257235091) (lf 900805696441352220) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 85769960947740) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 8634040113371674230868) (lf 16040714443) (lf 16040714443)) (node (lf 131407344877774) (lf 936836688792551456) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 119307817394325) (lf 900819990092513334) (lf 119307817394325) (lf 119307817394325)) (node (lf 135802505322647) (lf 128650914381864) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610110881991) (lf 7305586267904576503816) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293449) (lf 936859785516154954) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79790579942186610048679940) (lf 3342663) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10805829789) (lf 126452293746699) (lf 10805829789) (lf 10805829789)) (node (lf 97926681115941660810297348) (lf 102262634922036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1004422578034032798) (lf 828753600296828940) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 7600842271574581133446) (lf 3375481) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 2751782921) (lf 981868289704280088) (lf 2751782921) (lf 2751782921)) (node (lf 99740291233317385788735498) (lf 900822188109135930) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584145449) (lf 972878684648833046) (lf 7584145449) (lf 7584145449))) (node (node (lf 47830836387863) (lf 109960223064104) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226791) (lf 116553870114856) (lf 12819226791) (lf 12819226791)) (node (lf 941365585509941392) (lf 1026938370838528086) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1666396739890462770) (lf 8191291207615796346916) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 50031738740763) (lf 963872584167505978) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911211163) (lf 819749698234925100) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076770979996205891734) (lf 6493992579054663139336) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227925) (lf 999913472794427460) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 286725) (lf 3227927) (lf 7969930299621600002122) (lf 286725)) (node (lf 102815008792731) (lf 102263641997370) (lf 102815008792731) (lf 102815008792731)) (node (lf 855786745484361882) (lf 8633913990591875072044) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526426882133) (lf 6494001586253917896712) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 110511187370117) (lf 3342667) (lf 110511187370117) (lf 110511187370117)) (node (lf 10805780625) (lf 9060679792) (lf 10805780625) (lf 10805780625)) (node (lf 56630687883331) (lf 1026930672914726964) (lf 56630687883331) (lf 56630687883331)) (node (lf 193520355442768) (lf 7305766414088694906892) (lf 193520355442768) (lf 193520355442768))) (node (node (lf 5435957261) (lf 3539321) (lf 5435957261) (lf 5435957261)) (node (lf 1400875) (lf 1026904286380720152) (lf 1400875) (lf 1400875)) (node (lf 129206375243971) (lf 1026922977138868282) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584129065) (lf 8781505945485701529622) (lf 7584129065) (lf 7584129065))) (node (node (lf 84022336846697872777953286) (lf 126453166161960) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695672361) (lf 7516618792) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839167571) (lf 117655798153302) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 7453277330577507614758) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1138823) (lf 3178789) (lf 1138823) (lf 1138823)) (node (lf 2214830107) (lf 1035940073810214988) (lf 2214830107) (lf 2214830107)) (node (lf 12819325111) (lf 918828890037256236) (lf 12819325111) (lf 12819325111)) (node (lf 119311441666201) (lf 855785093397463048) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 1155085) (lf 3359063) (lf 1155085) (lf 1155085)) (node (lf 12013887651) (lf 83570937102360) (lf 12013887651) (lf 12013887651)) (node (lf 7896134315035445444742) (lf 116556688949300) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15369789635) (lf 7969714097152671875092) (lf 15369789635) (lf 15369789635))) (node (node (lf 14027202705) (lf 112159246352395) (lf 14027202705) (lf 14027202705)) (node (lf 129205167022243) (lf 8633850931400998748188) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495239061920104516) (lf 963880279473832008) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1630363545428901930) (lf 972862187813503002) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7896026205551489900678) (lf 94565516541959) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12550824099) (lf 1026932871938015272) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 1053967665184194660) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 8191327237512327004198) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1409392645) (lf 3244337) (lf 1409392645) (lf 1409392645)) (node (lf 2214846487) (lf 1035945568885194763) (lf 2214846487) (lf 2214846487)) (node (lf 1515681) (lf 8634058105779951190060) (lf 1515681) (lf 1515681)) (node (lf 122610245066907) (lf 7969930263337716285448) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 7527046280383705464964) (lf 3440993) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 125355869642884) (lf 837753101628162072) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852101) (lf 126451354222644) (lf 48933703852101) (lf 48933703852101)) (node (lf 6913024071) (lf 891794094777991188) (lf 6913024071) (lf 6913024071))) (node (node (lf 7748434236364146507923) (lf 1053925884748972056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318390292645) (lf 8043744272225569259548) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 109959619477576) (lf 6375989323) (lf 6375989323)) (node (lf 69826572574799) (lf 7305676353091263610912) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 84122774184073) (lf 119855827861556) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957911) (lf 119854821228584) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 6124985639985762959368) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 8191327243009885143088) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 3457347) (lf 319495) (lf 319495)) (node (lf 12819095703) (lf 125351842578443) (lf 12819095703) (lf 12819095703)) (node (lf 1017928978064261315) (lf 94566456623148) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 69825364451415) (lf 7969660049559096819724) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1433745) (lf 3285391) (lf 1433745) (lf 1433745)) (node (lf 127005875364007) (lf 954846691403137048) (lf 127005875364007) (lf 127005875364007)) (node (lf 118760746303624) (lf 1026920778652483638) (lf 118760746303624) (lf 118760746303624)) (node (lf 1108016365720846502) (lf 7010510428015306260502) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 117108525670533) (lf 85770967580700) (lf 117108525670533) (lf 117108525670533)) (node (lf 7449468971) (lf 954857684640038952) (lf 7449468971) (lf 7449468971)) (node (lf 5436465225) (lf 1026937271326900308) (lf 5436465225) (lf 5436465225)) (node (lf 1076488969238724782) (lf 8191246169420499304480) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 119307817394313) (lf 1035927978913873974) (lf 119307817394313) (lf 119307817394313)) (node (lf 9076626847213796245654) (lf 954857684640104492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 7674539163777948139528) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260685) (lf 1071978769453793374) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 155659) (lf 3490073) (lf 8781650092559614853200) (lf 155659)) (node (lf 120409073885339) (lf 102263642112058) (lf 120409073885339) (lf 120409073885339)) (node (lf 434221) (lf 7527172396562072010796) (lf 434221) (lf 434221)) (node (lf 5973401625) (lf 7305658325498614562824) (lf 5973401625) (lf 5973401625))) (node (node (lf 900799099506311300) (lf 3457357) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 2885984291) (lf 8456699915) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821732469624815622) (lf 109959619084340) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 193519952724000) (lf 8191327223218675843084) (lf 193519952724000) (lf 193519952724000))) (node (node (lf 3288604689) (lf 3359103) (lf 3288604689) (lf 3288604689)) (node (lf 90067113590792198824411146) (lf 83570937692184) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314800843) (lf 1035930176930496570) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121098313) (lf 8191246163922941165590) (lf 8121098313) (lf 8121098313))) (node (node (lf 84023517546408279781031942) (lf 9060679720) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11216124826914795094032) (lf 1035927976698888232) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107619411) (lf 1026940569861783642) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 909828290939273254) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1204363) (lf 3211559) (lf 1204363) (lf 1204363)) (node (lf 10477894764999764770828) (lf 981901276059746388) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819292319) (lf 8412670155297269645356) (lf 12819292319) (lf 12819292319)) (node (lf 119311374647448) (lf 972878683709308936) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 81000834017453136196747268) (lf 3178841) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 29140078370853) (lf 8412490000317058220056) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489704943750) (lf 117655797940276) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504007331) (lf 6494001592850987663380) (lf 15504007331) (lf 15504007331))) (node (node (lf 1812111379) (lf 9060679691) (lf 1812111379) (lf 1812111379)) (node (lf 8633913990596238000266) (lf 1035913683047710748) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724082829) (lf 8486529204579442917448) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411765419) (lf 6493992592248802672672) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 13745439023113) (lf 94566053412875) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557072917) (lf 1026937269984591912) (lf 3557072917) (lf 3557072917)) (node (lf 46734814781461) (lf 1053968764158951526) (lf 46734814781461) (lf 46734814781461)) (node (lf 1720444884563640414) (lf 7453376411968333201450) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 4630683653) (lf 3473717) (lf 4630683653) (lf 4630683653)) (node (lf 4228112411) (lf 117655797940235) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 8634103141776224976940) (lf 4765294659) (lf 4765294659)) (node (lf 122060489244826) (lf 5682263784414951669772) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 385041) (lf 3391845) (lf 385041) (lf 385041)) (node (lf 30239724216359) (lf 7896107267041817853976) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166948361) (lf 128650914381876) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029808365639) (lf 8191246162823429537812) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 46731190542357) (lf 83572212826136) (lf 46731190542357) (lf 46731190542357)) (node (lf 792728653582860428) (lf 8486529180390187106332) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 1026932873280389196) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324303) (lf 101165807730720) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 101715631349911) (lf 9329049652) (lf 101715631349911) (lf 101715631349911)) (node (lf 135802102669479) (lf 125352379449384) (lf 135802102669479) (lf 135802102669479)) (node (lf 47834326425623) (lf 7305577260705321746440) (lf 47834326425623) (lf 47834326425623)) (node (lf 3514795) (lf 114361557975108) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1368199) (lf 3260741) (lf 1368199) (lf 1368199)) (node (lf 1318945) (lf 1053968765970890854) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 100063074762804) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610245099727) (lf 6272586616372495335436) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1695883) (lf 3482023) (lf 1695883) (lf 1695883)) (node (lf 1035927981531652230) (lf 8412679151501408124952) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 50033081294923) (lf 1053942376416755766) (lf 50033081294923) (lf 50033081294923)) (node (lf 9076870067985174806694) (lf 7969741119849947774998) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 954846693886673028) (lf 85770967695388) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11879702699) (lf 1035922479140667432) (lf 11879702699) (lf 11879702699)) (node (lf 7583965257) (lf 1053958869091172436) (lf 7583965257) (lf 7583965257)) (node (lf 7583965233) (lf 7305658340891777351716) (lf 7583965233) (lf 7583965233))) (node (node (lf 7969714099905612644488) (lf 100063611633675) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12416630936) (lf 94565516607532) (lf 12416630936) (lf 12416630936)) (node (lf 135804653068487) (lf 828750301493461000) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211535) (lf 8781587032269226901566) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548883) (lf 3277083) (lf 548883) (lf 548883)) (node (lf 6862900449933387776138) (lf 1026930675263766600) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576148527) (lf 8633977040986658373676) (lf 34638576148527) (lf 34638576148527)) (node (lf 5973385241) (lf 8191102041038283653128) (lf 5973385241) (lf 5973385241))) (node (node (lf 106507) (lf 3244369) (lf 106507) (lf 106507)) (node (lf 6644097059) (lf 837753097467265048) (lf 6644097059) (lf 6644097059)) (node (lf 118210990497987) (lf 112157702848564) (lf 118210990497987) (lf 118210990497987)) (node (lf 6778806339) (lf 7969669061156398088212) (lf 6778806339) (lf 6778806339))) (node (node (lf 10805715085) (lf 3473791) (lf 10805715085) (lf 10805715085)) (node (lf 102816082665643) (lf 837755296490520604) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058124478226456714) (lf 8043699260418551283784) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13282160192310947151912) (lf 828750302701420570) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 118208171548823) (lf 837764098019508268) (lf 118208171548823) (lf 118208171548823)) (node (lf 97318457409680) (lf 1035930175722176552) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430150867) (lf 1053962167626055770) (lf 14430150867) (lf 14430150867)) (node (lf 8523800679) (lf 1071957877524906022) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1597587) (lf 3326247) (lf 1597587) (lf 1597587)) (node (lf 88521223348365) (lf 116557293158484) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819308721) (lf 954857687458938924) (lf 12819308721) (lf 12819308721)) (node (lf 1794139) (lf 7674701293364533772296) (lf 1794139) (lf 1794139))) (node (node (lf 112710479126669) (lf 3391835) (lf 112710479126669) (lf 112710479126669)) (node (lf 88253503491431971867082756) (lf 963853888912785432) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4899528773) (lf 119854821228596) (lf 4899528773) (lf 4899528773)) (node (lf 6778560549) (lf 828759098391920660) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403094675) (lf 819738704125280280) (lf 10403094675) (lf 10403094675)) (node (lf 3288703019) (lf 8412553052910864777244) (lf 3288703019) (lf 3288703019)) (node (lf 13758972044) (lf 1035937872975020104) (lf 13758972044) (lf 13758972044)) (node (lf 130857655943338) (lf 6494001599448057430048) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 48929945346057) (lf 94566456066059) (lf 48929945346057) (lf 48929945346057)) (node (lf 30239992635415) (lf 1026938369496236072) (lf 30239992635415) (lf 30239992635415)) (node (lf 1531270608053633044) (lf 126452293894246) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162371) (lf 999900284157935664) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3522871) (lf 11074084997) (lf 11074084997)) (node (lf 6375858207) (lf 1035947767908483083) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 8634112148975479734316) (lf 5033746499) (lf 5033746499)) (node (lf 1826911) (lf 6272559594774731063308) (lf 1826911) (lf 1826911))) (node (node (lf 647179) (lf 3342697) (lf 647179) (lf 647179)) (node (lf 56628540203047) (lf 900803496814116888) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286921) (lf 8456699956) (lf 5973286921) (lf 5973286921)) (node (lf 131407143526599) (lf 8191327227616722354196) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 83417800140907063963435012) (lf 819740903148535836) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 96768634421388) (lf 1035913683719208988) (lf 96768634421388) (lf 96768634421388)) (node (lf 16040730831) (lf 112158240014412) (lf 16040730831) (lf 16040730831)) (node (lf 110621361574202983892762670) (lf 1071957877122252832) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 119309428007063) (lf 9060728884) (lf 119309428007063) (lf 119309428007063)) (node (lf 100617327796375) (lf 126451891093544) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215052822) (lf 6493929528659879837704) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211529) (lf 972886383511928902) (lf 3211529) (lf 3211529)))) (node (node (node (lf 22541666164741) (lf 3227975) (lf 22541666164741) (lf 22541666164741)) (node (lf 2214797329) (lf 126451891093515) (lf 2214797329) (lf 2214797329)) (node (lf 97926681115943860034904130) (lf 1026922976333217844) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 122610177982622) (lf 828750301761896460) (lf 122610177982622) (lf 122610177982622))) (node (node (lf 1433759) (lf 3473779) (lf 1433759) (lf 1433759)) (node (lf 2751782949) (lf 963853891597418520) (lf 2751782949) (lf 2751782949)) (node (lf 99739700883462732043010058) (lf 100064014827574) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 6913040425) (lf 101165136642070) (lf 6913040425) (lf 6913040425))) (node (node (lf 30238247673875) (lf 100059182333963) (lf 30238247673875) (lf 30238247673875)) (node (lf 11745452199) (lf 102258474123304) (lf 11745452199) (lf 11745452199)) (node (lf 114912724066449) (lf 981902374027870294) (lf 114912724066449) (lf 114912724066449)) (node (lf 811091) (lf 891802890871013412) (lf 811091) (lf 811091))) (node (node (lf 7969822190145161560200) (lf 954865384644313146) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34638576050203) (lf 8043600165833586163756) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798002144061571270) (lf 7969714090555602108424) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326223) (lf 999907975236206660) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138821) (lf 3178785) (lf 1138821) (lf 1138821)) (node (lf 8043618172539877081226) (lf 109960223457352) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11732412989545260630046) (lf 7822338316140471222316) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8120901657) (lf 7305703361494888349704) (lf 8120901657) (lf 8120901657))) (node (node (lf 1155211) (lf 3375445) (lf 1155211) (lf 1155211)) (node (lf 15235063971) (lf 981868287690604568) (lf 15235063971) (lf 15235063971)) (node (lf 127008023060679) (lf 1026937269984591924) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181459523) (lf 6125039689778361270292) (lf 7181459523) (lf 7181459523))) (node (node (lf 11879456905) (lf 85771235328007) (lf 11879456905) (lf 11879456905)) (node (lf 129205167038635) (lf 85769960357916) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921925) (lf 8634031099575349706824) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076604459) (lf 8191102050933888303130) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 118209782210711) (lf 1035922479140667403) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959873587) (lf 1026930672914726952) (lf 3959873587) (lf 3959873587)) (node (lf 14698602707) (lf 1035953266137808996) (lf 14698602707) (lf 14698602707)) (node (lf 7986798647) (lf 7969885243834116915238) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 872488965) (lf 3260715) (lf 872488965) (lf 872488965)) (node (lf 86321998758028) (lf 116557293273172) (lf 86321998758028) (lf 86321998758028)) (node (lf 1564849) (lf 963864886311043116) (lf 1564849) (lf 1564849)) (node (lf 1558297154224275482) (lf 972852292208853000) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 112711552835717) (lf 3277151) (lf 112711552835717) (lf 112711552835717)) (node (lf 94569074278532) (lf 83570937200664) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453641) (lf 125351842578484) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369781412) (lf 891813891221798932) (lf 15369781412) (lf 15369781412))) (node (node (lf 12013723795) (lf 963853892201398296) (lf 12013723795) (lf 12013723795)) (node (lf 3020251149) (lf 900805695434719260) (lf 3020251149) (lf 3020251149)) (node (lf 5436465223) (lf 1053952272021405768) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929895) (lf 7969741125347505913888) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 48930482233353) (lf 102263909990452) (lf 48930482233353) (lf 48930482233353)) (node (lf 11437512784544503578646) (lf 1026940568519524392) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 118761551708308) (lf 5460866824533992112136) (lf 118761551708308) (lf 118761551708308)) (node (lf 3227907) (lf 7453376415266868084784) (lf 3227907) (lf 3227907)))) (node (node (node (lf 738671712145571973) (lf 3277119) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 14966595743) (lf 119854821228555) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 1053936878321745964) (lf 14161600707) (lf 14161600707)) (node (lf 8523604055) (lf 666609715228344332) (lf 8523604055) (lf 8523604055))) (node (node (lf 81605370723245044590002182) (lf 3457387) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 88859811120685952419553286) (lf 918817894920978456) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119311039013001) (lf 8412679167994082541622) (lf 119311039013001) (lf 119311039013001)) (node (lf 135805726941351) (lf 8191075027137100775446) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 117108525670547) (lf 954848891969896476) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 85770363666460) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 963886876006727764) (lf 14966972615) (lf 14966972615)) (node (lf 131407344877742) (lf 972865486348386336) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 101715094446217) (lf 954863185621057590) (lf 101715094446217) (lf 101715094446217)) (node (lf 135801968320663) (lf 8053981224) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653084887) (lf 7674521149379438624776) (lf 135804653084887) (lf 135804653084887)) (node (lf 3326217) (lf 999910180299456586) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760533807327459983364) (lf 3162443) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10805829785) (lf 126453166358630) (lf 10805829785) (lf 10805829785)) (node (lf 97926681115943860034904068) (lf 102263037575220) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6376071249) (lf 7305676342096147333132) (lf 6376071249) (lf 6376071249))) (node (node (lf 1187857) (lf 3408249) (lf 1187857) (lf 1187857)) (node (lf 26940786647049) (lf 981868290106933272) (lf 26940786647049) (lf 26940786647049)) (node (lf 113813212455107) (lf 8412670162993851039802) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121016393) (lf 999900282413105174) (lf 8121016393) (lf 8121016393))) (node (node (lf 47832447000599) (lf 116557292929064) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452263) (lf 119852807651368) (lf 16040452263) (lf 16040452263)) (node (lf 114912791199888) (lf 1026938371241181270) (lf 114912791199888) (lf 114912791199888)) (node (lf 2023651) (lf 8191327236412815376420) (lf 2023651) (lf 2023651))) (node (node (lf 85231410240267290920763402) (lf 981886982408585274) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155454634) (lf 819749698637578284) (lf 104466155454634) (lf 104466155454634)) (node (lf 9076798002144061472918) (lf 828752500516749320) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3277077) (lf 999917870841004100) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 548869) (lf 3277079) (lf 8191291228506517274698) (lf 548869)) (node (lf 120407194837147) (lf 102263642062906) (lf 120407194837147) (lf 120407194837147)) (node (lf 483381) (lf 837764096207568940) (lf 483381) (lf 483381)) (node (lf 48934106603545) (lf 828753600028393480) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 110511187435657) (lf 3375437) (lf 110511187435657) (lf 110511187435657)) (node (lf 725166411895472272) (lf 8053981195) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 56630687948871) (lf 1053952271081603124) (lf 56630687948871) (lf 56630687948871)) (node (lf 193520355442720) (lf 891789696731480076) (lf 193520355442720) (lf 193520355442720))) (node (node (lf 2214731785) (lf 3187075) (lf 2214731785) (lf 2214731785)) (node (lf 58826892337187) (lf 1035911484695953432) (lf 58826892337187) (lf 58826892337187)) (node (lf 129207314784459) (lf 1026922977675739194) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121000009) (lf 891795194289618966) (lf 8121000009) (lf 8121000009))) (node (node (lf 84023517438318590189256710) (lf 7516520455) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11215841098488869093392) (lf 8053489704) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107603027) (lf 117656200872022) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 855785095410728998) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1204359) (lf 3195173) (lf 1204359) (lf 1204359)) (node (lf 15944730714125) (lf 112159246647372) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325103) (lf 918828890439909420) (lf 12819325103) (lf 12819325103)) (node (lf 119311307448473) (lf 101164197117960) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 80999653353768227677749252) (lf 3408215) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15235113123) (lf 7527046284777389129752) (lf 15235113123) (lf 15235113123)) (node (lf 8486430125394151096454) (lf 981902372551442484) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369789603) (lf 8191075026037589147668) (lf 15369789603) (lf 15369789603))) (node (node (lf 7674638256168252833928) (lf 117656804573195) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 6862972516324592599178) (lf 774704905868115996) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495239061920104460) (lf 963880279876485192) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1630361895557480490) (lf 7674737332057157451802) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7896026205551422750854) (lf 94567060602924) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550824083) (lf 1035940071326973992) (lf 12550824083) (lf 12550824083)) (node (lf 8043744303020015894674) (lf 125352379547748) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 135805122822326) (lf 8781650069469870669862) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 2483134469) (lf 3309873) (lf 2483134469) (lf 2483134469)) (node (lf 4228128799) (lf 1053959969609433174) (lf 4228128799) (lf 4228128799)) (node (lf 1450145) (lf 981879284283686956) (lf 1450145) (lf 1450145)) (node (lf 122610245001371) (lf 8191327221019652587528) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 7527046286980976582794) (lf 3490145) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1368103) (lf 837753102030815256) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 126451891093556) (lf 5436416069) (lf 5436416069)) (node (lf 7449927751) (lf 999880487445495828) (lf 7449927751) (lf 7449927751))) (node (node (lf 1220629) (lf 83571944325144) (lf 1220629) (lf 1220629)) (node (lf 97318390292621) (lf 8412679153700431380508) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 954875279242330188) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574767) (lf 828759099197227040) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 101715094462613) (lf 126452897726516) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091751) (lf 1035953265466703912) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775721031) (lf 6493920521460625080328) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326211) (lf 972881985465417790) (lf 3326211) (lf 3326211)))) (node (node (node (lf 581639) (lf 3178821) (lf 581639) (lf 581639)) (node (lf 14966579351) (lf 125353654616164) (lf 14966579351) (lf 14966579351)) (node (lf 46734143692867) (lf 94566456688684) (lf 46734143692867) (lf 46734143692867)) (node (lf 69825364451407) (lf 8191020978444014092300) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1695889) (lf 3309935) (lf 1695889) (lf 1695889)) (node (lf 819750800901554310) (lf 954846691940007960) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 972891882211819656) (lf 1026920779055136822) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1071983720075411622) (lf 7305658333195195957270) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 702645114753925252) (lf 85770967646236) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4228243495) (lf 963864884028997672) (lf 4228243495) (lf 4228243495)) (node (lf 5436448841) (lf 1026937271729553492) (lf 5436448841) (lf 5436448841)) (node (lf 7584211025) (lf 8191327234213792120864) (lf 7584211025) (lf 7584211025))) (node (node (lf 119309428072601) (lf 1053942377423388726) (lf 119309428072601) (lf 119309428072601)) (node (lf 9076653869361651826838) (lf 1026915279751774252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631495) (lf 6051252706886319079432) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293453) (lf 891817184522174526) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286731) (lf 3162395) (lf 286731) (lf 286731)) (node (lf 102815008776339) (lf 954873077803057159) (lf 102815008776339) (lf 102815008776339)) (node (lf 434205) (lf 7822320301741961707564) (lf 434205) (lf 434205)) (node (lf 66526426882073) (lf 7453232278088559411208) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 900803497552822404) (lf 3490125) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3422855203) (lf 9329164408) (lf 3422855203) (lf 3422855203)) (node (lf 98531217821735768226848774) (lf 954875276826345524) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859683) (lf 6493929535256949604372) (lf 1859683) (lf 1859683))) (node (node (lf 5436088337) (lf 3383707) (lf 5436088337) (lf 5436088337)) (node (lf 90068884478223274941366282) (lf 83571340410904) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314768067) (lf 1035930177333149754) (lf 129207314768067) (lf 129207314768067)) (node (lf 8121098281) (lf 8781587010278994346006) (lf 8121098281) (lf 8121098281))) (node (node (lf 100615582834835) (lf 9329115176) (lf 100615582834835) (lf 100615582834835)) (node (lf 11216124826914660876304) (lf 100063074762792) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5839151171) (lf 1026940570264436826) (lf 5839151171) (lf 5839151171)) (node (lf 8121147495) (lf 936849888703545382) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1335435) (lf 3227943) (lf 1335435) (lf 1335435)) (node (lf 88521223397525) (lf 1026937272333533268) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911309487) (lf 8634031084182186917932) (lf 105015911309487) (lf 105015911309487)) (node (lf 977398781112287384) (lf 999900281473581064) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 86321394720901) (lf 3277145) (lf 86321394720901) (lf 86321394720901)) (node (lf 55528357437477) (lf 8633850929201975492632) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 117656200593460) (lf 1646665) (lf 1646665)) (node (lf 15772442819) (lf 828753600833699860) (lf 15772442819) (lf 15772442819))) (node (node (lf 1812127763) (lf 702645113813434392) (lf 1812127763) (lf 1812127763)) (node (lf 8633913991695749628042) (lf 1053928081825628188) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13960323274) (lf 1026930673720262728) (lf 13960323274) (lf 13960323274)) (node (lf 129207851638955) (lf 828752502127362080) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 48929945346069) (lf 94567329103916) (lf 48929945346069) (lf 48929945346069)) (node (lf 1387137825643986964) (lf 1035944469373550632) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48933972254741) (lf 1053968764695822438) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884563640382) (lf 7674737340853250474026) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 4630814725) (lf 3522869) (lf 4630814725) (lf 4630814725)) (node (lf 6375596059) (lf 117656804900950) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 1026915280557473836) (lf 5033730115) (lf 5033730115)) (node (lf 122060489179290) (lf 5903624713299868942348) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 647185) (lf 3424613) (lf 647185) (lf 647185)) (node (lf 56628003282983) (lf 8633977029991542095896) (lf 56628003282983) (lf 56628003282983)) (node (lf 4899512329) (lf 128651317035060) (lf 4899512329) (lf 4899512329)) (node (lf 56631493189671) (lf 7674755343157132083220) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 46732801155093) (lf 83571944439832) (lf 46732801155093) (lf 46732801155093)) (node (lf 96768634470564) (lf 1026906484464451612) (lf 96768634470564) (lf 96768634470564)) (node (lf 14027448523) (lf 1026932873683042380) (lf 14027448523) (lf 14027448523)) (node (lf 69826438324271) (lf 891813892027105312) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 119307817394327) (lf 9060679732) (lf 119307817394327) (lf 119307817394327)) (node (lf 135802102669463) (lf 125352782102568) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641372183) (lf 7674512142180183867400) (lf 52232641372183) (lf 52232641372183)) (node (lf 3547567) (lf 118759604551748) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3342661) (lf 1630343) (lf 1630343)) (node (lf 2214846489) (lf 126451354222603) (lf 2214846489) (lf 2214846489)) (node (lf 55531042086981) (lf 100063611633716) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610245099679) (lf 828747003226963980) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1302663) (lf 3359091) (lf 1302663) (lf 1302663)) (node (lf 8486322024707295297670) (lf 8486466127796380549144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829174317131) (lf 1053942376819408950) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584145509) (lf 8191102048734865047574) (lf 7584145509) (lf 7584145509))) (node (node (lf 954848892909928580) (lf 9060122664) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11879702695) (lf 94565516541992) (lf 11879702695) (lf 11879702695)) (node (lf 5436416017) (lf 116556286525524) (lf 5436416017) (lf 5436416017)) (node (lf 1657386792661942320) (lf 828759099465662500) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7969822190145161576596) (lf 100064618856502) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1531963) (lf 94566053478444) (lf 1531963) (lf 1531963)) (node (lf 122609976533143) (lf 720650711733633032) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244303) (lf 8191327250706466537534) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548899) (lf 3293467) (lf 548899) (lf 548899)) (node (lf 8043492070650799079562) (lf 1035937874518523976) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216705591) (lf 900814490990870572) (lf 69823216705591) (lf 69823216705591)) (node (lf 66526426865689) (lf 8781397851398063046664) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 221195) (lf 3260753) (lf 221195) (lf 221195)) (node (lf 11208532131) (lf 900803493189976088) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 112158239719476) (lf 127007083520195) (lf 127007083520195)) (node (lf 6778806307) (lf 8191029990041315360788) (lf 6778806307) (lf 6778806307))) (node (node (lf 11879456909) (lf 3506559) (lf 11879456909) (lf 11879456909)) (node (lf 129204361732267) (lf 1026906483658653724) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058123378647646346) (lf 918844283200045128) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13282196221107966115880) (lf 7305631313796454940698) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 118209782161559) (lf 963864887317676076) (lf 118209782161559) (lf 118209782161559)) (node (lf 1466419) (lf 102262098051112) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 119854821408858) (lf 14698586323) (lf 14698586323)) (node (lf 8523800663) (lf 891803990382641190) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597603) (lf 3162411) (lf 1597603) (lf 1597603)) (node (lf 720662262378037388) (lf 116557293224020) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819308705) (lf 8043744281021662281772) (lf 12819308705) (lf 12819308705)) (node (lf 52232909840411) (lf 7969849198544423469064) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 112711552868493) (lf 3440987) (lf 112711552868493) (lf 112711552868493)) (node (lf 88255274378863047984037892) (lf 1026904284635496472) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 119855223881780) (lf 40136939708425) (lf 40136939708425)) (node (lf 1603336999258325028) (lf 7969786154746709934100) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 12013707411) (lf 837753102634795032) (lf 12013707411) (lf 12013707411)) (node (lf 26941055131661) (lf 837755300114546716) (lf 26941055131661) (lf 26941055131661)) (node (lf 13960323212) (lf 1035937873511891016) (lf 13960323212) (lf 13960323212)) (node (lf 129207784521898) (lf 828753601639006240) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 18143619751945) (lf 94567329153068) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638307581975) (lf 117655261069352) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531272257522401300) (lf 128650914431082) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3187075) (lf 7305766433879904206896) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3162431) (lf 10000375941) (lf 10000375941)) (node (lf 10805829787) (lf 1035947770391609434) (lf 10805829787) (lf 10805829787)) (node (lf 6644359235) (lf 1035922479812231212) (lf 6644359235) (lf 6644359235)) (node (lf 6376087639) (lf 6493920523659648335884) (lf 6376087639) (lf 6376087639))) (node (node (lf 385055) (lf 3359083) (lf 385055) (lf 385055)) (node (lf 88858040197222780681601030) (lf 7896125281440327368728) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119311039013063) (lf 837769594302578742) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407143526567) (lf 828750302432985110) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 83418980732527781374738436) (lf 837755301658050588) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 1035913684256079900) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 112158642733132) (lf 13893198023) (lf 13893198023)) (node (lf 131407411994831) (lf 7305766425083811184672) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 88520954912905) (lf 837769595309211702) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642742935) (lf 126452293746728) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748167) (lf 828744803935240200) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227913) (lf 999907981276201030) (lf 3227913) (lf 3227913)))) (node (node (node (lf 22541666230281) (lf 3260743) (lf 22541666230281) (lf 22541666230281)) (node (lf 10625473221738958618640) (lf 126453166309478) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 97926090784102505085681668) (lf 1035930175722176564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610177917086) (lf 7305631306099873546252) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 1695903) (lf 3506547) (lf 1695903) (lf 1695903)) (node (lf 26940786663433) (lf 8412697165899917639704) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 8412616119798322495546) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121098343) (lf 891813891356016662) (lf 8121098343) (lf 8121098343))) (node (node (lf 47830433718291) (lf 102263641554984) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226795) (lf 109955995041832) (lf 12819226795) (lf 12819226795)) (node (lf 114912791199944) (lf 981902374564741206) (lf 114912791199944) (lf 114912791199944)) (node (lf 811059) (lf 7674737337554715590692) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 954865384912748602) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 8633895976193365557292) (lf 105015911276715) (lf 105015911276715)) (node (lf 8191327264458147414166) (lf 8191075019440519381000) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178773) (lf 972888576092618820) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 1204357) (lf 1204357)) (node (lf 1286173) (lf 109960491892808) (lf 1286173) (lf 1286173)) (node (lf 11732696719070832476190) (lf 8043699245025388494892) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 103972048106303450790821912) (lf 7453277314084833198088) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 1269899) (lf 3391829) (lf 1269899) (lf 1269899)) (node (lf 11476983971) (lf 1026904284635398168) (lf 11476983971) (lf 11476983971)) (node (lf 118211393151171) (lf 1053958868151468084) (lf 118211393151171) (lf 118211393151171)) (node (lf 7181459491) (lf 828750302298767380) (lf 7181459491) (lf 7181459491))) (node (node (lf 14026940553) (lf 9060024331) (lf 14026940553) (lf 14026940553)) (node (lf 102816082649251) (lf 774704901304713244) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388921869) (lf 954873080219074632) (lf 44535388921869) (lf 44535388921869)) (node (lf 58830516477995) (lf 936849887898239002) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 6715326495144419672198) (lf 1053936877918584839) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550856883) (lf 1035937872303685672) (lf 12550856883) (lf 12550856883)) (node (lf 14430134467) (lf 1035953266674679908) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 8191246172719034187814) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1409359877) (lf 3309867) (lf 1409359877) (lf 1409359877)) (node (lf 87971467526284) (lf 981902375571374166) (lf 87971467526284) (lf 87971467526284)) (node (lf 1564833) (lf 963864886713696300) (lf 1564833) (lf 1564833)) (node (lf 1558297154224209946) (lf 7674737322161552801800) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 112711552966797) (lf 3318163) (lf 112711552966797) (lf 112711552966797)) (node (lf 125355869642914) (lf 83571339853848) (lf 125355869642914) (lf 125355869642914)) (node (lf 5973286983) (lf 125352379449396) (lf 5973286983) (lf 5973286983)) (node (lf 15369781412) (lf 936849887495585812) (lf 15369781412) (lf 15369781412))) (node (node (lf 14161207443) (lf 981868290710913048) (lf 14161207443) (lf 14161207443)) (node (lf 26941055082509) (lf 8412670146501176623132) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 1053952272424058952) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574827) (lf 8191102054232423186464) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10330573015638421454868) (lf 109960223064116) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11437512780695877238806) (lf 1035947767908483112) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 118761551708308) (lf 7305541231908302716936) (lf 118761551708308) (lf 118761551708308)) (node (lf 3252619) (lf 7674737344151785357360) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3309887) (lf 1105927) (lf 1105927)) (node (lf 10671579287) (lf 119856096542810) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 1053936878858616876) (lf 15235342531) (lf 15235342531)) (node (lf 8523604047) (lf 7305577262904345001996) (lf 8523604047) (lf 8523604047))) (node (node (lf 1187979) (lf 3506539) (lf 1187979) (lf 1187979)) (node (lf 88859811120685952352403462) (lf 7896161310237346398232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118761216090310) (lf 963870383869182006) (lf 118761216090310) (lf 118761216090310)) (node (lf 131407143297191) (lf 828752501456273430) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 86321931657349) (lf 963856091224653852) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449485359) (lf 94561490010152) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 963886876543598676) (lf 16040714439) (lf 16040714439)) (node (lf 1076488969238724782) (lf 999887084515262496) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 119307280490633) (lf 963870384875814966) (lf 119307280490633) (lf 119307280490633)) (node (lf 7010591510958326464662) (lf 8456634408) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881943) (lf 7969669054559328321544) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178765) (lf 972891881070067792) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79791760605864921497911300) (lf 3195211) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88521223381137) (lf 128650914381831) (lf 88521223381137) (lf 88521223381137)) (node (lf 1630279) (lf 918844280247222324) (lf 1630279) (lf 1630279)) (node (lf 6376071201) (lf 8191120057635816423436) (lf 6376071201) (lf 6376071201))) (node (node (lf 1140957193) (lf 3424633) (lf 1140957193) (lf 1140957193)) (node (lf 3288670245) (lf 8486529178191163850776) (lf 3288670245) (lf 3288670245)) (node (lf 120410416455883) (lf 8043744288718243676218) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121016361) (lf 1071957876451164182) (lf 8121016361) (lf 8121016361))) (node (node (lf 47830836371475) (lf 117656804573224) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040583343) (lf 125351036878888) (lf 16040583343) (lf 16040583343)) (node (lf 114912791167120) (lf 1035945569556414550) (lf 114912791167120) (lf 114912791167120)) (node (lf 2023635) (lf 828755801064947750) (lf 2023635) (lf 2023635))) (node (node (lf 85232590831888008332066826) (lf 1035930177937129530) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155454618) (lf 7822257251347178405932) (lf 104466155454618) (lf 104466155454618)) (node (lf 9076798001593970114710) (lf 7305649318299359805448) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326229) (lf 7969930297422576746566) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p44542 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fac06e5189858a0b628bed17d01b923c648588f10ef5461e03082f3008201ea8c2c3f50839460e0d8810705ee0d6c874518180c2010c267807ca2ff09048bf50e980c2444c45f883305ae004c00290e8a22701843ed88092225441688282dca2ff1eac210517d8fe22176472885ca2f7442440947bb803203743dd87b8907f22fc41f517980d6099c2ef81a0a2e7093404b917290d723e44355177858645d614c835090f7218443d5075846a41d28b9c41d03fa217c8b8c8bf102d449689280dca2df01641a4916d85320af28b5c7ed01b91f0e1fa80dd0f8607f28b4c03f00c2041c110807d0ff205528b3d13304ed43de14b90f6a2cb101c682513d80b644f28b1c06101fe029c03e91618fae1f8a8afc12f03090c361fa830ca2bb163432b863c91d701b4475515b8b0e16c28acc0990619455e0308107048a09dc0c291091041455644d88610fd11f9e41f88bf0fcd44ae04e8117069644aa8a9c281047145461b782e6a21f038c077910ea29f22d431e50c58b0e185c86247cd8f9a228a475c36f11d516062c08686a29b244445ac90b1169452e34391498b021ea247fc90111fd1fce3f980dca0d322ac4648916913f242c44f4837906e41a41c351478f2e19743d8514584c210ca87fc11521fd2436487890d21711fe63fc89090fa9450e08d81cb011145062aa80faa27f158433b51018226440289ec29705792c862038b20a1a3038c07490d0a27701ac13283c9033d44e6483883697e3101c5f8513785221b4c16f513591f220ba899c8210faf23e43eb5131844209da896c06505ee44b2897c1b104ed210e03180dd220e063241cc83910860e22830c05320c144b601f807a8fc324243f050e1a1aa0e22465c77b21c2232a895c059018144a64848838a20b4414417511980ca4462893c2430446037405491258fd6241c3ef5101813a0144060482b80a2014c11e47c98e7e315a3e2c87b01ba1f243fa47b7905620cc3db87c50fa621e488051238fde03723dfc0dd0fd61fbc3db87bf0fa621d4880d10100fd448606e848b0fde447e47c8874a23b20cc45f8878a237156433d511985220b6288bc4550b9e124288ac12f2205444e03d80030309444605383870fc2210e4848842a21f014c044510d8146153c07d510ba20e0372881d10301b9442647c8804a20f2014882c8f90fdd440e3f8905d0309211e3e28846a203001c24550ff813a08d48684801920e200287ec1a9011143ee0318041020e06c487cc07b21a7037486987d2a1ef0dec03683c705cd20564728814a1eb21c440e50e5a1ca20aa879c24b030943c6483882aa1df01a4044481192122042438c90710e143b606e87c390221eee48487ec801707fc40888150f761f0c3f6888301ba002c27a4219813e0862875c133033d201e40388e5106143a60c2807b21cf2004872c9070fa5438e48487f8a1c3243c47750578146415a86fc7c51065437648888d99216236286dc10f04ed0b1641980dd0f8a1fca15fc2bf00420b1210ec09f0439436614882d6843b04ec10e50d7870e435606e884121a7241c3f550d180ae0302867c06d06f623ae14b82e6811f01a404747cb8f9623aa866c023006e0af2865c5630a5d432604f821c90ab18043d447cf8f9e2152863c2a105461e22862c5b32187228c3d487cd8f9a240a860d0af0fa31f4448650bf84e21a1a85ec19707c942ee05a8536a1731e343d8484b9216212a3e8c7d111f61ea285bc78d0f5142d614e8038a16722842d950b180b20b02857c7990f6121464878850a15b1a14855c89f1216230a854c1610471429e2c6863ca14b165431190a382c216f2850c4a308c9427e2c385b2a13b05f41de48f391e61dea450c901114120363e6880ca1372274459c90f116542663bd88b7120223ca84bc89d114b243c452509587fe10041d28328a1270a0c05a823aa1231e7c306908f82fa174a846c377064d422e1ba8328a113141c29750878d0a160647f8901118915de2bb80e70b0142162c285b0a1070a6c14c8402a1030ffc20180a105320ddc19450798aba41e283fc5ef0bce051283ec069023a022283dc13702cd40ee22d903aa0f3176c82550778146155c22d8518a0eb070c839c13302cd41c668586ff172d41be0b38033058541b61c4906b905641a64838840a0cf157413385ef0ce5215e4838856a0cb039c07b8286a0c701bc25387a109494186034811b03ae022a82fc87720bb2394403505b81da03cc01c429d85360a743c445f78f4217dc0378557094d416603785570949415e2ac8518a0ab01a409181e509ba022a829c56101f541463be87830bf1413e2a9904aa09b3b5474b85cb1d99412e12e8672a09319643445047823609640e58286a08b046c03481e30111410e0ed8632a083070c0998168a07f154c2bf503d80d20474046503b8146155c28845fd8bfa1dfc2fb50398aa615fc07186768ceb097414346718cea03dc33850378aa240ba81ac25d0aa619da819c0690aa2136425350318aa21364252502f89b215fa816c793205718743d45029853e0c9a466c90b1199409e3c3877f04be09841f1502589e21902811c6df202540863d788fb203f243c486501d8f22183c3d4501b8286085a80cc7830efe1ba4371837d05cd357630586131ab9405e3c987a8a02b16642cd8038a0270a7c1ba82eea023195c807c58d0c75) (q (ReplayFast.packedGroup 6 0x48862a88578a43f04542bf521d8ca219ea90dc8c90fea1f4c43d921a866b44b43e99139066a0c3a90dc07f000e1222836c35b0d921da483682d8a4330b64416883510d221ec46a847b091a181438b52178b9e06328cec8c9233948561bf8762a42716bc0ab5211a1060af2907c5c50ce548362ef81a4a4170cc406252098b8a1b0c25652078fae01fa8e0c10909a24702902c05521dd480e3659201889a122a8ffc551095947f613291fb8266067a8fcc37f0abe03ea41cc35910720c3a8fbc4d9239d347639a8d1ca3c31744455877aa3bb2004879483781320ccc1468836a3b3093c46451cb80f6439c87951c18ed615042b851bb8236075c8d4c05321dd46964638684a223040c023833f222146860918578a32f0f9c0d05195836243ca8c7c40702a90f9e3d283e087bf0f7c3c083e6a3170b748c4d11d09151fbe03687ee8017026c005483786b220da888c0952221460e0329188a20b019488251278202449a8b4c09b231d458e2a191c08f6f019c3db50fb848a43ea2fbc5f70bf144de03291e0861b0264186511786ba0e32837c09b2329243e04d91ba8cd71534335490b86ce46a2484c067226d241e2a29116920304b48b448f9812a458a47bc05b20dd23d612291dc91e701bc8e548ef848a465a476c245230523a629e91a091cf02548d2407f80c201fa03dc06100f50206030808080fb018403e408380c2020a0fec09703f90b5e03282d68157025405540ad812a02b2187c099061d07fe04b81fe8407025c101448d80ce1232245c0670915029e04a80a689ef026c27b448980ce1222248c0670921123e033848e8403025c10042db80ca0b6a16fc06505bd0b6603282d885bb019416e418d80c606320c3c063030d062603181888317018c0c5418580c6061227ac09b09e913e604d84f881530254054431381320c4a27dc09b09f50c4604c8310811301ac04448e5839a4762470c90111e522a648088a8919f240446748899216222240dc90b10351ef647c87bc905323e441447fb91f21fea464c90723151ed648387b490fb241c4704863920e21f2427c863109d231e46488c69177232445d48ab919222aa451c8c91145223e464888e88b323b422c48dd91da2372446c8ed11191f1e48787c691af243c46b486190c223a246ac86111a922c643088b09137218444d486f90c221ba45fc8bf11cd234e45f88d2917b239445e48af91ca22ba411c8e510451ee648487b890d3242443448279212209a3bdc8f70ef5219647a877a8f8f23bc3bd445990ca116200cc7c700311f063e080188f7b1ef400c47b98f7200623dac7b5003147ae083806123d547d61fa824d06c610728dcc065237143ce097806321e547a612191e8a3e7044c02890eea2a301b48a8508b8142422a846c0a1211941ee02d907aa06301bc8185037823e40da8f8c123207d14460518510818b0274062502380da408a173c06d05cd144e05185128a2f028c28b42ef80da0bba175c06d05d50ba603682e885db01b4176432f81420cba193c0a1064d0ca60508328865702841955029814240a2196c0a10659129e03784a6833f01ac0cf41a580d606920d3c06b034d022e034808a812301a404840c3813a030a060c09d0181031e04e80c6834701ac0d141a180d60682046c0690119406e04f901a842f027c10b4215813e085210dc09f043512a603784a8895701bc25544a580de129282cc45b20b140f602a903ca02701b480951ef86fe450241bc837061d450e0358051228547b60358259039a067a8f5d16700f543ae12c806b038643aa8f4c097025a08840fe51e78d5e00e28f2c5e30b7544b6084912c9d4701ac12c81cb033d39e673c82230442398273cce79044e3a8a8bec35d021a0e1a402c06b04b2072c40250fd80a2044c03490fca2bf093403283b722bd198e332866322fa108a256c06f0959478e884885aa30b19dc33c91718b3a194286cd11310bf22fc42f482f86ce01941269185105e4362419d171106547861b3824d07ea4364211882f905e23e442d488590c2221283ec05520f902260298088901f241c40751df812a040c19f8047014d477609581ab0309476e04f82632391476603682590796067a8ebc25901f547560ca85faa3a712742fd51d186f21d928e7c06900aa02323f8c55d0dd903763f880dca39b015482251cb824a154407d51c9824a464e2a980fa900b067c00f91428113071404447fd91ca1ff23f7c06101ba01843f788f9100a464c0c251c78ed615c28e2c0991085470e43887d2a383018404d87c5233d46fe4088872a37b41dc37647ed81ba21fc3f651bb88aa4652882d10501b946e61b090d8a36f04948d951b590e621fe484887ea36702841b680fa8a2b028c28a47eb80c203743f589070fa601fc00291888cd71eac335510781ba441c0c3487581ba1fac3f7890711f21f4c43a807d000e12228d8c3d7086514660518518a35f2f4c5ec874917bd46b6036836f01f546a61268097235146ae1db90e8a35304bc1db8842a34f1acc16051a5807a02aa8d1c7d71075463e0848543231d467e29d806108aa467a8d0c061233f12f4245519ba33603728cec8910ae1466e3f787d700fd1fd63fa80dca3331eac211519780c206c40c351958e3a13ea8c9c3b105cd46463eb8894a31f0c0c26187bf80c21efa8c6c7c5091d455e0d89156a317) (ReplayFast.packedGroup 6 0x122a992c0f901ce0ba4010808ca6471dac1c6532184be04ec0d34a6f8aae29ba885c2452216062a98fc3fb21194c761b78394a6371c8c98cc413060a0ff298bc8bb122e22e446e873f0e424c563b887aca627045c062474d884a0e7c1fe46678cce1d343d650c1882e4302988c0bf047d4c3e9879311170e1c1465f53118e1e1c045bf530f99a24c365c2870919794c2e28e868498fb407c3d64c0b98fa1034605530985a23e1a983c5850c0616ca980c7411f4d4b462c292d0a5ef180c32e914725cf1a1c96fc8c7122d4b4630191470b66228448950098b3a19320b8c135042905ae0b8801f02d53fde39f87ae9f57104c8a34f25948a16ea744c5970b7529ee2b0876294eb04642be4a6f88b6129a10dc21b14e9298e08c80c4946719643434a238b2e16f24cec89f0b6121562cb85c08437215447e88890436288c9718a6e8437215447e88b50436298c51986131206231c96f899d25ce02fc97b4a6b841a08f2531d2d10b8129563d285fe94331e941f1485594f61e3442a8a18910f221c3924a19843629ec3c687a90c26182c50c4a458f061ae250cca33148a27262ca85bc92531e940cb83e291af0c7420147258e7e1c9210dc9291466184c0a392ff028e086c4948a330c2627249828a550136025404c86850caa235c47e8889113e23642d987750a4e1c9c5118a6b1403141c32548d794f624a45198613216d221e46b888693934c1452a8a7b0b0616742d98a45113e19744a14929843629ec49485970b2a4b4452a8a45116a1964305894391861a12494d2e7043629ec3c681611392250c30e87a91206231c20386851402195432c8a55045b0834326421b845a28cc10d860b0c3a29144a190a525cd086e1168a3314f640247448a551e4a195432e8a450ac624a404980970136025404c821b0b72193432581350c4228642b387071446298c29b85030d72015c35380389e4b29ec3c693010f513a2653d878d012e026c32c92d70c7d086e7d58ff71d123c942dd8057026a08cc32490152036086c18c90d0a01308b45198563098e286498384df0b7629ec04d859708ba165452a8671095a19642ab9008a60f131c50c822d146629ec3c686270c42250c522865d203a4c0647d901f0f5a1d9c53752f38cb218fa968c0970136160c2cb92f2845b158c0a3809b0132184c9828a55045a230c44f88d90b6616dc3ba9300845b051c309930514aa08b496892e6a60b025c04d92cf2607161c859d0b3116d4b4698192d0a6034c14511908926014c0e340826d0c2629ec3c6820d0476015c98187a8a60b026c04c846f0e4e298c92b8a6aa607051c53d878d1252024c04d809911fa23ec44f88d9203e16cc3d885830eea104c32883ff026e0e9401c850f26031c9c535422d8c2608b4343496390d2224a116ca7b0cba291432c8a550c261e34116881b91fa1ea2116c59d0caa051c04b8095103608b44b1864d041a4b469688a00a5ff230c462889f11fe16cc3b987a8a5fb05942e052fb8d4e1a9401c52f98ac61a1297bc23f0a6e09b42b1868ca5eb165c32552f38c822952978c31d0e654bbe0f08238a5db1a8c35d52eb863a0ff2973d2e712c54ba644688b8a5cf103c4e452e585320ca2971c09b012a4b6a970c09b01324b4a96fc40d13914b7647f88daa5b715ac29352d9a2ba4b5e45b92d591fe1ea2969c6930e4d4b4620389c8a59f161c320514586ee0fec8a252cd80ca21e488f90df2246003c16c52cb8136151c46452c9813a045407d52c7803e0af291bc277246e029a211c3f508454b1602d82c29e07092c127824d1e054b0e3f08872a583115426192bf89164af68e1807ea57709740919192a573018c2e7890720be063295bc229014d4ad61ae841ca567010c0848303099e01fa958c6a90e614abe1ae92ad8fe6217c20e52ab8206148402480aaa553010c25b848b254f470c03e52a580a2030a951c3730aaa1d7a950c13b1d454a7e336929d8b3a192a94dc25f0276085294cc64520354a5e07380e5242a1aa43b052958ece1b1c3a85293838e067a948c251076e061219ac36105220cd2947c19f034e177c0fa528d826a095c1178214a5170414024852301554a2610a82190286192a41cc333051a20e2943c4dd01214a162e4818ca3cf1ac48f35283806a04dc09c84ad25031b5436d8788a4ff117c22e8788a4fb21ec24447c381320d8c3e1527ba1ca0b6293cc3b722be201c16b4ae3893a2b8a93bc551094d49d647088b70c7549ce11c912aa4e3103c15a526f880e07f288ec28b230e439416b42dba23a0b6a936c4db011549ae2ae84aca4d3088c13b52678a7e2322932c06b04ca03ea931c03d0992148c930c07d24bf4584054525d80b604cc0e38166a4b7099c0cf5259803e43ba92bc6a30d7149560e8907ca3af01ac8eb525386ca448a928c6350405493e1fa8363101e44e492780130625493e1fa824d03f949361cf8402a49710a407d524986e209a48e4524784d2414a922c7630ec2490e3548736a48318842ca85baa47f1134244523d8b8a068291dc133034d47be132806b23dd48e60d08035094948de3f0881ea46b158490a523387b60f4c3c4486586b61b243b4875088b31164432505386fe414a918c6a30e6d447688e848ea45f1fec3f1522d8d521ba2915c80f03fd48a629180a8a44f15442525225900e0b7a911d05d0f81))) (q (ReplayFast.packedGroup 6 0x12bc07780e10c6217144b28df1050e10dc7198251076e0d9c4858de3046208bc6df8dcd012a04ac42149658ace15b42b18a2728a609c44b289cb28da10344d3546d817e14daa35c5970ce551a622a84f4a703092c9c0518fa31e47a2a33c1ab0d0d5196481826d118e1a1a917c0a9245e055aa31d4591c514afe00b8005257d5186021807d28bf11e4a2ec8690fa9516e4ed82d112f5372e0378dcb097a13247624dcb80de01a46e684b11b953a7e03580691d3d27c620389f082eb05e40ba87baa8b312f42648fcaa8af4b0c054407580ea1eeaa2ac14f0b6d514e2b68946a55311349544f8380de01b40348e0d1edb3db417e8f82a8a301bc036806909721344706544981e603bc037806b0cf2512433b49399272183430d8a10927324e4304893ca89f01bc03585950bf551364348476a89701bc03580691c8e37842e58e42a89316742fd54479c5a06cc6eb4e9f9d3e511c6e4806b00d206ac6eb544780d63a7c0348dec9d3f3a7c0d881b71d213a7e74f81ad1dad511616f88070319510e0d88f52a88301ac0348de11bee06ac6e94fa7a87e3e7c3638fa6a87f1b2c364900298fb31f4460543d80de3f5aa1dc7b1234b469448b5439841a08e2a16d42d21214f9e2038936a7cb4f949f3543793ea26ec0a789369b8301b40348e9d05f63702a1ac39f07d150ce0d88f4ea8630bdc1798f6ea85f1a84374542d914a2302a15c0f301c215fa84bc5852852425c8485429829e4c1aa13d0ef284b008417354238fb221dc25e8489000e01f2a10c72d0e5e1b8a95ac2472569507e1ad91828f6f1edc16c541d865e506e1cf83fea833097c2f181d30341505e22684b309115056145941386d20b62903d2071129504602881130115503e011802b006200dc80a85bea81b14ec28e84f508ee502e4358880a813416c25354078abe129aa02c7570d521b8a8d8c37b2361500e07380e50ec950061af81032245191632290c8a68f431c173483f87ea0cdc41f81fd0006004c9a3483f902e205441f87e5061a001405353ff8c6e080a8ccc25506d646629a3c359268d4ff6125812f03194fee2318788a7f3070c0d053f78c8e40ea9fac36105bd4fce09f85eb034d4fc61198170a7df09440c653ed89fe4a7a9f5c11301194fa646e88b8a7cf24bc49d815112654f969f28951029e25729f2c14d029627029f1c06b034200b407d53e180da0ba401780faa7bf16549eec7a50f1147fe27291ff09d14f6e029808ea7b3096c99f53d58cb24f543ba877327af1c8486e87aca7ab19649e9d31724f54f463ba85ad0d6d4f3e11d823900ae03129e1c5070a694eee35086b891a3223c46853ad8d460c5c39953a38f4a17d293dc6590c75490e39e86990e413ec605f83509de3028c05092429d37381c7c484b71f1526167bf8f8d0e3a3e524b8ca770df6263a4a9c70f0dee2612427c84f12a6213c74d870f080e25c274dd3ad109d280e93d807e93ef3bc47c083b71f6127ce45285d293b3028c04f864e939b05f477e49bd805e0b9a4cace9f1d36088c72c4979813a0074050802f05860d4a4acc4431209254e20389cc920b02740508350909f254c9e189d913ee265442793a312b1213e9dd82ab13f6051c4de8399075e213c48289f312f127ee04e809f047927de204840d137927ce80b87130c02182c30989f30dfe27ec4fb8a03279b16549e5c7a123a54f26278863aa78f185484f53c58146027c9df509d8f3e4272303c5850c0e16ca9e1d3ad14154f062788726a77f165c32853bd85020fb29ddc09d01420d4a9dcc03d00f54b062a192c0a76f007401782c2a75f1c24380898aa74f0ef43e7890492a74ebc9d3840b080e254a9dac6590c794ece051809f22e1458601e807d22c2239a9d8c28104754ebe04e809f275643ac11e53ad880e274a9d3d3a312b24e9c87593ab813a4ea604f823aa74f00b4074819f2746256404e809f050208da9d2c8e112254e8e20789bca7431f14244539f86ea0a7c174539da3024e6e8738184a7330dbc9c653978ee21dd42e85395854a0a9c3c453938cae4e4645a88c30d0d4e3e04c83590fe54e3614b82e8a71719e4071857ca713150c22a8491236a13ea9c3c06505161ed29c2c54708aa1b4c24853838da6123a9c0c12f220d4dfe8048518a6fb026c2a288c8a6f70d9c12a9122a6f3015c9bb4ffd836a062a7afcffd0cfa1a0c7af4ffd9ffa1a047ae5377822e0d1c062537584c24dce1fd8214a6e31e543d7536f82424db612d80faa6d704849b4c25d01f54d9e2af84aaa6cb0db49b251a78662469a9b2c34505320c9a902c11b24094d8e38387011a694d8637b86fd0de234ba486c90d11f54d7e2c3863ca6a301ac9a8535d8b3a08b29adc6930d6d4d6628f851d1cb94d5e9538488a6ab39940da8e4aa6a7453431e535180de17f29a7c123022a398a95ec53d097a4af424748398e3a20e29a6c4bd091d4d2e31b84f4a68f0cdc9a3534980b605b29a3c0a70fce45629a2c6df05dd4d0e38e84f6a68320543f280a8a32346442b85213809a484a99fc0a106ee03ea3fcc4cd0b5e1fe403e533d825604bc72647f98ff2055a99dc14121914ce63dc87d4a20f018c8835337849607f48bd8186a347468c8ac5335866e4cce1489158a663046c0f2808aa65f1aac996c7a30f114cae1c980b706a14ca61ac828d06660c3a993c54b0d8e) (q (ReplayFast.packedGroup 6 0x15fc2c78ed30669163e19a86eb028e163c2e5891b0c32292a48dc9c90c2251ea2c7c58f095e50ac0348df50ade39122c7c459066a3a1c375812b0b1e01a4722853d00da01a4709805f088210dc7118e3706b604441db82512206246c1f589228b1f01a437581ab1bea111422c45658f0e0fa222cc06908b23a1c71583350962389a279c25308cf173c0c34459866a12dc25e8ea0866b37c419a806f095e24aa19ac44506690ee626784d31fe10cd603783351e9e0ee42218f4887731bac037806b066a3b64095806d1e72051c6f8896501de009c896835b0fa644e440092911eae0ee410f84591cee38cc9ba82151e8a0fbc99a44598dd637c419a806f0772087c0a3896500da3ce489687db108e0d6c17b810901c2006c0608331070d0ee6037806b1db204ac0a3896500da3ce489687d30faa438c3f08109007e017c0ab83b91ec63d6423484670152522473b8f4522de3cc49c3809b124a14b47b043b980de158c2648f5a866b3a1c19a8fad1be21bac0db84af00de01b4035856f1f363c2c7df812b225a1f4c40088ef0c123ffc09581b7007e1f4c3ea880121c623bc0ab85c50b5218a219ace871be21bac0db810701de0384037806d00d6009c00d821f0452088419a8f9b1e163a2c79382450182085419883ef077244ac1a38f771f5e461c145836123450ee601380ef042a0fbc035806f1e1601b47cd8fbf1f5244b417b91ab0fa63fac89c937526663eba19ac6eb0452087c6f881b7020e01bc070806d00d6006c2648f23066a3bdc7738e6b01820cc42218ef31f5244b417b83b58fb6211c1c343359be21324037806d1f2e0914375812b043e009c6f884c91e4608a40db8107007e01bc02f85651d06110c7408fa9225a0bdc47691ab0fa61f541dc83b51d0a20049ba88ef1cfa026419a94891192163c279869d08b115966f886eb0aca3eb62218fd28acb15940778027042e132403786470d023fd22b2cfa901de009c122821507de06dc083806f1f5a1594a3e4fad8132026c7d68fbd07f60bdc8d58fe89f5301bc013835b06ce0d847db93751f5151f6070801b01820cc4122812b036e041c01f806f00be23248b591030fa644a403d912d28fa0b24a4591591f513c8e110806f1e453f4e743806f0ade3f4aa3ed47d00de3e0c7b8c2f31ee137c6034806f1c5211146f884af285638fc2b7c6810add521e1149486a917038400d83490181522604c82910f71521e08080a8a90b1e941f45483a6a2292aa3dc619146d51ce0ab8fcb8ff6204a783c521015139c602281011ce1388635c8df38f061702375c4af01e603842bf86eb1c4137be03780691bde37cc2588df09c4301bc0348e1b9e0e38e42638e3e9c2312c47084ddd9c3612c47104dd980d601a46ec84b11bb93c1e25d94728dd7133c3754ec5876e23b26e5c7a10bfd24e619f80aa8dd7130c49c86eb00de3f2c7628e8700de3fc429f810b03c212bc31885c51b961a047ad4dcb80de01b47cb806b1e0e03bc0708287086e08bc6e54fdf80de01ac3c1877d0bfd3e763c387810bfd37366e68e29099a3f2a6e6c4c10966389a4bfc7910f5124e6375806928f63a1c7ef8dcd12fe3e7449c8e45096238f249ccf9d0caa4d442578069097224e40ec94829f3b01bc0348e3f0cfa39024bfc65526a201bc0358ed31f3a52142688f0b1f7e17244bf548580de3ffc2648ff29da712dc2608ec9897a3fe26e7c10905ee0d6c46491070fa6000c03d497f85ee25fa6e6c06f1b9a373c76584d11d91373e26084bd1da5373603780691b9e3732a41c67f1be551ee25780f301c2110c2bf8fdf80de51eca4184c1097a3f7aa41cfd509a23f4aa40c40f12bd51fe1489182a2330d8488c511d85e64472a3ec38305ee3e0aa3dc06f00d238a471684b91c5551e6178941ea8d70834a0d5459880e281a7adcf59097a3d6a495d459125551462dd859528d53e76037806d1f3a51447cd4293852a0a4c3e34dcf9ba212e46e7547590ee447c82e9123001a061a375c6eb0ade12bc07980e100de01a4a3a857f1c7d51d637584af01e603842bf9474a8ef1e0c3be85faa8eb01a42b79473896a38eaa38c6a10d7d51be3238676a24f025c893545390fe20b2917c36723553f9e4e78fb9881e259a375c56f095e130c26780f301c201bc2bf8ff08dcf1bac3be86e69eeb09147254ef59dea06c47a64f179fa612dc7e64ea19f9a3a1e257942a925701bca158fd28adf01bc03484bb28c612ec49584c900de15bc7fa4e71845248ba2b7c56f01e603bc33c4e339c663c5c1138e769c6708a41108e709c1b20040c2456f9256132425d806f00d615bc2228f0703623d626e5cfe712163c8a4b2c06f00d63b640d68ea08adf24ac25d85670ade2594a2985c509921344037806d00d6006c0148ff31b963c1c7cb81e702563d64477880320ba1f843ec9187225a3dd47dc82bd06620d2c4738e869bc716542e04ddb8f1a1eb26dfc5070e61259649584c909a212ec2b68965128d289e1db83672215259603781e11fe524ae25d806f00d224ac30086190c22186c3418609149628dc4a48df103b22722495c56d097601a40378e43125615942b780f301de39044b281a903c2079c6e68df1144e171433c4a2780d201bc0358ddb048a04ac0368e0d220e0d9c1ad8e33086a38724b2c06f097601a4720806d1c1a01ac6ed85650ade) (ReplayFast.packedGroup 6 0x16caa8ec77f0c994e1e0198035270d546e231856eaa3301640615517882621441dd53d1a5fe1a32466c7a911fa233444f93d10b612cfe2078b3eaa2b180c6bd55138f421b8aa88ccbb0e122e0aa87c45b0aae144aa86c78707fd542e1fe8261042d54262a785bb0b32165c28c5507a8da54162a7857eaa071e843765501814653fe80a85baa9fb057401c54fb8e021c1c6444abf957e40b463854f98a32153c29b54f782ce17026b9c65d1ae553d63c692d4a9e704d40b354f1866a2882a77c335143953b62dd85c10c4e059aa75c0f7033d250e45a8942a9d3047c04654e787320ebaa6ec57501f500ae01594dca9cb167c01c50c5829e4312a71c1972345532ea658cd084f309e407d54e18e122df2a6fc2050475537607985189a770a9c69d4ca59936329464f54db8f1e3fd492154d98f1a184c96b94bca9af0f8ca6ac25f0276085aa69c7790b65426e808909b260d5346091857ea99f156c3b054cd881e2d62a62d4bd0b0e184c8594ca5a98a3292a65ccb527aa3352a64c41303ee0ffa981d3032979531e3ca87410f5953169ea8ca0a987103c5a94fb388620f8a7a3cfb31e8e1a047da54c18e7e1d2469a4d198c16186468c54bf916a49eaa5ec58724f552ee2d885d109621a12a5cc039074e52de2d08788a96b161c967909b0b6152ce32c8d94a96304448ce48b391662302a57c0230585430e86185b6a95b184c2db4fb79f6e07caa55c02901e20cbaa54c39306a9243648687a89a770a6435f4d339a6634eaa53c5750a6d52963e89146a9471c9439f94a191ba24543d7549f85761afaa4ec25701f5442e031910aa9370fac1ef5499866a26faa41c6010c26180ca415497853e0dd4197549591464c1aa49c4d70dcd524663c840b1661523e09a816ea91b184430986031a492b7e3058adea917103c4ae548986f21d82a43c40f12b52cae63a840b165551f63088613191520fe1ae883ea1831e64860528f84ce4a3a3e1c24d0f853a862ad8ea0a847042ca11540d889e5032a00c09528014c8e0889322a6f701949bd538b8aa64e2a95ec10b25794ae612992b888470d8c21152958a964a5293cc36724f14a0e2af9282a0db0be483651638216458a7abc09d1ead24e60238938a8f70194a44542786de509a9eac73f27a94ffe12793fea50b094c94253838a964e0a9b1c6f126c548a60829228a6df0dc49b7547984ba19e299bc12f266d4ade02292b6a4c70414931430d86c60c3288bc10d222d41be2a3906e921f150c487466b84aa19aa484c3651211241e0338906920306dc48048f9807a23e2896c2a122593b6629d8ed89d03098c740546f84c62492a14c045290d4fe612c93f8a36309948d854198276506298ec11d26394d161be934491eb018c47a48e781fe239a322c2630c894fae02893eaa533098c94c502986ea40a296ed2dd27ea0312a09c1cf20c94fd60108023270f0ca407c8512a6c31b4c3db535b841a193a99ac20d0c9a4cce3c38402a5bb03940738329006e144a7b9c5611c3f0de407d4e019c3e380417b8f729c3f0bc41798e1ea54b15ac34247cda8521f3480e5293841a3c9a91dc29705cd48de1cf83e0a4171dc439351a38c4a17f28c3c36f05d945ee019801f058521d643a800100224d5a896c3c305d5422e14b82eaa0a7232400884889feb4b743d44feb8f0a1ba27f4c1b1245d3f4e08487b69f7f1e1c1f24fbda1ce01f27ddc44d09193ede0d2923b03e93ebe199917c9f5b156c1bc875f8e5a1d7a3dbd2bf0f6d3ea644a876b06be15c428d920b07153e6e2b082690ced3e6614893f49f2f016c0b74f7788de4d6a7b8c40f08222fba7adc7031eb51be638186f90e1a367a69ccd331a721cf469f4d338e821cfc6994f6d8f461a843714b9f9eda1bdc3878b9e9edb2e8c37d8d369ec705449684f619eb634c43878b9c9eb71c443868bcc9eb31bbc38187011a6d34b669893611a5919160a186449eaf01a408990529e93201c0c54f4583a61374a084f3982264a92798c29905813c9e2cb864c9e47098c0b84f098d5a00e2779ccbf1dcf101c6834ed9889e147427a4ed3880610ca750c72d26fd3a2e14f908a9d0f0f248a24e859eda0bdc7b84e83809e131c35a84789d031564a374e7d827644ea73bc6af0a0a1cc2735c133078a4a4a71bc6e70dc60f743d081a68ebb0a5c177475b8eb603e43ae4e35863a0d3a719c36f05d1388e8bd82029c23131429180490a7a1134306941710e621a430a84769c17025c097824b0f7537c601184a49bdf184c3058a2a9bb3184c4a444598da6504a19ac459066a3a1c6ec48298fc620a415b4dd980d6376425b84bd1e111bae11880c28b1f08c410b445988b2163c37584af0c6218cc0a38de2933b161c4ce4de58fa21eb26eec28b28f1259631a8672924b191c10b4923848a0434883456f857a1afa22cce8708b1120629a857888b30cd42408069124a37742c7845903ce37bc375856f1246079c6f7810d048a06a409580ef00d2009c4b29291076e2024884885f10424ad413b83ef043e088410a8de492cb01a421c8e349257040491b492588861162491c06d00d2384470544819d0e0cd425e84b70dd6163c22c81e7035201b44918f99048a041c25b84bd0256017c2218fbb225a0bdc1ad87d30fae247c8918801090223ba491c4b700de3d6a48dc2f71319163e25780f301c2)))) (q (q (ReplayFast.packedGroup 6 0x16541cf87a52aca2abc5c4809f2ad12e262ca85c102ca057435386a529fa416c0778b798cee3f7a55ace2102ca2ad43c283a50add2ad63b895811c420584a658ab517d61c3c5be8b79171236545c14beb995632546598ccb19a61e5c2788bea956b18743058ab4ab1755a411c823d00420a0c062558786da045c1ca4b77ab0e1c343878b76ab0f2e143898c88ab0b1c3c37f8cc4990f332c3868c86a997333465a8c9709e2532aac0ce210d721b043c286a5210208cc81c557b87d65612abcc3ff080202849b85549813e028420055438c3a182c30c8accaa634dc401c9529841255a2a7cc0e70ce553ae624915d18794dc61d283a700714c6e07c80e70729445683b851529d617fa81cd4f90a69401e1b683289fbb0c142004fdb88ca00e23b8c77118ab165c1068651252615642e08165278a490c33c85bb0bba2abcab48c3f8f0a15ba60bc73f0ad6305a606d02d0ace421a4dbc73f1bb51dc63b889b6964b13c49ea840d18c52abe1d286a70f111dc65928771187e19c42ca85bb0bb617743108fdb155e3154a9b4aaf981a2aba6cac4f127a930362e0816502ba103460684f127aa36544d389a90d421194ac34fdb8ee219c42ca85bb0c4255f4a9f4c3f8ce214bc92090388ee31dc44dbd5332a862c947ee9007081a26cc6328c4b184e26dc2b584f1205630fc2ca90a50b76170431081650aee53f47ed956507d940ae32b89432021401e5928535013a02ec20689b32b153f76300860b0c3a16ec2e1859502c22bd2792c06322292abe2068aae98ab1034611d579188d3036611870d18192a9e34c874926364dc23b8caa72a6e2a9c5928659081a54fc3b88aaf98c64f542788c248ee32abc46188c111b2407c631873f0f5a1ecc3b884130e461ae418295608ee71dcc20987230c7a0c14a984aaf8a5e14d42b186850c0216ec2e187830f0e08cca944aa7964a3c94553840d188a311c60f873f0ad631545578c3698ab19743058c17a34a376a557c5952b0216ea553c78d0cb210345578c170e7e4f543868ddb09e23034489958f11fe40ac5534c17881a196461184f11b2a1a84aa48fdd18461964abd90070ace315460b557b8aee3156ac783ec955f103432c8c5d2af630842b586f718aa1a84aa48bf72b1e2abc30e90872059563e0b0958d8c4e170aaa4d5210e9a1e8cab2820504123a2cac4554182c25522792cb250a6a02ec7929541081a311aaa0c09d0dee1ae43508a5329f93c963c686592b1a103479288fb203e54ec6ed873f2a81563605d809d081a2684ac5d4fd0d715626212839f07d248dc1f581a0a9fb1e0c35386a529fa1702ac3c039074a1e22a04c6a70d425022ac2d5210e9a1094118956baaa60db42244f258f52180479255638abe1292592c0a3164a15647408677248703d413490949b2b19649ea954d18ad2c962069293005641dc59284eb2ac6319c6328c4b1b2a2ff43c9956b0a2a145c07b8037006a008c23095010b8218040b087a9033e23f445a88d92022490c61f8dcb18b5558e206929300562c94ab18c49188e1cfcab585150a2e307c2a7855b006e008c2b59501201a197461b95818c4255e63868c12aac713ac32c93d52a9a55069dd8c56aa370c14ab14d958e9a554c07c851908c61ae2320c1f70c812c966ca8b24a70f051c7fdc26d047136566ca951b111e55049c38461045a1454ac0854f081a31346108c61188a15ac23786591ff55506a8d840d13425504106933509fe1934849878707fe10a499f5541881a13acabc8c5ea70f145c9c393349b2b2c94a95951b2b0a13ac6b68d952a8236e2ac2d51b09d655e62068c2f188a5364630551baaf2546ca9f5583916e22a48485581881a3172abfc8a9116d55f6206957aaa37546cabe4cef8f1a1e4c677557d881a31343808c5caa3755aca8d8516aaf731743868c14aad7291435c85c10f0a1a9c23195690a3204d407b854f2ad6085aaabc05701812fae96a9556965f2c945f58b2eaaf34a4c5924d738cb235caabbc1610c6155d63d186ad0f1155ce15982b116e155c62078b56aadf3a2c1fe556d817614daab5c53704661702ab4c40307fe0ddc19455678ace1a12ab2c39f27bd558e2098400aac31e141fe4f719ee22cca593c40f164d2d863848b6096e71c245b9555f8f421e22aaec6270b79556e2cb955980b61702aabc659116e244c97994c9a99242e29fac74927ea43749b85555881a30d2aa9cd3b065155462068c32aa9f1034615554da7ea4374a9d54b588de52d2592c40d081e2c92aa5c8bf10f15526140823eaa8f1e0417386ecaa8b053c2d95543881a3182aa0d4d92a7f103462f553d922e54ee3a487950f5954e696a888b0a4954de2068c48aa6b1034628481b873223c440d4c41881a3102a99c40d18cd54c60fb8400aa5f1804273552d872e100aa13c5cf1ccd233608e94269197234c43c45ab88de1a4c1d688cd1eee16ac465434388de0d0aa5dc65d0f5922ae46388ab11461e5c2c2865d297554ae106864d0f061e1ca94d0810d7d549e3d183e48c9319243c45525881a3332468c7a1093a17d235bc52911a21adaa91cc2f081a327a593c40d164d4fee23093faaa3700dc011951aa7eb1a643a48720a70f4e1c9fa92dd041a08ec11e828102d9223e2068c2e8687236c46f88cf111e3ddc1a18528aa430e7c21283fe97d710445f5551f8b06) (q (ReplayFast.packedGroup 6 0x54f23b7c2ab0d811a7e0f392ee87570a5c374402b87560834015869f0ee2334464b856b199a2fbc66a952b0e7e1954a908c6f118a24543e5876f070a2e1a3b8c77107560834015869f2a561954a9088ff0c26223c3d787d1193231c42b5879318d11f463c687d1136d1ebea908c9319de1eba447c20d28fa334c3c687d1199642e4a9d8ddb0826223c66248ff99421c3c5bd469f80561dc41d5820d2a4254ac32a869f081a30cc62f8c2518ce318c5fd856b118a244448b8889118e1a14344860304da30f411d859d014a19442758526918b1cfc3cc87ac911f10041ff873b1d161e1c3c086ed2a1e194234fc77107560834a9586552a4200ac206869f0c261f0444788c50f261ea447d8903203e231c4db86850ad6309a462cbf3182e2ff2447c7c128fa2fe463287930f5223ec80f90af1bb654ec209873b18ae10041ff8e8b0f021b923e0ccef18ba30843d7c56b18d11a7e618870f16c916c62ac85128b1719549ae43ab8756162c65a8cb30e1e2df22c5c3ab0b1600aca65458b805629141d5858b0b62184c34f84f12b26334c2b5902b195e536c664849d0f421ebc35086e92a2622dc745837d0ec2533c47f874d0aaa2afc31290048f5f184ca6d8cc90f4212742c38c9b0c7607dc32a947d2a4231c43c98c130dd218941638e8b157e100c20088fb072e545a34fcc950dee4eec64845b18ee2308c647458b99961bdc9dd8cc28a57053c9e344718f422dda1d5c02b075654dc2068c2518ce2c9462f43ab8ee200ac52285b1081a30ac62283ab17ea0e643c986130f5223ec80f88fd11b2227c444884b1332266c60f83ef18961a7c3ba85890b1614aca5683af08e21ebc39f8c468f5f1c8c3d78363051a1ef441d91588a57161461b85831896053c0a985ad15560a04312852b18861a8424e87a12a2617ec2fa8195227d14ae10f953b0caa19847ae8f5f125614aa34fc8f10d324eec62143ab8ee210346158613188a0e7c3a68c4b060a3a2c3c683ab0b061dd49968c430e923fd439143ab8f1a184c3d4840d084a23f447d889f0b66053c1d58aab0f8e0fac34c92370f46310a34ec299200d16c6015821f111e1034309858707de482c97488c509e253644d88bfd07321e4c96a87a911fa227c47885b10b661a7434f89b5116e11c40a487c1261618ec40a865b03f92316206861319de318496a87a9118a23f4667899ca61710342c39591204a3182905c40d0c26161ca90874d03ee0c14ac88c61184e13c481288b711724b5446e920a999f184c32c930b29b132961f58928983b1274a894c15860a54b2609d47d093a1e8437485f51d164cca5bbc49d0dd1223e5bb8771111e13c4aaa93d5081a30c25bbc771081a3072522c02b16ee29140158771043e333c2068c131892317c6128c19194a319a609c40d0c2630545fa8c13183e312c3c984690ace1ea447e89031112227c463852b295a1a143468045029e19844954c158c2610349748c1517fa306c630879308d2159c2789538982b184c206878d29b2196496a84f1118a559c60a52e98b0e184c2068bf3184e30841cc879329b2196496a87a9122623f43d6871b11e1421e0fe88150f81333eaa7840d186a30746198c0f0f1a196430c856718d3421c3d44a45948a00ac5bbcc6916ee325c66a8c8b196a3334652c4f108d2159ca5e8c9fa5d2149264dd581259e32642788cce98d31dc46478c9b193e308e2788ca4948b00ac52287712aa2548461181f707d648442068c671892317c6128c190cb231a2a42c239047a04540624c5b832e5212522d5952a4207dc1cf8a4498471d34745952104120814212923707be1e940d082812ad529162068a45265a308cac88c1b0dfa316aac8c6130f1a5642acac771005654840fb840d185e30ac61a8c1d181e196427885670c3222ca996c6a12659564e27894d8ab234b5cac0c5872769484630a94fc805700aca3e86bf242202ec02d823c96f35544651402b841a55ec0158b790d7155ee01180bb207155de30e8ae8aacb0e941fe555387321e4c1dd4b7984120814106809f0d4e1a9482d8b792a6151f63c286a72ad132066408c8b0c22328a640d47d0c323202a7ecad30c222b9a015c02b041a54ac9218d199a3219e2a46d147215e337a921c0e9248534662a984ff0a5d32de2ac867898ff523468c8c7e994f4dc41fe431f80520aa418f80fa990f197484b4c83881a53aa61fc09f005e55a2557c9cf13961bdc4e3456f824642ea015c77100564eec2b790391906027405d8c87187e1d3431687a7194e2abc013806900de05b4270856307da0af435f87852ad207dc1188e9f127a24fc49d8603128530fe2b79039013a02ec6438c8327760a04abd87a7194e2abc034806b196e10e461f83fc996f07ac11986b90f0a55a2653d0391906027405d8aaf2a6131fe6af86091a3d00ae2b79039013a02ec05a8c7f01e600ac644c57f0a5d321eaa980f1063e54c2641c7830f0e169c35f8209210115be01b80230d4a15ba63fd5310d4e1ae24a1d15d0cae250a634c4f10ace22ca62ac58d2121303634c873d0e452fae3c9879118d122ce34288b30c7d2e262dd95770b811dc662a8770956b2ad465b8657195d2ad632e8659194d1dc63b88ab50b2a42942dd86010c425604a658b89190e2fac3868c8d18fe36546414beb992a32cc6698abb191231b432c8c0c9713) (ReplayFast.packedGroup 6 0x306a531c78726ba083432885c102ca42942758655074a298c55f87010e0e2b8c816893315661884a804ae3873e31b2531c9d52a0218843838c8c8b57083439387870ca213ac4d5935d0cda19bc32a93b311c20e7c1d3878116ce16ac30086190c3a184ca248ae30502317411c823b2a1e057c2fd8a63038a13846104ae3833e2b2c57485fb2a9a2b8a2d5c20d0f0e1944275839f074e2fac2068b61041a1e1c32884eb072e1e4c3d48abf186a26cc2d58c5d184d2fae5fe826d0506103434388c31182236480f92d3060a10042098427217226cc07d4b698f1a2afc3d44b6780564c3a55fc8fd11f6236480f92d32a3642e2554c6010b7526ae4708727073e1e1c63889ab081a2da455486930e021c245fc881b0b1a2d9a4d5c7270f0e31c455a89ab073e2384a708701196231b462b8c8293571c9c3c38c7111c20e7c1cb8ab50d2653843808beb196232846368cab190607dc2c3828104721dec0a3949491c326ac4708abf063d26ae47089ab063d1dc63b88cd0992f1db487048e1863e1a4c393839f072e1e1c6388c9717f630f4624879f0cae163447888e1114e22dc84894eb18ae2ac264bc727072e0e7c349831f0f0e31c42068c6f195a1e7c65a86570b1a23c447088a7116e42448ae8abd18af07dc0b0915298871e843c48c3f8d563c22447c2a7111d304610683fe96f341a42e94aa98c3a18643058b791822563c5544727992e1c9c3808709186310345b74aa78cb21e347ae85830b0e30c43d48659187e23f447d88d9203e269c55390b918ae104c3d083fd25fa4e5462187889ebb1e34669c63d0f5133262c3863d91fa23ec45a901f299218f2303c8fd11f6240c44f88a5118e181a658c7731955325e39387010e122e12641ccab157616347ae433d921a104c1ff81f7067924363c6890c8b571ea447e889f08de16ac2db4b698e1210345b44c29a28e53d44894b798c16184c61449f393e623ea393c31f0e4e26ac55fc40d2482318c3818c189357334492087718e06322a393c7270c6a332455f874d2a423a2c0fb82052b121e8c4d586590ee22de445d8c8296f3245c2068c5f2a7631623b8c659199a32b4663877122b92afe39389ab192e07dc55f8659195a333c20983fd060a2de264bc65907fe100c2098305291a244c5bc840d18be2fec61e86930b1a2dea5bccccd18de1a4c96c4abf9fea18d42c68cb0935754cc66a472793561c9c153cc3f041a4204ab484031d160a9a4d5c31f111e1c9e3938c48911f165c63847738c162afa294c62113910ce63828bc4863f40845bc833918ce2fbc62f8693063e1e1c1cf8bfb0a5231242c38b7b116e236c489877318c514a662f869318ce0834638822d0ca21954921866d09d614a4200830521ba318a294c9af1356104c21390af01f6244484982831112309411d846f014a14a218fcc5f18ce0c7c62485870cb2223c0fb9581116e22e445d88a111ba245c2958aa7156231645bd8bfb084a0fac3d18cd296f70e643cc88e0911f54841ff8bfb08260e643cc93a5215d0c7e4d7820d07fe100c840956908263a2c44782a7841a100c153803707fe10a49ae859d0cda194418f90930a25223e6338b7b187a051c7fd92f686732de4447839f072e1e1c96b840d199a31bc3498799067232d42c388e1116e236c489877319a10ce66668693041a31c411686510caa490c33684eb1fba0ce464b4fdd939e274c84980fb19a2109c7ee90dc911f2de444792e72a494ba620990aea5cf4b5c34992e7081a54840fb874d060a32d4ac088b911ba1c8c39f8cd0a5cf4b5c2068c6f196a196497381f72b0222ec48b88c519a14b9e32c869308060c1496c488fa5ae5494349840d041a100c74583ff082655a48408c3f25ce562c447814705024b4411d8cad25ba45c2973c20d2a4231bc20182a7060a0ffc2149093063e13fc9ad865525b3437466852d7881a335296ac6592b02453485750dd8e7e231486e8722a417103465450cb985a103464e502180564016628840d197d1c9e2068cb48687218c3ef433da5ae4d7a19cc46f06861c9c19c833c90371e4c40d4ff5881a30f2658ccb10d2654fa658c40d29d62fec65888b69ebf10346514f5da05a424445288fa986f163461b863c8d6f154c339433d867a1ada669c39f2ade48da667c7970b1a19949a987b0999300cca944cc3817608fa62ec20d0a0631749b84cb187321e7c4704c41988232c2629cc53081a3302659d2e70f6132be97b938725a1326e64790dd0f65326698a8722992b18349c890108ee71964349873f0f661dcc3d64c7d8f2e1cfc63e86869927196432e8d7495d7196432e8aea99235284647c6930e451f263a487c898e308341168651248632da632c50326e131760af80bb0479312e2068c4e98871aaca9841c7838e073411c4c37aafe174a615c55b27f61462611c57329b930862068c0e983f08349df452589e2149260bc58d0cae560c8ae4c13a4fe12b2447c0210066223a5fec23904762fd602b816c97e70df49a34b7d81ce19e25bdcc6725a230f25bbd0210f512c9630d8d1e957f1e4496c4aab8ac219ca522c13f034526d6a168684936313ac865499d8b3e125423246078c0e519c2e9499b8c5a47fa4ccc5590a2924ae2cf878891ff438c439488f82da52123e8c4690ace1844856915a8f97163432b90908f5f0f1c1fe47719176))) (q (q (ReplayFast.packedGroup 6 0x492e36e8788a487192c328929f04c603ea914c7a30dd148462cb859b2191482e35382b90d7534ee69d832ea32f095c8645153847e08ec09a934896c319645b05115880e33ea865c039041255e285ec59f08c942860c8814495670e7c559492b8f4a24aa84ac5990b81424e3d094b6a11f027c0508402a10f057c02e508184d20ffa834cbf91fe940868b8864f1ff7154c33c49a5841626927fac59d27b93f8e1b683730e653f7612f81a09f8f01249144f5d8f0a1ae2784c25f0276067a76dc26121913a5601992c69c33391c7d28dd185ee3f125f8c40917e135de6bb8ea51ba206c474a4ddf86d61eac3438685048e043c13b8821103a208c8848ddf00c637d60c38de5801a23226efcf0d284637826e7c12b030d35de6bb8ddf036e3b6a6bbc1ab035a37d2677c377065d337e38e830e99a711842884cbb87ca0f8413281a0996f038ca7c4cb58e761cca658c3e103aa0fa2657d44926a132b60cb8ab3143232ae1bd82e8993332dc3284c8d86fe1d92641c55d094d31c6281852e98db0fd454a4c65a32e0f7a630cfc71fc21eac7f14c5d8b4a082c62e85b10ca13176325864d0a26082c82d4c4d8cde312e103864c988f1e349d390b6988b1e8c5fc8788988300fc03e4a6394c637f4a188f6a98770f9461ac13f0f1130be5fc83e0985b12eca314c278f4a52da607c613181d2fe61d08bf898430f143c44c19983218446194c1b84ce07ca57ec5e50bb21e22531cafd14c52fe61d1803897ef154c2bc4beb866a25ea5bcc37d05d12dde309861d15952dce3c68b7696d31e346f24b6780ca373a5b0c65d1aed2c969088b2529f92bf617e82f11c0d2bd65308657149d2ba651e8603149d2b8e80a803902ba16f255fc40719152ace3d290bc955b02fc2994aa98f0e0f82553cafd0cae2bd2531cf812862386243ac06710e927ee0ce8a5488e704dc09c878884ff1e34239427984fe09e24d0c9a11f020bec70c49b3973e2e8469a86ff1a8126ae20389fe935319744fc49a7816608ea4d2c5a50c99268e2038d1293430be41818e068d9f1b3c3e3499f884e492a470c2050801223e059839306a11f263848aa28f831c245b7474f8f421b92393c5fb24b617d2379c78725fa0834379471f8f1a1e4c679471b841a1942379c787278a319432846978de636c234ac7070e121c045d046678cca163484742a788de0a9a2d5c01d02da27ea2c9c79716f21eb2239c7970f32337a20dc87f11250c7e3cb86650b1a4d4c3d642a788da345a0fed3e9204900ae01581fd054e31342068cba854f0a9c3c384731552106c015831f03fa310462986590b25106e20d847300560a9c1d287810f0e0c7c0fe820d26ba194432a85c102ca2acc2c9cc530f1a1ea447d901f136e312c65e447380560a9c1cb831f03fa314c2c984731882432c32c85870b55164e015831f03fa11cc01581fd063e0a9c629841b26ba19549d9878d0f521e1c1068651074e23ec481901f118e1ec4343841304da100484a8bfd047603c4333441b80560a9c1cb8787063e07f4638869508361804305861d0b7a0584576441b9882314c20d878d1ae61ea42c688fd11f622d446c88f1203e164c808469583fa00ac153878718e20c7c6298d73083231041cb90cb083616142d5c78d0f52536447e88fb11b223c480f85938e3e1c6c64c42a780560a9c18f81fd0b5642942c9802b03fa0c7c153888f188216ac62986590f1a1ea447d901f136e32f42068aa68b5700ac153888f063e07f42d5860b083516ae620841b0f22195c2c68cd318a5106e9058c38867b182c20d42a78b560a9c18f81fd0056314c2398c410cb21e3419e90ca8b5707f401585ab063e10646298d7318821a543c68c9d1952161466946958f1a10343d48c2d1872161431e463f8c0e40722d5c02b03fa0c7c20c820d07fe104c629878d0b561034a528c388b5732746578ca88b271874556840d156d11ce30990ca8837187457644198c26182c6ac431f805640140fec7270f0e0c7c554872703fa0c7c23985930b560e7c10f8cef081a311463089a3133e2fdc32c87a911f6240c80f88a5118e376c85c86870d0a106420d810f0a82037441182772afa490462a8c3a8b570e7c3c3820d0ca208b42e081650caa4f141d383a5081a26843e085030071164e23981fd2a7d11ce0fe859319990c7e0fe831f08e6184ca9144738e4e0e7c18f81fd19de087c1f785ab0e9e10346228c611346267c6178bf70b0e196440d87a90d2a1a5c47e88fb113e22d480f915b0b66560485c8473029218fa3a7c72703fa0c7c2d5878718e24ecc3c3822d0caa0834328839f19de0e9c2068c6113421ea447d8903203e231c85c8687082609b42008bfd0476199e62e92dc8c7f093484345ab83fa0c7c2c9c02b2a2107f6393839f074e0e943c2878711c226ac2d58b670c7e2aa42068b7316c21a4c3c6821f07de206c3d4870111fa23ec48188b511b2407c46392e1188e19642c986671bb642e434386850e9e1f24123810f1352269c4d281fc8c7f2d9c470863f0c2610343848b648c7f2d9c2d588e10e4e0e7c2068b610d261c2440d870116ca161c62341fd81ba20540fe863f09d64bf485080389333266488a45ab9356238439383a50f021e1c10686510b5617040b28a6313662ace300944f2a0126ce106865109d64d7432a840d16d226cca8086210e0e) (ReplayFast.packedGroup 6 0x5202760c1612901251e03a81751386182c07980ef00de01b403580690cf2275432e89471e1a390c7cf8ec1126650f40d88f6512de110417b8fc09d8301b40378f9f00d63c344868fd7076e0fac4dc494782ea270c4ea865d01e603bc33c80750c1601b403580691d8238544a38eee937f06c434349479386275432e860b098626fc4a3893302fa26e45b487a30d8e271a4a3c9c313aa19744a34ec180de01b436589c70dce3a7639d8b6893e724341db89f312fd385e03583b71df901d603a89ce9c2701ac034814702a207ac140896695eb05440a98a35820e09dc899807c943b4f7470a407582ea01d45258a3728ea03cc077867915161f3c57a8a1d128e18a250ec06f00da01ac0348fa51e22400451a8917118e22ac3428a1d1ba7158c2704af58f9e03cc0778679149651d451b8027003625240b6862d029e3b5251ac78b0f621eb41db86d313d61e8c539496186d61a143438541021e091c06e88c910461f4c13b821f02a205bc6e993dd1d8d251e0378069128e245c463947d0d09251e3c5806f00da01ac3d887ad08261cec373949b0f4d121e57a865d0cb228fa242c94f0cba24f203ac17501e603bc036806b1496121403a8ee30cf252da03ac485131a0cd450e806b00d201d44a4862703e20b2e0b08fb880eb05d40358069003600a403a8dd7128e0bcc4f58edf05a20b0c9dd8a7280eb292c49680f301de01bc034805f02fa05dc0bd89eb0f4629cc33c87cf05960b3c71780751fad12160ba8335143a12143bf8961150a03cc07880ef00da1e8c539867915161f3c3b19300890b2a140ba8335143a263451a8a4b125a03cc07880ef00de01a402f8e1313d61e8c1f58a73129219e454587cf0ec61d0416582cf02ee05ec8018e4900eb1214243807700e9384e3bf83b112c128d63bf894712c30fb44adc6270b75251e07980f101de01bc036806b0f4629cc33c87cf1dde3c3436987631e252466037806d00d63c1477286d31e011f3e545865d1495197e4ef865d13dd05d60ba865f248253ba32fc1750f420cd432f9241142d197e0ba8589066a1bdc50d458981e603bc310945126a10b4ea6389ca82eb1e943c580f301de01ac0348027003605d49a886550cee0b4c4dc89cf138227543098589126605b46bb826d0d9d16264e086130f161e040358069004e006c367890d04da104c20b81ed0f9e26ea169c0f301de05d49a886770caa1e843d2878b0f0201ac034802700360b4c32f858914f2279451889410c261b3c486826d0826105c0f689ff0f9f30440b74589a6a219542c4893b129e184c5b48741128d162619a87cf26a219543d285c500de01ac0348027003607b40a3816f043e246430992ff0b121a142b184e128b5246637f897c8f9f4d4413686550f161b3c49d828129151b3e309914a8cbf0b4c0ba93510caa1e2c0358069004e006c0d4861d02da1ea4a328d7685a703cc077817526a219dc3c080e100d601a451b82d30cbe25240a786151aee5164760843718220a1a32fc06b00d207b41408fb885a71e944f583990f4229cc54593510caa17143c58027003605bc0b6821f050206a44c682d10cbe0b4c1df87cf1232531c542465f94e62a2c07980f100da01a454287630e82385a169c33514e62a2c07980f100da0b4c54287630e823d022c4c06d00d601a47768e131e7a0b4e083824504ee20843eb910900fa000c0c341758f421e943c585dd02ea29cc4e789eb07322a2c51b806f00da009c00d94ef0c4a25240b6945905a6296c9ae8fb885a7053c32c852b0b0e3acc76686cf113905d62ee86010f421e943c5878101e203bc036895b137227044ea89c70f52526447e89030c4a227c40688c702ea0b4c21989bb082e25bc1f6930885a74d744e281c18cb233220bac027003605b449989c1124203bc070806d050e4f944a885b3295a42fc13885890cbe1a340df81c11d3a010c08582d505a605d24adc78b0c021ea419a85dd0f421e944b086f712b6532c52c8a350c4a286a51ac8fd113e28d42958946a99717749ae84071409256e2078027003605bc19a80ef01c2256c3128287125e0fb474f4961866a28c450b8625128243145298407081e27fc9ae8960a99307cc0f8828102dd52f6310944ea96f01bc03694a99f16173c7c954a58c4e3a22a50c06d00d61e143be83e4a92b381c3698e28a6734ce403f548d873e4baa6f9cdf30d7d5216978831d2ac151f62b184e2a8eb17146f78603146d519e1bc93952839518e36f8b78a84714f4a11532386be4c8a211c24d08454fa60d593e8a86302fc29a4f5784d23d5a49cc10312714ade08092b6a7f304cc9fc4fa9908a3ea20bac06302e945fe1b5917e944f0194513510380c6440a957c247255d50b60319474a3131b4c8c48458a7d309146e753dd8992010c03e53c790621f6403d800505b14d5e0d89423097a4174477801500064d5a9c0c0972701139e24e862509cd4efe1c9839101f54ece029808aa74f048c8a0539186e64daa9c3cec11c5a06b477d535386aa0d4c1c8832ea6671964857532d816652a298ac0f501ee1d82985cfe307294bde04e80a30a694bbe53792770a5d4b9e0cd83e4a5c32fe461352dd8efe1e040a250a1a6e200e40ac82090b42428296cc11301894b5e35286b8907f040c41f4dd5836e06ac6ea52d38f4a17ea963c7850efa0f8a94fc8110fa9)) (q (ReplayFast.packedGroup 6 0x425c31fc61d0c7d1646036806b0b2222ac20983e9073e3c4a455c90d0c3a0fac49e459180de01b47eb8f9329421ba43658a4285971b1424380f301de19e4455859101e603bc33c944b00da01ac4a282cb129218347d28f1103623d9c220891b1f892516037806b1dfa3f842e58fd68b2322ac20787970c1601b47d2806b1e2201bc80085cd13e622ac0778027003616440b3821703523ca4125812f21e6200c408926e8b231e5c305806d1f4a01ac788806f200217344f9944b02c225140d88107048a24fc3058797121a0d9c2c8494786ce10724a2c60b0f2e452a455d44b0f2e01b403589cf138a182c2c68fa51e2227cc4dc88ab12a2058449981b1229522ae4e280ef004e087c10b8f2903f254844dd46c581e603bc33c806f00da01ac013801b0b2e19344a288ab0f2e512c36289cf0c1640047d28f110b9a27cc4dc89471e0a059a4a3c06b1e22428c117895512651b16a2585970c9a01d40358947081e259c36290a3045e3c444a4895583623d9a4a3d44b0f2e01bc036806b0c1640047d28f110b9a27cc207806d0b2e1934077806b004e251c851821512aa0e7c7e083e8928f01ac78880270036059c116822f1ece06c49f348ab8b2e22aa4a2c59701e603bc33c865d1157270c3c5c4071d8d1b1630094750c1a428c4a446678c4e53ba31ecdd30d1916f64af822d13f116463d48903118e23ec45288fd116a16343b990110d0a174c04b853b1e4905de09585910ba505d677e94431c5d01d60ba8075128e3b7c2de863d02ee293c530894f0b1a40743b988fb03ee229484889ef2a423bb20bbc63d13ae16f4079817501de19e476f894700ea1e2c02f8177124e27c449e86310f5224345b4890306d6231c343868504de09d42a080dd0fea217443d86670762101c20e4667895e1e9c361848f07da50f20bbc78b0d8a40744868b6911f60dac45288ab0f4625143338176928b01ac80189e0915724345b4836b0f161e9c1d8817714a61d0452c4177a03a240c46390bf11f622942c687730ba605dc20391728d8b1e0449f86c50f4625043c5877d0f522da447e873b0e9222d44a290110ef713ac39846c5926a24343b98413082e07dc1ff89368c7b275c2de80f302ea03bc33c8edf128e01d43c5806900be009c00d81a913b6374431484af0d8a1e9c45586c30f52240c4638295121a2da420b863d124e2584515463d8f161e043038a2d13ea163431e42958f52240c46388fb114a23f445a889f00be293c51e8a6113224c1c2c286cf2022457434281531036174c2e8810f048a11542a181f71e3a0a541668e0a8d8b276c3c587a307d63d042098425121a293c51e8a79141a1614772839b113a228c3bd88a50d8a4e5a6e8c06b00d2009c00d8a1311560faca6448ab93de277445589de942701a4723806d1f4a425c7f0890d1fde10d46e8899093b703cc07786790efe37bc4ad80f301de19e43c5806d00d601a4a7883350f522da44868a1311fa23ec481836b082616343b988b5114a231c7a08f032022174c2e886850f4e276c36183b722c638526f7ca4f13e2189c19a8a1093e301bc0368fa520021b2c52187a313be425c48649d7928e05d403a860b0efe18046f7861d127a428ca4045bd928e01d40ba85bd0c02182c30e8def144618fe760893c8b7b03cc0ba80ef0cf23b7c4a380750efe18fc2de8a4f13ae253c80e8903118e42fc78049d7a9e2189c511880d82c220322dec63f1f7203cc0ba80ef0cf23b7c4a380750b7a275c077806b00d2009c19a890d21ea0854140816113e143d63bf8027003608b487a94ed13b543d684b8627290d425e036806b1f4a0edc78849d780ea16f431f8edf121a425c0ba80f301de19e476f806b13ae105c4fc893720070fb44e649d7a006275a84bc0f302ea03bc33c877f004e006c11694f6940b1cb428945bd81e605d407786790efe18fc7dc80750f16009c00d87a31e0a1ea447d901f140a08b40b385bd29da18c2502cedf200627fca638a04a007101c4a34fc188262432782c0ef00d601a401383eb1e82109410a828102c207aa31fcfb901e605d407786791dbe251c03a806b00d2009c31f8f050f463f041f58f410826109410a828103d6101c0a389f925a227d27e0c06f00da01ac0348027003605b43168fa51e22391c8008ed5035a1b2c4a04f058efe3c144ee890d082e27d4116948a9e0b1dfc45589df121a105c763cec713f122ae3d386c30f161ea4303c58511fa23ec4818607113e407c45288c711564c1c84290b91bb61744342868702a21134123854b1f8118fe3c58a4f147a1614782863f0f4e53c44f786c3095e425c3d486cf11fa23ec481889f114a231c98390850ba617443428151089a060c29e8fc1821e09dc87a848a8c7f16147a0863f129d3c163bf8f05084a3bb2782c0f101de3c142194fb981e605d407786792a393d06036806b2935255e203840f12ad392603780691c861b4c7244f1d80da01a470a8f1d00fa08848b349f183da189c4f84f3d82c25572789c40713f13b7e4a381751e26293c76f81751e26121c32a89470efe3b1a789c65d128e3bb40ba865d090e19544a3877f1e0b08b4406c40f12d906fe305897f120620340df814b1e0325b41168eed880e28320dfc1bf080e09c4506822d12d93b9603580690c5a28f4983814702a207ac140896c9dbf101c4d44ec7845a) (ReplayFast.packedGroup 6 0xb340f084870b7a18044bf83350cba2da439d8294890f078403a81d90292054c166860112fe23ec80f80ef00de01b4035802707da5624776865d228e2da4209873b07d21e1437689aa83c306fc03a81d90292054c16680f301de19e4036802703c20fb4ac48eed0c0225fc47d901f0f2201bc036806b0cba451c5b484130e760fa41cb943f090d0786166860101e603bc33c81a903c2079c2e6865d1d3a164a2e6c2cd0b7b0fac4f74593866a01b403580690cba2da42de8eef1e7e38542c98eb28b7b01bc03586d31c923d947868ecd0b27041c47a803f1f7916463ec807c837f01d40ec814902a60b34300897f11f6407c19a879101e603bc33c806f00d60e640df865d228e2da439d8181052a121c1db86d31e19121e037806d00d63e7c77786cd0b9a1f1a14ac65d0f221804037806d0c0e0a544bd8a170dda1a843848a14852b01bc036862712fa28c437686a10e1228ba0dfc07503b205240a982cd0c020cd451081bf129e078431381e70529115e4358478852b25fc47e889f147a4c1c0a8896d066a1e442038a0d287203cc0778679090e0a520dfc60112fe23ec452879101e603bc33c81a902fa18b422b81bf090e315453044578b06165c24385d2859b18044bf88fb203e23f444f833501e603bc33c806b059a060c5108ee50c4e253c0be8efd090e165c0df42cd8c0203cc077867900da009c16689ef2b123bb2166c97f11f6407c037806d00d619748a38b691fae3e4c209873b0d960f7c4f286ed0d521a844f389e30e7e0b263848b8e830701b432e88ab228d054e0a481d90c02270c0a98147149e03cc0778679216e101c47e88fb13f2227c80f840f081a265c0c1848716d21cec52489b7298e291c52182938d524bc20c1c95f13f24a4c2de951f1455054e03a81d90292270c19a8a11124e293c30080f301de19e4034805f004e006c0c181530352189c51590b716d2243448188c712c1054e300893d02a6519485b418381e603bc33c8487030618b42cb878a830718043c5806f00da01ac2c187830f0e1ba40c183eb07c9060e52189df10361a4435c8a4082930524525415380d651040a98ea703623a5a0a9c1ad036e3b720a4c7cf029203cc077867900ea273c0a9818313d65164077806d004e56220c1c1a903030ec41f6415380d6054c4e689ea82a7273c036806b030105260ec80f301de19e403a806d00d625240a481e10f9e273c0a989eb03030f941cf945882a707840a386010b222a2c14992d1059a0edca5b41499292076407980ef0cf218fc0f3860100de01b4035806900be2a2c3e7892d139e53bc3138a3702920b34496833500de01b4034805f07d627ac4c6818302a60edc70a8af51d65054e0c083990b0a3d8c968815305910b362c2879700de01b403580690ba6164c6f08eef1e1a229c2a586d3020e227c95490848593060c51a8e431c2a060c3cb83b7059a0b248a3943b1222043c29e88f108ae1eea0a4cdf71d4e3cfc7b28edd007e052431e463f92920764300806b00d207ac13687cf139e0a4c2c8c667146d0a4e34388c3113e384c98341d981e603bc33c806b00d2076414981f10b22292c4a4860d270d1646035806903e2164449e861d270d1646035806903e2182c9c384851fc10a4e0ec80f301de19e4037806d00d6164431f878d0d8a42dc47d901f0d1219748a3944b20023e94788904d212e0d9c2e686cb025609440d6818505264892344c63f0b221b1485b88fd113e076407980ef0cf203840358069138620342438a2314561a2449e8d77029e0a1c20385b3043e160c2de468980d601a4344480d866a01bc036806b00d240047d28f111c8e3b545b4890d0d96152c247812b04a206b443b905d030d1b1631f81d900d601a4305861d138624f4344c1ed081e0a044af463f8b22076403580690c7e292c32e860d0c06252451b94ef03da288c1368a5b0d8a104c4068689118622d48ae81f72b1e16fc4b3878703f20ffc503480d80de01a46e946c580de01a48a38917118e374c824463f8b22076407980ef0cf2292c037806d00d601a402f865d0f2e512c8008fa51e224134496803f0b9a06b4095894903da09b431e8a371446296c34388c3118222d480f8293202245748a384552446457a31ec5cd0f2e197434388c31182227c80f8293210a451c2269223252116460ec806b00d216440f6826d15160cd45108a4f00de01a4305897f1206231c31e4591949e01ac034894f0c1a11146bb41d9804e006c0ec89d5149e164431f880d129e059c5458a4f01e603bc33c806b080e25fc50689032526231c243944b137e3c4231fc60b151516460ec8a4f028e2ba451e93071146240c527897f15150b2e106950c83b3051c07980ef0cf201b40358027003600a4165816f02da087c0d485910cba512ca3a8fa51e223f840ec83351ece041c31f909706ce3b1488e8fc51efa0af4198834b11f23a3231fc65d121a4b4451b4591804e006c165816d035205bc10f814701e603bc33c89c31456164431f87cf0c261e343d488fd0f16227ca8f463f81e603bc33c806b00d2520c5258a130502277c1f581f28b2303cc077867900de01ac0348487147e161ca418a4b200216cc3c694c5113a227c2a1901f11861ec46ef8dda859703cc077867900ea1b1424382cb1386292c2c8863e9157385c7c9463f8c7e24322c8c59113be))))) (q (q (q (ReplayFast.packedGroup 6 0x3ea4b8c1e913e125ae4c1897112d6260c4b88dfa93a7047c9d949bd8b5e12cc565498b8d6a346a4c1c2ff06020bd4702496b85f237e24a6c11d03d202422d5c5952abd0096012894d0b55254e2099552929b4eec012895313161bfc53846058b0a18142d945ab8b56260c3878a668b574ebc012c0e901be00b40128eb9137a297c9e289d3129a16ac143494d929a4f1451d8615013a027c74c82371cf209c44b54e99a78a00b400e816c9cf3027404f82371d4a05344b549d3a78a028c04f862d0bae176c32949bd9cf225ac74c89d3275626f4aa4843b12093a664d7840d13a539e675c894d04e203a406f821f050e009473c821f129a00b400e809f13a6059c0a58e989cf3253413880e901be087c1438e790c6a03b4016801d0c6e274c0b3814b1d4e19cc2ed89c922663a9273cc21f01460274016801d013e3c640b38e789d73274c04e809f081e4ec44b54eb18f021e143714a7da48a1cd2505c1ad1d710ee626183b8931f06b4758497185f60c0c1808f68804b25c4012898f1eda413407680eb0ec126f62038a0a804b263c4b8904d01da03ac074802501be26f43b086e692e325c45444a6d8f023faa52bce510d6a3972512ca7114da29f452b8d95144944ce30a8a3a931f29a44c7870515114476050809f249943d605180a10e6d425e051809f212e193a86ad11f0915425e05180ed01d2027c8c24907920e46fc9ff4a13806a168c3288a130c9542461408161262142068408319194d420601c82132af141ce28185348de70834379823b087e0ffa826c0a1014648c2824c31d1c6a40761a98117018540461a39100a0071404297500186fe1cca7f7c56b15b93f763788b069faf04ac12981869fa7191c8254fc5841a54827e0d1c30b993ee629681190a9e15ea7d2c31d0e993e7e3f094289edf1f4c03d4f67a38602027b2c87110cd3d8e1288dce9e83042c9ee4f3f8ac21b8a794cb43029e2cca575c19f00660bba0f0c04d03c12a9e5758aa693f304444fc4f258f460fa2791c6a90e653c7618e832505813c4e39989e30dd93c462ed90589e1b0dec9a34f0588c2190c28c4f038ca23c8c3254f018632100a777c11b050d3bb697080389dcb15849c84edf8a0e4d6a76ec5610ab24ac2766c26321013b1e08483030eda27ca760c5d9268d3ace14b92c4876b28ac17e83b49d3b16543d281970bf53a5e32c8dda9d1f113c27b940b08f13a3602892d89cdf16349e44e6d8e7e1c8a723c649080530a602d907b02ce084c1ff4acd8ac22b32603ce47180e30a2724c0a106f24e9a723c2291851390e1b382dc9c2f140c2324aa98efe2aa270ac6cb06ce462a709c54b26c1382e2e593e89bef010c227852128be37be07f807e9bc30de41974ddf9bbe0bfc17a8f809bbf3dbc17c8f6a9bab1d8491687629ba7489c6e8c0230119315672e8e531cbe152c145844d09664622614ce75044239ba603c2271e291bd65e386f5179a2f743778bd485672f345c382b316e10ab615682af197d2f1e6038c2917961bdc5e34c298de21c045e94c078dfe1c243878d9c8deb1bd46d386fb1b3d1bd637a87051b611c2e3858da69053011c19f8829127126f64de80fa945701045154af58606020a574c04100f92b361bf876094f3511c0de81b11df529d617b93c694b30bb417483cd218d293e0198166949300f40534a47825e061a521c75906421cca520d395064d28fe13083fb251128c612281b1146928be19b8359070d28ae17e807a944311542a1848a943b00f403e4a178b962b3250ac407180d284e13182149423099c0d24183830637546e3492f9d3e24ba506c099012e39b24fcc35f21aa4c8a41bce571ca220dc72a49f5835639624f9c35907191fa643787e893e3047c94349e780aa1ae416149e5a2560d1c15449e3853e0dd417349dfa476015407290ee93b704ec7ee49d780a641ca4e6c05302d9271e2ab845b095923563649415106a235438a49c3a59a122c4e0c011002e460a4dfd54b0ea126ee2a687549373141c32849b78266068a4cbc37d05d9264632b868692f714ec2b849678c1630a24b0c6ab09461ba24afc7830c9a194423185b092ab4e943d849458ab2144249ec7870f0217e2334c66901b924b613e8927885a1122490c6df09c9246e1f58281089122ae2968a74914f01acabc813b0071227631b8f1a901b0d6c7e945b5875a16d23fcd2bb0aa217d23e7c323062a00aa3e3c111238d1eee11982168f1701848cd46c5807e04b4110810703fe4a7c03e46918a3a3a0a344c2530b92373a333c549282d18fe29e85cb282d18f608f806904d2464a303c0a106ea03ea2e6c54308aa12222dec12d048607fa2c9c4cd0a424982243c13b28dd0b4e01f87f8859b092c0c3429584a6485a0f0c44d096616bc23b41d98e5a52220dfc1190a9e14b406180230a21060e0db81b11d1d0606351873282a7042403f41498caa1a1a02fc07500de01b403581d90c0205240a9897f11f6407c0df89d50cba451c5b484130e76017c4dc83e90f0a1bb416989c680bf06fc07980ef0cf207640a4815313aa017c300897f11f6407c0c0818280bf18044bf88fb203e451c32e8b6906d652644908903118e229447e889f0f2201b4034805f0352189c4e08585260e421436786850ba617440bb8245021e14f489191030fae27cc50e41bf837e01d40ec814902a6) (q (ReplayFast.packedGroup 6 0x232c3658e5306fa50fc244945f0ab639844bd89630d21517e08d806923ae03ec725825d284d50fe35a844d10e621a43488e6110f2234ca209451288e156c72b876d287e1c52a2dc10b00fd50fe3638e690d96394c1be806d10f61f7488f80250a7a019c08892b3287e36f408d80fb0482096c891835d1cb5232e465848aa8a339a41c5944b9cae511e2208e5889bf046c23f85630c02137c048944383c63962a20c4b11cb950fe361809b1cc2026472a838b1f5a39a2a1ec33305e20e22a05c3cb1cb14fce8e388e8a7cf1b1c72e8a57096a4c9c465c8cb0e294f2691d8e50a7631e1c3bf86c30d8e4ebe6098e5ea74b0f1c72c5397889e39729c8c0650fea460c442801709f54d8604c947ea6a30b7488290f100023dba836c11f20da12bc8e7506da0da04347279309a39a3962836c76906d20be4970906ca60f3994980c6831c9d4b86369854b223e44d4245801708b14b660f48e58a58b04441b482f7097a384a953c10d04920caa31ec5430a7a398473180a30c7919163228e55223220d443087510e321c74730929f8c8e41da322c55d04d201a41bb933f07f6046c3228e4f048a392c2f7929b26420f6c71e8a40a3ef032c36482f9223220d443092950e321c7473091f720ed4a563b482f9004a0d6c43285410a9a398c7339295000a0a4472a83770c7a36f403f87db108e0e3294ac7690d920be41ad82d9226a41b6422838c86571da436482f906b649bc04c8097001e3954726906d05b20fec1bb8331106a0cac43087190ea149be1ad806523061fcc8708289052222fc1988e550ea24c7c846871907ee55a274cc6c914063a628fbc2f9048209e42b18e7d269e393c121824924dd39f62ab806f0d920be499f8e550522446483690f106661f4c7288e5d256647dc6de42798ed21b2406c824106b6398c1c58e5f00de155c22d8e7d250e396c13c933f1caa446441a889b10c21f1c3a8851b0e32144a943c255049a49be73386471c9939f622d85570ed240ec28c851b0e3215c443288bf113109e6731838b1cbe116c2ab806f0ed21b2406c8241004a0d6c13c8e4d0486092c1278e4f1c96399c2f78643138e39f40d081a5003e0ec462282dd0d5220d44af889b0a361f1a73ec1cf1cca288c6ae8bdc84f31b2406c86471cce094c1248e4b1c9e04ec13c93751caa446441a88610cc21d4a13cc0e5004a09e473e8e58a45b398c361835b1406009403883830fd614f42a0853f1cbe39a4733806f244a393c09392471cb63b1472582670bde4a1c82c4a038002003c50152258d8609742ae806f0dbe394c1ad82f9004a48b495d80fb1cc6046c6de84d325123984912926ea513026c29d87eaa50f125c24e802505f21b54361806f242e0ec472190f10fa62bd403f81a90076068409f8c44a4df157412e806f004a48b407d811b1b7a1b7c72982f906b63c4482c85ef2356498672d924d886e3962916c6df1ca60be41ad86c306fe0de472d8e5501320a4488c9183226a211491291f11cc61db429d83891cc239641998f1120b239442f791cd235636f2912c25d0aba127433c52238196094472585ef13b606a40e580831b79485e0d393f3027a4a028d5ce4b26aa46aa903d2351cb609347408e4ca3db01cc72c51c7889a39728dfd39f1ca9467617e8e5087170d7c3b581110a7a019c25d91bf26460c0c17c82ff1b7a39647298e51239a43dc7278e5b048e0e2c993844b002211543fa919d1cc22184340851b252a399c38c85b0871746fc99182ff1ca20c0c6de8e59239a393c17c8e5321ee396c123876b02220d7c1c583310a7a019c43c911f117e448c94a80990e323a2c72a51bf8d8e12ec1af876b0a7a21144208849223e21f444d9327091e4a543a987c70896115432e87190a3639842d88e66a313099478681a50bbe12fc7324f0d9cb23a1e0e881d51b7a130473245e986fe297c646407380e6393c8f6813b1c9a09341fcc4371cb501ce12082430492091c7268e671cb64c842f485f100e63c347294073a64217bc7438e551cbe3c240e88dbd03aa399426085c5035217a42f8809f00d601cc734837f248e10cc1fc92970f1101ce0399383000e4a9a039c54b0da60a4404c836900ca462424582f710e621e488f8e5721be24241d88073224646fc0e68e4f048e470e21a8e5a80e7041c0398e4f28f604a48f651bf9e123934121919b8882393a8c9c2f51ca2495472c518b83a23962764c0250ece1da47318e5706e223ca722c6d3089a152c24842b5851a0ccc15a4e3d816608fa5bbcb771d9238f25bbc4b1096e3912592cb250c322dda603c6830cfa3cca4cacc07132917862f085d70f1117b62f385ed218d459e7a88ded036a3b5a8b0d01719cd44be083912ea2bf17cc3c45159832a07c277acef51c4d3b3e8ac8ecf0a42398a8acc5230a3a39828aac3f50625452e1ae878aa267042c903897aa16706c40c55097889a4c9a7f5c55f28c61b7c01b84ac9ed309142e5818a9e33008c25342b5a2b2101c15a4eb981fe45820b7c05702dd3a9e28e897b0e3a224c43f84f692f714744bd4b959702101c5ca4e9986d20bec3f54e798496417440a81870cae07fa702d1550ae137f62a690fa9bf714b4a874df9a20e50b468dc015091129c653882fb05ea37f2538cf6b0602381a533c40304c20ff252fc7850e563b4a51dc587216618ea4c1c677212e) (ReplayFast.packedGroup 6 0x258c7328e5d089a12fc365835b023643bc902803b1ca2295c145921892c7046c0f289f10122481473184db1ca2397c4b18e5caaff55fc72c55838ed24f9aabfc37b078e50948225309889e1a42942c55f023601a405093d906f2396c07d91d706ce097412b8e4b1cce39341db933d250a202486f930905160b5c178944aaac7110472b5285a7fa4a142e28e6509b64cc40119562a3f3009436586c91cbe47e47345309a6123942abec6c306ea39541b78e5706fa39a40318357271e22fcabe87690ea5471e8e38490aafb03e407a87ab2ad155be1ba8e5501320dbc72b837d1cd2018c1ab80f901ea04442a0876b0fea45ac43088110ea21d4c38e87ab1cc2399c33d86350c8e393499e83f5040555ae1288063076e51148918843226a004c16f5445801a003ca22518d8b8a1b0c257849d1cbe019c8c6555d86ae0dbc1b88e531cb60a441db955385be201c9fe54b18ed652c2a6ece6901ca15042a5854d1cc6397c733849d207d52861228247257b392c1eb8e5a856f026436f8e5f00ce03f407380e301ca037c15b8dbd023e046ca8d8e631c9e395c29e876d06b20ccc17f94a121c10ade14682ab0dbe397c07e804109860c0403f87d30faa4af44138e570666295c15b52bd824a398c95e853d0a82397c36f8e68a57b048472781251cc603f407380e300821b0c04c94dd1cbe4af42e2955306c60d9472d8e690dae1b74aae8e4b0b9e55a633c8e66aabb0f5c0d38c35827a30d2aa9c06121f623247258243048e393472d83d7264153760928e630082134ca2d86c305561f4c3ed90f111a6537472986df1cd20c04269876714ae1c52a6ec28d06c20bcc16c5217823a36f402081251cc603f407180db0a7614f429f85411cc2397c7338e6908b617bcab189c7095e485c36f83b129ba394c16b90e500fd2ba608e8dbd0242393c0928e6301fa0394aa98e5315d255541744ae981fa04746de81211c9e554c72980e515d2397caae82e895d30484727811d1b7a06c4122809900c2049473180fd097a4d5c2e78ae91cce1f4c3eb88c929fa0d9472d9567a46a39a2aaec0fd023a36f40928e630242393caa98e5305420a8c01b80e7095a1784a4155558a7614f429f8e611cbe399c2f689c6aaa706c412282f3245e55468e18e58aa9f06a40d8954b833e392a950c35906660ed2575c253049e09247258e4d1c9e4a845758dbcaa7f0dec01981412a7e1e2461387a105dd54fe019837b0dae4e94177553d90e24e9481190131cbe1b0ca9cc4c3091d54de1c1856304da049ca9180871c9639641e481a52a671a04a98c5ef1ccd54b625780fd1cc64d3c08f84d71c9e36f473281bd15e954ae2a08e62aa5309a4396921caa4b51fc72b5523823a395ca8f82f905fe394c87bce5921ee3942a8fc11b1c9e047c731811d1cae021c26d8e650eda06cc551551d8e320cba15ac069105a20c4894882720ba062c0c383b700064cf472d809f239e098499f8e5101f639541b882b51cad39167228e5c9beb004c16c4891912a22448848df4aa3701a408e80faa9eb01c4a7a551787de544610f8214aa1b091c1ae88c8a9fb02641b19122a9e30214a7694f129f3073472c54f7819e036429e853b0a7e150472f8e611cce39a405189c71dca489472b54ed83aa3962042c1d3010946de1ad83611cae46dc72a54e18aaa19e2042c1970396021473194ed1cb60f4c1ed8c2f1cbe152c31e837f1cd130be93f9030810b07440cb806b0a7a14ec2a08e5f1cc239a4051845b138e4164a7087a30dbe021461754f19b7a07d41e58e5305f636f40cb81a90762033c29c8e6503ea0f3c1e283c91cb653b4731853d09a2397c0418c130fa61b0ca7854eda9da047ca7ac3eb03e953b60cb819300d606a41d880cf0a7239948c58dbd03ea0f2c1e783c51ca653b472f8c130d8639748c082fb0fa653c68788e42a9db033c06d85390982150c2a58e611cd2028c07d837906e6395472b829105ee0b5c8728082a9d7116c81854e18a72028c29e853f0a82397c7338e6908b612940439246a9bb0bcc72c83cb1ca5536e0e79178a9b301eca65c0431cb9532672c83cb1c95531624593270d861b2c7348e5316f2008487754b7822212c444a94ad8eda25eaa50c249048a090c7338e4b1c9a04ec3418e6503a645e2a4dc5610ec125364a68e58a933099c0d0548b8d02399aa43c7631cd1520e3418e64a7e71a04727514b83a63992575d44100ce395c08882fd008201fc3e9887121e22bac729835b05164b1416b8e69076215842ad8e671cc24df42e68253049e171472593211c992baea208e5702220bf4020807f0fb6211c3e988710a724fcc36194831cd215842ad8e671cc2026c2e685c50b9e171c7258e65039e2bac4ed83d71c9a396c126914aa907395c17e811106be1dac9cf838906663952a40c11b269e36f4a2082fd0082516aa3fc4351cb1209601782971ca251ec14f8021011a0a8c35e8a5728ea46b472e804f09b200dc150945f1caa0a24a3f8331056e209489c946504b6095c72d830d1c9951fe14b829f05461af452b931d28eb39547288e57069a0ccca3a547b804200dc15182a128be046c08f9464a8eb0bfc5b554659cca4c04731545f89b6178425280e70119509e92394268c7b152431e8e66a8a30edc1fc543f87de10ca4b1c44d288214f40129451288e1ad472b81110eda))) (q (ReplayFast.packedGroup 6 0x218636482fb06d209044308e4b04b2393c0838e992227133c72e486186d206c4727825d04b6399c72d83b705ba20c442e917e82ff06c47278e5902e64d54031817f0212558a2f0c5cf091d05fe12d8e5b06d60974733854d04ae393404b82410fea218412d8e5b06d6097473387ab0a9a05fc3a987692ac505fe07b80f50d861b1c174912d14b2397c15185e1276100be39d83b101c603d417389e305da0a5c72a8e5101320d94889817f005e36f2889c3b101ea0b9c14b8e5105460084176873b01ee038c72c883721de20940f48e5f1cca172c72e94712a261ad45da510b9cb2394417e84431cad43ee120836b0a9643ec2e78e6704c6393499e8097220543eea16910b013243660088e5509221b0c9cf4de5a552397241bcdbd020e396c12080f51bca39a441b83011ca248eca2f83b11cbe509c7338263267a4f6241bc8371bca39a46de81071cb6090407b80f500c243641d888eb1ca201044cb82e713c601ec36186dd0dbe0a2472a87d30fae431c72f836329fa44e496085491cc2399c78282630e32455472650d99bca39a46de8107048243647288041239601ec72687d30faa098c40088691cce42cc0c285c50b9e172400a8e5f1cca1b7c9b389c709ae397473086911cc543666f28e691b7a041c72d945f1cbe130ca1380831cce1f4c13188011cfb465472648379bca39a46de81071cb6090407b80f51cae0c0c1da83b12226217c42392b522fa0fbc19890290ec61d8472a86df0e320fd472f88371c9a509c1318e66876b36f41818e5b06ba041c91d8e5100820ed419883331caa0a7c81190130652397c361872d258239826f2cdbd020e396c12080f523ee39f472682631cce1eac6f28e570ed20c0cac191170762211491d87d7145639426f2cdbd020e39f472682631cce15348fb824101ea018486c83011ca248ec1d88e5d23024e746f287d2a1b3399c2a690d9076223ac72890fb2b17278c04c8e54a1b3396c73387ab020e090486c5583820e0c0c86cd0d90841517e07a86df2719509e083824101c603d426185cf0a9221d41ae83631cae39548fcc345072939f68fb82411b7a025c73e8e5f0d8e152c26187bf23f20c0414b8e509cfb09b40b981f704d6025c8fb80f70e7636f473e803705460a5c14f85ed1ca212b418086e121f6431c2a394271cc139f609780f51b7a517c73e54c58ed20e32a2fc24101ea36f491d83b127b34e7472e51f9825e025c12080f50fdd47de07b80e301ea03bc6de80cd06ca0dac1af8e551cb6395c14f93d904ca09847278e4b1c9a06c44328e7d9ca2010418091cb1bfb0ec4173486591d610c49b246bd80de009407d933f06ae0dec1b88e551ca6395c04c829123f20b64084941f106a47dc43084d310ca398c38e8e7d1cc105fe12d82691c9e37f4733402f853e0a5c150837b0d5a00dc017802103c643bc046817f1cbe517c24d92650d7a295c0f7843528e905fe010808d095e43bc14f8e551cd20d9404c82e3052e0dec35680330d8611fc2a5817f091e531472582651c6d53160d481e31c9e05cc122942d021a043c72b8e6309ba10d40f7417f806617148e68e4b02fe173c1348e66a84f1ccc782417f9ca2392c2e58e650b9e399c144802f0052008407d85530ab2398c730817f1b7a4b64877417f88aa019c020919f22c621cc0bf87b895d30a7c72a82971ca200bc0148ae90dbe0adca138e5e95d30a7c72a82971ca2171401b802f0052508472f85cf1cce1584923826915d251e4a708126a843157c25653e786ca39a41ac8e57056e2ba28e6c265034d411614f89e32816258a79fc35906ca395c73481250aaa46b25ddc9e31ca92dbe12894fc92c7392c0f18e4f294204741b78025076201b417486c30f46258c877808d035212bc5b781ef09ba136c72e8e631cbe113429e848b10ee4174879818b030a39342e781291cce00e413186ab1e7e546a5b7c11d07d643ba4b1c7a31c96078c72794a1004600ec02a8a571cb20f1c72d896307d6397473184c703c6393c0878063023a0244a3284db1cbe14f422694c510e6447c43494fd08f2395428d8ecf284216c4a4549639cba1b0c0f18e4f023a0ec44b88e65099606cc1f5809109b2397c2e58f6920be3eea49ec2e70066068a466c12123ad201629d844f09ed137e3b38e5d089a4f9a0f1c93d100a397c46a802500d2258c73284df1cc639742268e59239a411452b8021003e239472585cb03c623341748b7906de39a4ac18e56919b0b94a3892bb0bfa2ed20f1ce59208a00848e68a5703c623544f188cd05d651c4a3a4805900a24f672c91cd1ca20bfcab14805927a2354a058804927b396446a8069023624f4733825d004a157407d837d1cd246b472b87690c0e39548e68e51069a0ccc5b7493d977624f2abfc4d91ba240ca5ddc8d50abe2094a31493d9cd22354abf8e5b0f56195472589631cca172449e8bbb0aa2510e33e8e6297772354012811b00d246b4303867d1cc613648e7958a927b258c46a957f023603d407b882505d20b9c5dd849d127a02440f18a18a4330edc8dc883510f6172c7dd48d59ca6046c90c8e692b22395ca21907d0122394425782f514ae258c46a8e650ece3154acac4d91cc55646a21876905f2046c0489205095e4a167288a5711a9486672994471cae486472f928528864814ac5ca570d8251d290cd44305f2) (q (ReplayFast.packedGroup 6 0x146c73e829914ae1c5c309847c9cfb18d412080f5065e0fbc1088e4d0c9a080c3c3812f07fe09947254c6d88b600bc72982fb10ca03dc07a8a6f20b2418c3618e5d0086133c03f87d321e2446472a8a9b20ee4dfc2ce8211185f4e541974a9b8d521cb437246dd805e394c17d9113153639a406788651cce152472f86dd0fa62c56a65807e90cb00bc729824104ce09a412e8e4b10ca396a54dc0cf01b600bc72982410a9a45f4733826704d224f68d58e5a9197036c0178e530d96152416e8e6704ce09a47258837876e396a36ed0f1101e200406d802f1ca61b74361911905b20b7472a8289002620dc72583b71cb6096c1348e4f1cce23bc2a285c50b92398482c84d71cc920de12080f701ea097c1338e4d1cce1514730845b0e5a0cbc28c83ef24a11b764009139019e00bc7298241106e396c36e8e6704ce097472588659fd2393a41bc25b04ca09841348e4f1c964cf473388ef0a8a17144e38e608dbb033c06d802f1ca6090407b86550a8a3984537845b138e135c8d5825f1c9a4dfc75087191caa0a448aa44df821a042425fce4f03c636f2233c24104ca09841348e4b267a119c733442186be5312176d113010107a612c82571c9643cc726417f84b609941308e4f1cfa392a017c02f02fe36f4a0581e882ff00bc07a8421035205fc4308e691cb20f2c176893d0dba3b02210d4cb005e0964727810704be39341328e5b1536038c07a807b0fa61f6c89c884708420b9c4f18289052e39547288faf061a395c19883948843502c017ca9b1c9612fc73484211b7a20dc0bf802f10c910860f484bf1cd22a6c07184211cbe1b1c26f88cb162910860f484bf1cd2392c0318a9b01ee03d441282e912c61e8c36c8e570ed23964734835f03c6393c08683b1153609041e383c31cb61e2488b884110ae4b2c2108e610f56399c2f38643185e14dc81d4b1583d20ec40f18e4f097e39a472584df12c6395c08690fb15d34e9472d44df897e39a454d80e300420a5c877808d162a137426f8e62906f12fc7348e4b153609046de817f10ca041c41b8e6523363ff482e87d909aa020a25fce4b1536038c07a8c6d05d20b9c25f94630d860ec472f88cb1b7a06c47278e5904ae097412d8e4d267a399c72d8ae90529232e0d48e4b03c643bc4b180911c9e015472b84af036627d472e8a571cca25c42268e630eda14f44654c6d81c6008463690ef25b22c52636d17f1b7a392c13681b1106e39940f68c6ca2ff0a5c14f8e5505422a6c727825704b639342028e5b1cb20fd4220917ea63b134c085853f0f1545fe72a8e511cae0d341998b6295d3200c405912910f62ba41448297053e394472a830d0666558a574c2e928c61b0c72f854909861782432ce4f04b6396c12e8e6704ae393454d80f510ca0b9c25f83b11cd243cc404885f22fd2196727825b1cb6095c7268a9b05420a7c72a840507ea09f454a48379b7a2a6c08381b110ca39a425f82971ca2010403d87d3100220dc120826115d24cf40c348659b7a06c40838a9b048245f4017931d0002000c02091031ca20d7c1b288371cae219472a531d83622a6c017810704824c7403d800d27354c760bf806115360904083802f239643e4726836b04c2396a8cdcdbd1cca21842e493d91ccd37c607b80e309b637c40464b1583d2078c1f581ee83d3078c7278a9b01ea0b9c4f182a11caa07a413482631cb6393411b840507ea089458a41e981ea0b9c071802121de39640f48e6503c6393c33f8e669537038c07a919b1c964c7454d945f05ce00848c5d18b21dd517e8cd94c8a63b466c72580e301ea06a498e8dbd21de0084a0582e6a63b466c72580f51cb2442c1e5923aa33703d498e83b1233636f454d817f036201e47348e4f2216095c12e8297271a4cf473394630d86397c14a85cf0a92509e405887b091d4c7607180f505ce008414b931d035243bc8858dbca63b03d41738a9b052e394417f8e5701ea0b9c4f1829706a64c728cdd19b05c605cc4b18e5705fe39449d8c05505861a844f3519b81c603d417482ed004243bc1f58e58953736f407a83010606394472c8e5724760f2c1e38e4b106e466a25fc0f505d2518c72f82e707621b0c12080e3097e2a6c9d88dbd09864f6473385492816392c2e785e120be062a9ecc26704d2097472588371c9d4ec6877805528e2295c54f4a9b81ea0b9c0c98e4b1536173c733826904ba393c96c8836953703d417381931c960ec417486c30482062c405905d10f61f6496c8dbd09860204003848c897f03d417494631cbe0b9c1d886c30482399425f8a9b0326392c2e593b103152a6ea318e5f01ea0ba473284bf05ce0ec43618a9b1cce099c12e8e4b1c9e172c7b493b1901621ec960cfbb1cb92a6ea318e5f01ea0b9c2a485c725822a6c0ce8e4a98db36f412082971ca201048858c6d1cb6096c132826104d2393c725933d1cce041c2e4807b21ce061a636cdbd052e442c14f8e550542104c9d88e4f04ae39342028c6ca763104c33f8e6704ce20dc72552c18b92090407a82e905ce518c36183b11cbe062c25f880b10f617828fbc8bd10ed21867329355037a0964727417f90c2393c12c935502fe3962430c1bd1cb239940bfd17d03521cec07a88611ca605fc72583cb05ce0bb449e82a30bc6544a8bec54b0a9a15042a38e5f1cce398c73084d71e21) (ReplayFast.packedGroup 6 0x10ec9f9517f86d239a40178555236d3cfe79f83611ca54556a1f93fea28310d472b51138ab61ca49bf50fb886e393a870c25500e60f2472d50d59b7a078c9f95033824a15fa7fec3b72aa13fae1b485cf0da6554a7f4c5410a96151c7318e5f1cc2028c4794fbd836209140948003267a54448f54f6986c639527a4c2510fae018c16794fd1caa1f4c4388173001a0054464836706ba394c72b8f491b7a4e7c36186df11d2397a7a4c29f12c6278a760c25100c60b3c0d88ea10fa61f5c4388801216606142e2800d002a37c47348feb1cbe14f447494fd0d8646fa750c2cf0ebd39e61288063059e0004003800300820614728880b22124e6443d86c311d2397c36f8e691be315041b5912282a70bdc0a94dd19cba397c226853d00ce028c25782cf005e15646e88e69288e393ca3e8069023a546c8d691b306e2394c72a8e5b0da6091c86a94fc9ba315642b1802f06e6546c2714d158abe00bc1b980252a35337e0f193008d230d6c14582d9105a21a4a45855f0bb63c442528e611cba112c3484c6d86e64502513c107037a01f24b8c36519bd24f604c833321c123564b88e589197047c81f44bfa85a12220f4c1e908b6397425f8e630a623b3c2638ac925b2398c303c1e3260d12fe0f4811f1ba107a62ae81e31c9e320c25285db1cca07a47298683097e398a233c02f06ae0d7c23344bf804a01a4017811f239e181c8d6947114ae51d2233d51b1cad07a60f18e4f0aba12942f78e4b048a171464186c302fe07a416dce5b087239620f4c3b71e92390a0bfc2f505f2394481e8e5681a7437c7cc402f805e07a473184c71cb900be0f48e63059e00bc72980d30a7e399c133826904c609747258e5b1c9a393c1db817f1b7a06c48ca82b5a0ba1f643af417f83d2398c069853b1cc214fc73382b51cbe05fc73284db1e2105fe0f48e6301a614fc733825d2601034e25f8e4f01a6396c1348e6702fe089633f8e6482ff08946de92d9044a36f415a8e5f09b60b6a069c1e91cc60b3c0bf82251b7a12fc72780d308ce392a069c02f1ca601940f48e63059e034c1208367224644d415a8e5f076e55ac16f85c5002637c4881886583663992069c1e91cc60b3c15a8e5f005e394c07b809b012e034c7308e4d08b6097c13082631c96396c733956b0b8a172425284db1cc9089625f8e4f03d2398c167802f1ca6089404b8001001a393412f82611c96396c0d88fbd2521089625f8e4f03d2398c167817f005e394c12082fb10ca1fac73383671cb60994130893d1c96393499e80830fb2089473c4861a2461f5c3afd3dd1cb912fe0f48e63059e05fc0178e530482235412b825b1b7a393472d809706ce1fac17b944a859f042c08784be82ff1b0c15a8e5f03d2398c0bf8dbd03c6393c16782d589b6520a167c1e31c9e0ad472f81e91cc600bc72980f701c6129c2558a6f004611742e28e610a62022c04d9359035206547258a271cb609841348e4d0ca6399c31b8d1482ff1d7c0178e5306ce0b541678e5b127a31b40bf475f8d8600bc729824101ee03d472e82fb1cfa010c734878b0132026c72a875f1cc120de03e800709151b76258923e856b07a473182b51c960964727846784ce522a166c6c3290d0ad60f48e630a7a00bc729806504820ad4727810f059a173c733826904c6396c726933d06ce0edc04b91232206447c0d481b11b7a0b6c176c4af2406397216dc0e301210b360f48e63056a393c1668e5b04d2522a166c1e91cc60ad4727853d021e00bc72983670d9655aa15ac1e91cc614f40178e5311aa095c12e825b1b7a39347338e5b0216173c48541e9805e394c07181e91b7a078c72782b51cae0b6c17a8e591ca225c48e792551cca13641668e4b1cbe21dc82e846685b707a46de81e31c9e218473282ed10160b6c72584671cbe136438b4467836600bc7298f6908ce20da16dc2b51cae07a46de8e590dba00bc72980e304ca49540e88e5b1ca243bc1b3828b00460b6c16c4861856a395c0f48dbd09ba253236ec83505db21ec38b82cd83d236f40178e53095e137426c8e651cbe39743658fbb0b8e172c1668e66856b07a46de81e31c9e00bc729824105f20d6c08682b5095e137426c8e651cbe3974365844d1386232c2a488351cce21ec133848d0b96392a16dc6c30d9640cc72f42b5805e394c1ad82f903d236f412080f701c6024404691cf1cba295c0d480231ca20a2c3608b9d096a132c72f8e652062074c81985c51c961b0c15a82d8859b099c72541e9805e394c17d82cd020e393c12c825704b6392c7268e5b076e0b6c0f4927920ba00143ec82ec85b700bc72986dd059a041c72782591c960974733825b1cb60b6c72f80f701c6218470ac4d70afd0b6e1db82fb0d96130c2e78e15002e0b6a166c6dd005e394c17d8241059a397c36584c313860d9c72d893d08ce31b68738082927b096c1328e4f0362392a166c2cd0e2f03dc071857e859b1c5c730809b005e394c17d88651cce1b7425784d71cca218404187d30fae20049bd8e5b04ca09847258e4d0b924cf41664717805e394c17d88650dba090463684af09ae218472e808300861f4c3ea87db101e21a44698e7d1cd224f41b0835b1caa395c3968717254524f6430802f1ca6019412090f9012e393412f8261127939f617d83691d311c5e3618e5d09ae3994257950f20ee)))) (q (q (ReplayFast.packedGroup 6 0x39c24588e9095e12e46de914b011517c609d8e4d012e0adc29c89071ca6019406e88150fea22141608e692246447c07382731cb604a400f80331cc215a419783ef27fe399c2ae85531cbe398c3698455233e122c6de84af2312063c04545699cc239a429c8097056e01943fa88852246447c3f988bf0e3217c431b8e670aba154c72f8e630da611543a8848b0ad213da2f8c539272e13ea160c539025200cc2af85610ab6397c7338e610c6e4ffc22a8c2684e7241c72980650276393404b813d056e04a40198413049a09cc15782c1102a17c429c855f0ac2156c3fa8e5f1cce3984442863727fe11541fa883709f517c6160881504e60abc09d8e4d049a104c4838e53012e04fc09e82b7005a00cc0178edd0d864a0472f8f1d1ed2395479f85f10e321cb47338e610a9218dc9c84f69849a0adc094803505220fd49b091190406150c41686351cc244a428c871906253c7601782f905f6395ca8d8dbc8be33cfc395872d0f1219442f8867a9dbb1d8c13949bb8c9a1462471d4212226457a441c5ef28410b0613982af0276393412689071ca6019404b813f027a0adc01a8027005a00bc3ec80dd0a7203ec1608e67110614f429d8e5f1cc217bc94089c6910700d409e813f04e61f6409d8e4d049a025c15b89071ca6019415780dd005a009c017853901f60b047338831082600cc73191c9023e395c6de82f71106397c2a18e610ec61b0c88c8e550e5a3cfa441d2812a5a501a160c53f0a92398c72f81252502501ca968e56855f009c016802f01fa0b3c07d85551cc509ce09d8e4d049a104c4838e53027a0adc0948027005a00cc0178e69055e03f416780fb1cc615442a9854f1cbe399c73086d30f5618dc16085c71cca09cc47188831376243c41bc7191e7e3952139c2cf1cc6154c733854f1cc218dc40a81ff043e09cca098e4e85834e148fb866a855f39a409d8e4d049a241c7298065012e0adc157883d01ba448c45e911f0582171441b8e451cbd20de2e2813b1c9a00d4013802d005e17bc2f18e671cca19ac33e86350c6e398c7309277184640ea160c13b1c9a025c15b824d120e394c032883d0fe622fc86f88371cce1b243d58413120e394c09e813b056e00cc01789bb0e323cfc72a8f9907620b040d24837907a00d49358e5f1cb2241c72986d300ca04ec7268097056e093489187d7223e3b7450881a903a23a1c41b8dbc9dbb241c72986d300ca04ec7268097056e09343f990df082604fc09e801f00660ec41e78f9905be44143c48e5505160be4a0e8e511cae1a8c78e9364907b04f409d854d0a96151c7338e5f1cc241fc4e342af9cd2241c7298065027600bc36182af0f421e8c0d282c1107a14e42a69568907b1c643618e691c9a093404b82b70fe622fc3aa87ab1cce3b74289c02f0cf10b0609d8e4d049a104c4838e5300ca04f415b80331e7e395414883f5107a0c341898e5906621c740e88e611b7a144c9b082f31d2a3942157c6c31cd204ec726824d0826241c7298065012e04fc09e82b7025200d400f80330f121aa43508f3f1caa101414883f5107a0c3418983310e3a398428980dd26c2205410182c10c6a394482b82af1cce1eac6844513827a04ec01a8027005a00bc29c854d0a82152c2898e671cc6397c611907f244d20f604b82b7025220f4894881522d6080c2a585470c6a397c83b8e609e7f0ffc1974907a816241a370c6d90dc21e22613c4fb07de54723dfd17f1cd2152c3618097098647b43df42b786ae00cc84682b705cd1786731934f024a047c7278e571b7a06c42618af4856f46c47348f691cbe0adc84680db025200b401783b10746492c36186d70eae45fc613813f0b4a392c33d8e67052a4ae44058e6110f61cb42f08e5509763cfc731524ba11a0d5c901c03305d146c6846835700660b9c1b591b11cb546fe01a8033268a1b7c39483a3237d3da68468f6915d20e8c15b908d006a0dac1b18e691caa1b7c39591bf984e50828d8d3a521193da68468357120f00cc17342b7a11a0d5c01982b705cd0f769ff8e60856f423415b8e6906d62ba21ebc3dd03190ade8468357025200cc15b85550abe15842ad8e631cbe399c730890705de0ec4a2083d71c96173c14a83dda0be17321ebc033211a0d5c48382ef027604fc1ee83d71cb6519c7b44907856e157c72f855b1cc211542b08e670aaa398c84680db025200d400f8027005a1b0c25d848b10e6204448383ef26e24ffc8bf81431c99241e15b86c30ab639842b08e670abe397c8468357025200cc017832f1caa0d8c72d843323620ec495c8e4a856f42341ab8027005a00cc01780fb120e0cbc72a83631cb60ba415b90f6920f00b41ab8027211a00d400f803326e2241c8cdc2e922ff1b5c9254907806a0fbc8468357025200bc09f85a50286168472585191c9a39843b286c30dbe397c483867b1ccd42361ab8e5306d239a48cd87611ca60d8472a83671cb642341fd8035005a009c00f937123360da47348033005e1cac8bf8e67236e1684a5c85f1028946dea9485a50cf545fe72983611caa0da4734872d1cc21c641b38e5b211a0fec72683ef004e45fc73180db025218dc9ff8819110a4d6427c508d9ca60d6c72b802f005a0d5c8cd83671cb6009c07d83611caa00cc1c9908ca337009c729917f1cc60d6c72b83671cb60da473485611cce) (q (ReplayFast.packedGroup 6 0x201e4038f98902f01dc72582b70252009c016802f01f623cca8d80fd0242398c6de8e4f036209140c2910320ba00043ec84d300f91efe7f48e690dbe0ba2394c36f0be300cc6fe4405a21244d40c692091f310fce42183db87620baa139c81710be0edc8fa4077856e04a401a813b027a04fc726809704e60f6c03b8e6906e60dfc1bc837d1cae396c72a8e5309be0fd403283f3080a397c4418e6711c639849ff854521d9101613980771cd20df4729840506f2395414882b7003e03941b98e570be21b2c16c45f185ee462c6de440584e601dc734837d1ca6019409d8e4d06fe396c1bc8e5507ea0a441b98e5709be0f6c07c8097056e04a401a882d226a44a440891230626080c2a187190be10fce13980771cd20df472983791caa0a441b98e5709be0dfc72d80f90276393409f813d056e1b0c9408e5f05f23da441982d880ef09cc1f98e5706da0dbc72a8e530e5220b403b86c32232464c17d8dbc80ef1ca4416827307e6395c1b78e5300ca04ec72683711cb60db472a83f5052204f420283db012e0adc41e916b0f7e397c3698459232639646de810700ee393c0e68ac08f7f09cc1f98e5706de394c09d8e4d06e2396c1b68e5507ea04f420280f9006a12b483f8e670f561b2468747298276393413983f31cae0dc472d836d1caa0fd41b78e5305220f6c07c82b7025200d489488110626080c38c871d0be318d428c8e6087e709cc07c813f027a00d401983f31ca617c472f86e1095a066c17545f187e6394c26f85f11b7a0c0c72c813b1c9a04f409f82b700660f2c3df82ea8be309cc072801f23150fce17c84df07b609cc09d8e4d012e0adc1f98e670a9a17c46de86c903c6393c03284df0fe6211c9b08e5506ee1ca472d475589be1b4c6ee8e51071641b473145f187b6019409d8e4d012e0adc891911f0fe6437c01785f11cbe1b4c22c9105002e00141d8849121f217140d481a48be30f6c032813b1c9a025c15b91230fae09cc07c802f0be21c5425792390bc61d4626a8e648e2b532c3c545f1806a06a40c88083095e12921f9c4df056e00d400f803307e615042a58547107a398c72f8e610d8617bc91394eb095e39746de876925664a143ed884711a60e248d3871487e7019426f83db0276393404b82b70fe6211c1f98e5b0be236f40f18e4f0e531da488b45f187b6019409d8e4d012e0adc891827301f200d401785f11cbe1b4c970910509820ec472c8e651d0e48322f8c5ef095a129436184af0fd50fce26f832a87b709cc07c80e50276393415b8027005a032c06c824f048609347338e4f1cb6491c0f1936f06f639a46de8e571ca60bdc13c8e5f1c264b14257857f1cc509e601786bc84e704ec7268035004e00b401789071ca60fcc07d80fd0be20f6c73487291cc21d5472f87511c9e048c4668e5704e6093c73385ef094a12bc13c4273805a009c01783f301f61d44727934f07b639a44668e570ed615042f880fd04e6396c4838e530276393404b883724dd1d463aa8e5f07b639a40168027005e00d43a8854d0a82399c73185ef244e308c9c5483787b639a448386c91ca51d4609d8e4d0486241c72983db1cd21b243a847618d02398a3a8c9071ca6019409d8e4d012e0adc0168027005e0fcc07d80fd0fe622fc06e88150eaa397c3948e6107b639a42f882731cb604a401a9105076210cc1f782030c6a146438c8ec90ea11d563948e6107b639a42f8802d004e00bc1f980fb01fa09cc72d89071ca6019409d8e4d012e04fc15b8129006a1b4c2a587611c9e090c06e87f3178244149669183102a22fc73389bb0762005c38c84910eaa1994a1f82028ec303f40f1934f2882384c6de472987b639a42a3802d004e00bc1f980fb01fa09cc72d89071ca6019409d8e4d012e04f415b81290e52397c3b0819b20fe10cc73383ef049e43b49ff47618e52397c1ed8e690a8e13ac2f8802d004e00bc1f980fb01fa09cc72d89071ca604ec726813f056e04a401a84ad0d8620dc90e8e668e530f6c73489071ca61b4c61343db87e61d8c017813b027a04fc1398e5b0ec20f6c73086c32502309c72f43db8e521cb41ed87888ec30fcc3b04c278be200b4013802f07e603ec07e82731cb6241c729813b1c9a0adc0948543106e399c5e082431c9e078c9a794410f6e36f25e0c097220a270c1d89188906f019404b824f220a03741d8881522a917c601683f3120e3c7472943db87b63b4a1f9c2731cb6241c72988e907e515a69cb906e87e7241c7298c270be2395409d8e4d027e0fcc72f855d0aae157c73386531cc239a412786370e3a15a45e043f39dba398c4838e53184e17c472a853900ca04ec7268097056e04a441b8e690ac2156c7338e61049e037440a83f327fd20de14885390276393415b801f08b21b4c41a936110f6093c41b8e6708aa15647304edd984e17c472a853901ce09cc72d89071ca604ec72682b7005a15448f785531cbe39a473386d3049e4d82613c2731cb6241c729813b027e0b3c1578e630aa6153c32988e91c9a0b3c731854f1cc2154c73386370aa239a43738e53059e398c2a88e5f0da62efa2f8c2731cb617c472c83c900e517c629c82731cb6241c72980650276393404b82b7003e03743f991230fea205486f911f110a0b0473485f10aae153c72f8e630da620dc00b845911d30be4a9248378a72) (ReplayFast.packedGroup 6 0x1dc72581890bf2394c72c83b71cb6450403b8e4b031239641db8e5b03d236f431784a90d860adc094803509be0bdc370855f086e393c0d893c720ba061c2e284a5095e280c3f546e189be18bc03b8e4b03120edc72d832b1cd11af61b883771cae395426f82f726c117e60f48dbd0c5e12a40c483b100ee392c03180330dbe45444f182e71cd2395c72a837b0ed2137c1818e5b04a24e3c42389f283d312a43618189076201dc725803303c6393c12285f91cb60edc72981e905ce127426c956f1cc517e60f480771c96078c72782450c5e12a4013802d005e126c26c95231cc603ec167837f06e20dec7348e570656394a0f4c6e100ee00d400f81e9011a023c07384a520c6168496c85f88c5f01dc725801f0c5e36f440b8e5b0d7a1efa40bc62f1b7a036425486c303120ec403b8e4b006a00cc1db8e530dbe0b9ca6e956f2062398a3dfc62f1b7a14e425480771c9600d4013802d005e1d4407d837f29ba39a4818952a8ea3548c08f81e91cc614fc73346e180ee392c00f86bd8352205c047462f83120ec403b8e4b00661b8435e9355036245f472c8e4f1cd24d1431746e18a7206241d8802d006600bc37080e506060bec72b91ad1ca51b8617387be8d7b1af406780d90a7212a436180771c960adc0948035010612bc25285c5030e41749e38e530dbe39a48be87508d7b01c406c8539031201dc7258129004e1f4c40090f1030e17143708e630a7653dc73088bf1ca60edc17d86bd1cb6396421a81268dc300d429c812901b201dc72587d31002061c2e284a5005e135c73285c92ad11af625486c3031201dc7258027005e0edc88c85919cb64cfc72a451380ee392c013802d005e1b82254c0771c9604a401a84a9095a129c2e285911cc6135c26c8dbd26aa144c06c80cf030e439c4664513806a12a425385911cc613646de8e5d0086135c03b9355095e12b42e28e4b0252009c016802f0d7a399c12981870a26417407e81090fb203ec72b808106de1efe17d8e528d7b164473184a9031201dc7258027005a00bc35e8e570dc349240928e5b235a0edc72946bd806a12a425385911cc613646de80771c96009c016802f09be0c0c289824504a2393c72d934f248e1af47344591806a12a425384af095a01dc7258027005a158c16785911cce176c3708dbd26aa1efc06c824504a2092c7278e5b1c9a4dbc72b8e5d27ba1f7444d88650ae2146c9fb8ece90cb1dacab3483d80860b3c89985711cc2146c9fb47bf806a12a425685911cce176c03b86e11b7a4d5416785c51c9604a415a81868dc300d425484ad0b22399c2ed86068b230b3c03b8e4b04a614fc86a8513806a12a425384af095a171403b8e4b056e04a42898187220e417400085908a2706241d880771c9606c472c8e4f0a2618bea288e528a2700cc17544a983120ec403b8e4b056e04a400f803301f2039c29c855d0aae15442af82ef1cce39847318e691ca6094c04d82cf076e396c72c84a9220e06a4289808b086e36f40d88e4e8a27392c25788171cfa36f2254c5511cc60b3c03b8e4b00c614e42ae8e6704a60adc2ab8e61013623243e98189006a17140be85c90952399426d84059cba4f746de418980ee392c03182b7025200d40c485390aba155c2a8855f1cce39847318e6904a6026c16787f51086226c2e28405095212bc72e876712f510160c4855d1cce01dc725853904a6154473182cf02520adc2ab8e610136210c2e48e650b8a440c0d4849b0c5e166c2e04189803e144c3df8e63031253a46de4189880a395c01a8513094a16842e284a700ee392c09481890bb6399c129818d20ba1b840d88e59088a393a370c4df0d8601dc72582b714ea394c37086df028239a4726854d270106262028e5709be00d428984a50b42418c03b8e650bf24d540c4905d0fb2135457a44058f7e398c01a8513094e1294013802d005e101409288f318da53723dfc0350a26129c36184a500ee392c15b82cf107a399c2ed8e65036636f4432818926aa134472b880920ba1efc86f87d91ca601f400282de8367078c0f481b31c9d219601a8513094a20f473385db00ee062482e93550fb2234a41ec2cf006a144c25386c3094a16842e280771c960adc09482530a7e210c04b94451c9a394c0a086e08a27144c82e87d910ca36f441e8e530f7e241e72b88e3a5663972469c4df0ebd233626b93552302397245fc0770066150429f8e691cce4d148df83a3253e3c140a247bf806600bc202836f0f7d20f64328dbd0a2641743ec880921be12bc15b8837107a395c067840490cb078c26c84db28c920f625782b705f620ce419807e906f0bdc0a98833800a0b5a289c0771c9620cc12982451cce393c0f18dbd0a26062603b8e4b025217142ed9355031120ce41b8e5b095e01dc72582b7025200d4013802d031a06142e28817095a36f436193550362135c7278e591cba398c9b78043059e53dc72b88330eda0c0c729878b078e27a241bc4af00ee392c15b8129004e09449f781850b8a205c6de93550362135c7278e5d1cc653dc02182cf080a395c3b6830313121e2a419c2fb1406441240bc1e309b62194727440580ee392c03182b7025200d440b837306de0dc41b68e691ca6396c72a82510132101489182cf1cc620cc26b86c91f32437c26c88091b7a4d549484833894a129c2e286c327de))) (q (q (ReplayFast.packedGroup 6 0xcc72d82af07ba137c72b836f07b70f6c2f0c6c305d10f7672d83dd0312397c09480771c960abc14a880b10f644241398e5304a6173c0a28e4d0282018c15b8033108653f40088e5509220dd436182c105de39a450c87ab14a10f760c48e5f025201dc72582af052a202c43d910904e6394c12985cf00c60adc1ee884329fa43621eec1451c9a050c26f8e5706de296436183da855f09cc72987291cae137c1d880771c96094c0c48655028a39340a1803305d60b9c6e5957c84e709cc72b81891cbe0abc73486d307ba062472f80771c9604a41b683711caa396c1db880705290f7603b8e4b07ba3ff41ed43dd8312397c1578e690da609cc72b80771c96173c15b956b2aa10abe1398e5700ee392c12981891cbe173c15b812906e60abc160884307ba0edc72784a98876396a160c1451c9a00d40198099013639541608e6087bb09cc72b8373055e01dc72582530312397c2e782b70252441c421867b13e909ce03b8e4b04a6062472f85cf00c60adc094801f09be09cc6de81e31c9e12a473483dd220e1fd40d4887b05db0bb404743dd8066026404d8e551cc20f742d0c72d1bc112a626f80771c96094c0c48e5f0b9e0adc22cc6d305f207a21eec1451c9a062472f80771c9604a41f783fb1cb60edc14a91e3256909ce26f80771c96094c0c48e5f0b9e051472682b7006a00cc17b81e90da639a413980990136395473083790583156c396832f04261462139c0771c960adc1298e590312397c2e78129220e210c0d883b707f2393a0f4d2cd138212420a2c1891cbe01dc7258063056e025c12585e91cae0f7426f86c3028a399c2e785490fea21ec8e341458582396c01685e91cae09cc013802f09be12a407d84591cd207a4729807703ee062472f8e4b006a007c0a285430a7a18f4730934f1b7a393c47683b103b217820a2c2c11cb600b42f48e5704e6009c01784df095203ec03b8e4b0496025c0fb8063056e04a401a801f22d6204431783b108660fbc9b88203028a18d42d0462f812e07a472980771c96092c2f48e5709be0f7436182b705f24412160c5e91cae07a472980771c960edc16045e988b239a40f48e5300ee392c12580970312397c15b8129004e00b40178373055e12a407d951b024204946de8e4f1cc606c429e8e590cf6440a254c4591cd201dc725824b012e062472f8063056e14e42ad85610aaa1fd47308e671cc621ec25443dd88b239a403b8e4b0496025c0c48e5f00c60adc72b84df0c5e1fd443d83dd0ab615842aa8e611cce398c254c4550b9e510424443dd9cae01dc72581e91ca612a41db8e5b076209cc0fb8035003e009c016802f0bc201dc725802f03ee4b7422c8e691cae09cc25483b103d2394c1db8e5b0bd2399c016802701f6137c12582b7012e018c317916b102204a4017940308661cb41f783dc8bd300b401380fb006a007c01994030bd210cc9b894b9236e100a317c0771c9607a472984a9076e396c1d88e5704e6116473481f70312397c01a801f004e00b401785390a8603ec73094030e5a178621993711da512a672b827303d2394c0c48e5f00ee392c013802d005e0b0472d84a90a7214f431e80fb269e36f44768e4e8953395c26f84591cd201dc725824b012e062472f82b7025200bc42185c50b9e399c2b08678858309cc26f84591cd207a472980771c96092c04b81891cbe018c15b8027005a00cc017862f22d6242c25485e1102221fc2e285cf1caa0fbc73382c1065e03ec38c872d1cc2115427d86bd8c6a32da317c1891cbe01dc7258027005a00bc29c853d01f6398c08f934f1b7a3b14727427389be116473481e91ca601dc725824b0312397c094802f06fe0de472d8e55076e0fd413984a90406152431a913f1ccd11660f48e5300ee392c12580970312397c15b86d30a9611643708e5709be1d543178dbd076e1af472d46e188b203e40c48e5f03d2394c36980771c96092c094802f06da0dc472a8e5b052255741fa83b71fd617144848e67105a20444b2820288b3062472f81e91ca61b4c03b8e4b08b2137c1ed8ffd1cad11660c48e5f0a9607a472986d300ee392c125809700c60adc3f987f521be21ec31786e11cae0be43aa84591b7a005c002849102fa43e2370c0771c9607a47298ffd0c5d19ee1db91c28c5f062472f854b00ee392c12582b7012e018c3fa887b0fe6437c0f48e530da604a4881910505be0be400b828b1cae122c72884af00f240f46de43db8312397c03b8e4b0252009c016802f01fa0b3c07d8e630aa6153c73392b91cc107a601981e907b6137c7198e5687b707dc0f4862f006619ec1ba837b1caa396c1ed84a88cf707a4901462f8312397c03b8027005a00cc01785390a9615247348e6706fa0bbc07d83a3028a16942d0c5a1196d07a601981e90bf30dec2f8d3a505cd178603b8e4b012e092c15b8063255912a603b8e4b012e092c15b80630fe6217c8fa41e983ee062472f80771c96009c016802f03d20df415784a90a7214f407d8e63269e1784092811f1c9e1f4c72b8dbd100246540d883b1076912a603b818903ee07a41be82af0dae392c12580971cbe018c15b8129006a007c013802d006600bc06e905d0be20a549fe8e670b8a158433d85a5188a0b9a0f4d2dd1d621b8c3c181448313062403b8e4b0bf2394c1db8e5b1cb207a412290fa83d3) (ReplayFast.packedGroup 6 0x34c017806d00de394c72f88ed1d8a150c1d88e5b1cc23a04219933d1c9a0fbc0a2417b9c9e36f472b817b1ca6062472d82730762393c6de80d301b214e401786790cee06342e287a50c6a167499e8e4d2166431c40188091022217c10191f507de3954197872b1fea0f0c72c42739b7a034c0d883b4831b14e4017818d0cf106267278dbd02f6394c29c802f01a619e40c4818d9d0239842a18e5f0dbe17b41744189805e034c99e8e4d028a0fbc9d2843282f73b1416d414581b214e433c8f9b0b8a18d471188ee81a70df41bf8e531d8a396a03bc1891cbe051472680770a92150c7338e811cc101de0a28e4d00ee392c15b8129004e00b401782731cce0b14069818d1cd20b042b080fb02f6398c9a791db023e393c72b8dbd0362248a0bdc17b05da393a0bdc37701a6063473482c104e6399c14a82c502f6394c0c48e5f00ee392c03182b7004e00b40f18ee5288236f472b921b07b221e443d90df0fba20dc0bc808287b3062472f817b1ca651040168027031a39a41398e671dca395c1bb81e31b7a203436180771c960adc03182c501a60a54160921b0b9a481c7304377831a39a40bd8e5304e6399c013802d05da393c0f18ee51b7a0bdc72b42ed81a6063473482c104e6399c14a82c502f6394c0c48e5f00ee392c03182b70252007c1229357220e448c6de81a9223e0bb20c6c2731cce034c14a82c5028a39340c48e5f00ee392c15b8129003e009c016802f031a395c8ed8e6306ee393c12293571b7a546c08e855921de39840d4809b220d0dde06982731cce063472b82c500ee392c0bd8e53052a0adc0c48e5f0da655ac254418d8312397c0bd8e530da609cc73380d3052a0b1403b8e4b056e009c01682f903d2091472781e3257636f49628e6281a70b140bd8e530312397c03b8e4b056e034c1ec8e690da655ac72d837106ee395c72a82f9223220d443d8e4481a703e4162817b1ca609cc73381891cbe01dc725812901960b3c26f8e631cae144c1b9836d031a39a472a88090da6034a1ecc2c502f6394c03b8e4b056e04a41bf83791cb6395412883b723890b160bd8e5304e6399c0c48e5f005e171416282cf09be0a547318e5701f2144c1b9836d0ce639a472a86d31f32514c1ec42c58312397c03b8e4b0b8a05ec72982731cce009c01682c5048a09447278e5b03c618bc6de8e6907ba4aec73192c50876395a1eec0f928f10b160bd8e530312397c1628e5b07ba0dc41bb837f1cae3954734809905221b4c17c941e87bb17141ee817b1ca639641628e5b0312397c1398e6707e6178417c91408bc305ec72981451c9a01dc7258063056e00cc9b091831caa0a2c1fd931f1ca24d9419890d71cad0fce36186d32acd0b160c48e5f00ee392c2e2817b1ca609cc73383b7058a0fcc73482c10ac21b2c15b817b1ca600b478e910487e70b140bd8e5304e6399c0a28e4d0312397c03b8e4b00c60adc09480270da60f748919103220a447c89a81a905f20b7c72b80170516476c2458e511cc612f483e8dbc87bb09cc73381451c9a009c016802f013639842ac8647196e03ea162c2731cce0514726802f01f20b1404d83db1cc10b161628e5701ca05ec72980771c96018c15b8129003e448c881913503520f7473483791caa46e417b90ef1b790f760c48e5f056e1b4c17c82dc858b05ec72981891cbe01dc7258063056e0dcc1b68e691caa1b4c04c82c51f3105ee1398e6700ee392c03182b7005e05ec07c837506f60dbc1be8e551cb6395c734809904a2137c3fa888507b2483c1f98e4f03c636f41ee86c300ee392c031817b06de395c26f82b706ea395404c837b1cb60944891911f031254e472f43f382f60f741398e6706ea39541be8e6901320adc1b78e5709be01dc725806306f6396c12887f5110a0f64891910901f204a400f802f241e441c477957d035236f48c6808e87bb09cc733817b06ea39541be8e6901320adc1b78e5709be01dc725806306f6396c12887f5110a0f6407c8129006600bc90783f287b3051472681891cbe18d4323890f1cc105ee1398e67028a39340a1814100ee392c15b8129006600bc14a817b07b239a48bf82c10ac20bbc1d8884304a2396ca9f867887b305ec1ec81891cbe01dc7258129006618f46de84bd24061b0c247887720ba0b9c1d893ef15d105ee1ec82731cce051472681891cbe01dc72582b7006617141ee817b0dc239a431e8dbd0362393c2f48e610bc2458a370c1451c9a050c0a0803323350f761ec82731cce0a540a28e4d0286050403b8e4b056e04a401983dd1b7a078c72782450c7a39a48bf82c105de0ec4881463d8312397c03b803305ce258c1c58e5687bb01dc72585c504e6399c14a82b7025200cc1ee87ef04a2396c01985f08c5f1584a3c45e98ab23f4a1eec2731cce0514726802f013639842ac83db8c8e19ca1ecc2731cce0a540a28e4d00ee392c15b8129004e00b4019802f1cc64aec2a98e4f01f6091408f8dbd03620f642e286730c8e398404d87ee87b3062472f82b710ea0abe25b8e5c852b009c016802f01fa0b3c07d85531cc509ce01982731ca60abc1bd8dfd04e6394c157837b00ee392c12981891cbe173c0a28e4d0286050415b812900660a54405887b07b6210c04c809b00223954730849107f61b0ca4b82ef0e5e0f643c443db80660f6a157c2731ca6)) (q (ReplayFast.packedGroup 6 0x3ec1ab837d06f20dfc7298e551cb60be414881b30d860b6489a88451f5e445c728876d2b2a473a0d9c1e31c9e05fc734837f1cb6091c1bc8e550132345472b837d1ca60be4032835709be06cc731876d222e21144209135119246e429d853f076e39847338e4b08b6220a0bfc17f0d8e397c3648e530d860b3c072947b05d10b3e0bf86c30d8e397c0d98e630d92394c0f18e4f05aa02349928f188367047cabf417f82fe06cc73188d51cca0b3c72982df1ca20bd462a42df8366398c0bf8e5f0a96397425a844d091621e486f82cf1ca60da416f811f20da395c16d8e552232464c72c867b1c950b7e08f82dd1f320be417a8e551cae394416dc36d23f10b3e16d821b02fe397c2a581b31cc6397425a844d091621ec08f806703c6393c9cf8e5506ca0b7ca5087f509be395c1b7939905d20b3c905839485bf4e7c72a91872116395c1a68e5105fe0ccc5b642db82fe397c2a58e5d096a1134245911f00ce1cec01281e31c9e01a403b802f0dce0b6c02a829700721aac3718e370f46392c47589e3219e091472b8e551cb6137ca7e42db8e7605fc3738e5f0a96397425a844d0916447c03381e31c9e3944a3882cf208a278c72b84df0ed20bfc4c494a106be448a167c1b31cc6295c728817f1cbe152c72e84b5089a122c4399129023e00940178e5528ea0a348d6836f0a9e39841ca833112e106ce0bf8e5f0716395c66f8e65129a05fc72f838b1cae12ec3b382cf03c6393c72e880d0d02447c73388951ba225ec730417f82fe078c727855d1cce15443b0417f804a01a403b81b302fe395c17c82ff1ca6394402a82970072117c4f3417f8366009423381e31c9e01a4017811d2366546c8d68e5506e2394c04c82912326396c032817f1c96091c26c83b71cc60b7c16791351be106ce012802f0366394c16d8e57023a46b216dc1b31ca620940f18e4f05b6399c2fc8e5b048e15a47318541065515a626c88ca86571da47318989130e27e216dc769004a119c0f18e4f05b617e472d42db8a9a1eac88b875310fa21020d9c02508ce078c72781b31cce092416d8e5b0656395c26f87690ad2445a195c1b31cce078c72782490a9a00942338069005e04748d98e5526c20b3c8178e6285b7153401281e31c9e00bc9538e5706e2546a0d9c02508ce078c727802f0366036412382431cb6393476486448367009423381e31c9e0b6c72b84df0ed215a488b88171cb6392c195854122fa398c73284d9036515a6032802500d201dc4228841226a4b2c16c94151cc20a24728845b00aa00e216dc02508ce01a4017811d2366546c72a83712232396c418885d117a15a41db8e591c96074416d4569a23220c442e882d10fe01dc017882f083a39341f790c90c6a191c2b48e60842b1d5410a4085834e02140d0481783c6393c03b91171cb639640e8913a8c0f078c72780770c0e074c8bc948a901b14f42589200900f078c72785e18ac2522a176ce5f1ca60d6c1678539071639a42ad85611cc2399ca2082ed0d96270a176c077005e09241298e4f1c96078c1768dbd0b9a21e443d90df0fba020c41981a90bc11fbe1248e4e8fd70e0c73485611cce019c1678539052e0a7c7288e5506b21fac3b6893c8fd703e4017875d15d51efe72b876d09be157c2ab8e691cc20ba414b829f1ca2395417f88388ebb094c12a92bc8bdb00bc2ae85ed06de19ac9f045ed8eba157472b87bf095a17142f785ed1c964d5446987d310020bac17483b106f6062c1288e5a8f7f1d7473284d1059e00dc225845b1cba398429d939f16f23954734876b1d4d1d762ae84d30bb6397425689c7008600c4730875d1cae0c0c3b691328ebb00bc33591ac8eab0fbc95a47298dc252841d88e5709be00bc9d28e5b0e5239641e58e4b29b23ef49cd47298dc20ec426f83ef256a216c3eb94d88dc306c4a64466b8cd6461a36ad28f1ccd19ae0908e4f024a398c1e6ce5907620f2c1e38e4b1d82396a162c0e5271a39443ed884700ee19ac72d83cd1c960f2c47282c5048e393a1e6c7d30cd6396c072938d1ca21f6c423880101ce094416283b1079a0f0c0c585c50b964eba162c0fd01ca0b1417790132aaa39549a78faf1c9d19ae072938d1ca203f41e390130c7b4a8472a45f185ee0d6c26f8077005e1f5c89a8083106e06a49aa85e18762067a289c56305ee0d6c26f86c3251248b473044a99cba010c26882f710ca44cc73087dd11361f4c40084d10c020bdc1ad84df138e171472e867d1cce17bc725935507e6396c43284a9030e3a0499e44a981b2092c41e8e4c87e7392c12891aa87bb07540d0819f0bb2179461043d9855e1eda1dac5550afd0dde36192c085db01dc01785c50b8e06840e78e6485b701dc01781a1033e17142f783b11cce1eac8cc866b226e0fbc31a82b6858b0184809875d1caa394404c8363008243e2160c36f0be10ade8648e4c852b130c9934273805e01b43ed8847004a03ec8d6837d1cae39a426f830308410896124937c831b39740218025095e15440378563005e03ec4798c2301fa4d3c72b950f00fe393c3b487190fa61f6c43e8847252a445c72d418981a6399c2a48e5f0a8a398422d8dbd0a72062426b84a70daa397435c84cf173a1a545d14189844a393a0a2c12518d9034e7278dbd028a034c0bdce57088639620a2c025005e05ec1b991c881a7) (ReplayFast.packedGroup 6 0x73c0d04153810a01ac0f4854302a639820f4c17b04e6394c1ad80651b7a0bdc26f81e78d9607a20a9c2ed1cc601946de802f221a0abc0bd82731ca60d6c0328dbd05ee137c7098e6906f21b2c72a9119106a43c443d87d3091a001c0a9408585da398c0bd82731ca60d6c0328dbd05ee137c7258e59079a1b0c1eb8e69098602148b485491cc2399c06981e707f20bdc1db8e43106243c482e87d327de000c0a941e78b8a172c2f48e6503ce08f433a43d782f609cc7298e4b05da398c1ad84df005e152c22c85c50b9e3fec73343cd9c9605ec1398e5306b601946de82f709be01841e68e690da6152c22c821b23064414464800502fa3dba1e6c17b04e6394c1ad80651b7a0bdc36591691cc23eb472a9119078743c43e988e285db11fc0bd82731ca60d6c0328dbd05ee137c01792c505da12f429e8e690f6e1b0c1e18e5501420de407d806b1c960f3448f80611192448c3c5921b0fa644d4002808302fa0b5a1e6c25107ae396a1e1c2731ca601946de817b05ee0d6c29e84df097a1edc36192c51cd211fc176807705220f0c72d837f079a0f5c7259265013e028c7268e61049e090c22a8e671c9e536c64685f10e3220ec440831303f613ea1ebc253246a399a1e6c2731ca60a4404c853d00ca36f425e817b06b60bdc26f806100ee00bc464912324361f4c89a85c501060b5c0d4817d07990f0e1398e530522026429e80651b7a12f40bd835b05ee137c0308077005e0f0c464912324361f4c89a85c501060b5c0d483b7079b068472543c38a7a01946de84bd02f609cc729835b05ee137c03b802f04a2392c1c782d7106a43c43e981530106001c0d481a10b8a49f21c7c2511c9605ec26f83b123d90da60328dbd060605ea1a6c7d711c509ce0bd80651b7a0d3407c827311c50d36036802f069a398c8868e61071e0da472f438f869a398c036802f0aa20e3a1b4c34d1cc601b401783691cce154c1c7c02501f50e2e1af838d0e7a15dc1b6c51b09ed0da61a68e6300da05ec26f80651b7a00bc01280fb0aaa39a4363835f22d20cae1958e58869b01b40bd838300ca36f401780250606134c07d834d0f7e397c1c58e690fd615842ad82ef1cce39841d8875d2992173c1eb85cd000621ec3ee82de869b01946de84d302f61db4181834d1cbe126c5d0434d8d8601946de817b0eda0c0c26f838b1cd2156c3ab8e61233e21e44238ec7071e39541988e8a865743841298e4a85ff0f3472742df897a516a145c56309923b3c899844f28b61cf43e9886309ed078eaa78e4e836706a40cf417fa18e0ba2042c4c30f6d0196145806505be395a032c28b03661b0c0328e5f02fe39a401281e31c9e01a403b802f09be0bfc731855501f639741ab837d06f20dfc25a844d1ca6395472d88d505f202641489119048e39948c18835243221ec725848d0b8a021217fc28b02fe39a40128069005e1db41a6837d100e03ea145c1b30d86019472f817f1cd20094034807701ca047408f8e571cc614f425d828b1ca60cac17f8e511cb2015491d8297078600e48bf844b08c239742458e61223e52da195c11f1cc60cac3038e4a865706cc0bf8e690516394c36b811f1cc6047472b80fd01ce1b0c0328e5f03c6393c01786811cce0cac1ac835d1caa396c4f18f9b07a23fd433c432b848a12ec29e8067065621c4464801109150cae3b6884107190a2e0328e5f023e398c25d853d023a395c07e80e701ca06cc361802503c6393c78e835b065506ce0328e5f004a078c72781b31ca61b2c14580e501ce03f408e811f1e3a395c731835b0a7a12ec195c6071eea270a145c1b302fe39a401281e31c9e01a4017832b069a0a2c72b434d9ca601940bf8e69004a01a401782f9069a03ec2aa82ed1cc50d3617c80651cbe1b2c0bf8e6903c6393c1bc837f1caa396c88c906b222d0cae0328e5f0366394c365817f1cd200940f1806900ee00bc16f8e570eda0be4731855501f639741bc837f096a395472d88d52232399441a921910f611247258fbb03a248f216fc17f1cd200940f18e4f00d200bc145c14506e6398c2f080fa836705fc734802503c6393c034802f06fa265c9cf938d2942395472881b301f6078c727817f1cd215542f08e62836702640328e5f00ce03f408e811f1cae398c1ac833305fe14f464b406582fe39a40d9828b00ca394ca3d8b7880cb05fc7348d151cae06cc08f8e630eda019472882ff05be226442384df06b60e32032c28b02fe39a468a8e570366047c731876d01ca137c2af81e31c9e01549c68e5300ca0d6c17c82df1132211c88b88171cb6392c122952314de12ac0478e610b8a06a429d889085bf0a2c0bf8e691a2a395c0d9811f1cc61db426f855f03c6393c16f84a72842547c34082cfaa62392a145c17f1cd2345472b81b3023e398c3b684df004a01a403b86c30dbe394c1ad82f9059e2114424913511360b64144828b1ca2015401c82df88b6397473084c712f50b3e1678e5502fe39a468a8e570dbe394c17c835b0d8606cc08f8e630eda137c0f18e4f005e445c1c48e5b066254dc16a8e510d22520a16ac05522d90b3e0bf8e691a2a395c36f8e5305f20d6c36181b3023e398c3b684df03c6393c88c9135108a445ca1e88171cb639447258055048a548c9b0808f03521d420d9c17f1cd2345472b855f004a078c7278069005e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21400381211c9e0494731817b0bbe522a003c17b000e397c2f78e670bc63994a21817b000e397c2f78e670bc63994042812302a5001e72b81d51ca60d6c0328dbd05ee05ec2e280070fa621c487881cd0d960b6400b848c839b001c3e98e5703aa394c1ad817b0b8a01946de84c11cca1b2c2ef81cd1ccd001e0328dbd1cae075472982f7010a03f403b802f000e067c0d48f0d0105001e0328dbd1cae075472982f702f6171404280fd0762001c73385df1cca130458a400786b601946de82f7010a15240f382491c9e4d3ca2082df106e001c93e883483cf021407e81e683ab01dc01781d52816067a0eac17b010a03940cb81d51cbe17ac2f9934683ab05ec0cb81a91cae021407e80e500ca36f40ea87d314564f220eac17b032e06a472b85c5010a03f407280651b7a21c472c8e8703aa48ec7328e5105fa28ac1bb82c4839b1524438808501fa01946de8061091e124425e8011269e1fbc46441b38d86123a0bdc08502f6397c03b802f034e0684a7881a901ce03940d98e53039a1b4c16641cd810a03f40328de51b7906ce03b802f2816069a0bdc077005e0684a768077005e069c0d094f103520ec404280fd01ce01946de817b1cc64d3c0928e4f03ea395c1e583c9079e0f147298e5b18260bdc1ad82470d864d420bdc1b302f6395a0d9c0651b7a01dc01781a1034e021409094f482f701942b18077005e0684042838329f2049a042c17b09be021472f82af036615741958e668367021472f80651b7a05ec1398e5305ee0abc0e68e4b04a2396c017824b1c9a027c03782531cce491c73481b31cc61dac99f8e55056e0d6c26f82790fa61f6c878884722320e24a1e86c30662394486684ac839b0adc0d98e63039a021472f806f02f609cc729835b00ca36f417b8077005e069c1d882790fa643c48dc82d705ba395400286c30142271c07d8e611cba0de41458e6884f306cc73180651b7a05ec1398e5305ee09e215bc0651b7a05ec1398e5305ee06cc731802f010a397c03782b71cb64cfc72a82cf0d86446487887d304f10b3e15b8e5b055e06cc73180851cbe01946de817b04e6394c17b84df059e392c1298e670bb639949aa84d10952020a167c1b31cc6021472f85e30bde399433e8e66856f0abc0428e5f04a2095416742af8366398c0e680851cbe01bc0bd82731ca60d6c0328dbd05ee137c01782af1caa028472e8043099207ec3c587db0136211c730855701f60de49918e68855f06cc73181cd02f609cc729835b00ca36f417b84df00c2026489187d704f339740fdc0430992516a0d9c1cd010a397c037817b04e6394c1ad80651b7a137c030802f0aa206cc01280fb06f2395404c81fb069a448a0fdc1b3010a397c0378551005e009407d837f1cb60de472a80651b7a05ec1398e5305ee0e0412a824d048e0e3c2578e671c9a393c8dc90e5244506ce0428e5f0aa201bc0328dbd02f609cc72982f709be00bc15781b307024cfc72a8e5d008607ec44087d7226a01ec17691b883f70abc0428e5f0aa207ec36184a7089609e47308e69005e01bc0d98381267e395438e81cd09ee146c9104291848a393a0fdc2791cc239a40428e5f0aa200bc03782af03660e0499f8e550e3a09cc7298291039a05ec1ad80651b7a0bdc03b9119105a44a443f831307de15ec28d84f90c6a07ec15b41b384f2398404d80851cbe15440e6806f02f609cc729835b00ca36f417b84df005e0e2c9b081b30b210e2e0bd82731ca60d6c26f82791cc2026c0328dbd00c207343fa88851cd24b2c42080851cbe154417b82af0d86129c225838a836707340bd82731ca60d6c0328dbd05ee137c0308077005e460c882800507620edc87c81b31c950e0672d8255048e399c8f88e4e855f39a40428e5f02f609cc72980651b7a0bdc26f84af09ae17c4422842084f339a40e680851cbe05ec1398e5306b601946de82f709be09e472d82af138e29bc25784d707e63a642f782551ccd0abe139802f010a397c037910d02f60e0c73482790702396c0e68e5306b601946de82f709be01dc36182af095e524c24e8a0307e6069c38a87a3250e2a6c83b42af84e6021472f817b1cd209e472d81cd1ca60d6c0328dbd05ee137c82c85c52ad6392c2f185ef1cca399c12a84d51d3109e60428e5f0aa207340328dbd02f609cc72982f704f107360428e5f00de05ec1398e5306b601946de82f709be00bc29c81cd055e0fcc9aa8e5b267e39541e18e691cba010c03d87d321e21b2488c43c38786399c0bd82731ca60d6c26f80651b7a0bdc0e682af07e6396c0428e5f00de009492343c382f609cc729835b09be01946de82f7039a0abc1f98e5b010a397c037802f0a7e15342a28e631cd239841bf910c855f14e40428e5f055e399c29f8e151cc50abe8be8e69039a392c06c80851cbe05ec26f80650bb639741578e6309ae034c9129366855f01946de80d9010a397c0bd82731ca614ec2648e610a26271a0e6c0851cbe01bc0328dbd02f609cc72982f700ee00bc0e6819f03420ec42f78e670a7e15342a28e631cd2398488683791caa0f0c8dc41cd810a397c03b802f29e2069c2f185ef1cca399c72c81cd02a719fc727408580ee00bc15780d9010a054c2e281a129e2069a176c3b100ee00bc0d481792a950abe0328dbd02f6137c1398e5306b60bdc36583d883d3) (q (ReplayFast.packedGroup 6 0xdac73c8e6900f61f4c7a48e0c801f4dd471e931e801b396400083671cb60d6c8a04005800202140908e5706ba396c1ac8e5506be39a41ad8e5301b6001c72580651b7a000c72f80050fa654f42e285cf0c5e399a002c0850242395c0018e5f00020d7472d835b1ca6520487b400380020d7472d83591caa0d7c734835b1ca64e948114001800e021407e80e100ca36f4000800f1cbe0014001934f29ee14fc0178e671ca6176c1f99260800b020c72b80651b7a0bdc0028e52800700040328083010a049c0068e611c9e003c72f80071c9603946de80d31ca6000c3e9880121e201cc0c681891cd101ce82c8a6f0b8a1b0c6fa88ee801b001c72580650a8e15140064003800601ca069c003010a03949e480071c9601946de81b10106395c04280fd145618f43ed88470106395c0018001001e397c04280fd2046108473440058106395c00080651b7a00148ce4083800203640038e4b010a03f407380e501be01946de81250242398c727802f0362394c72c84351cb63c749174003800203640038e4b010a03f407380e501be01946de83b10006394c04181211c9e06c478e90e8810700041d880031ca6020c29f8e670ac6003c72f80d9000e392c04280fd01c201946de8e57024e0bdca7b90e90bb64d52041c0071c9602140328dbd1cc64d3c0928e4f11da395a001c08500ca36f40018e51005e398c9a781251c9e395c17e8728805f003c72f80651b7a14fc2a08e671cd21b7c2f64003810a03940078e5f000a0a5c00380651b7a0ba40018e570dbe39a42a0876922fa4d3c9aa81ed1545003e0038e4b010a019429e854b0a92398c9a7800d9cd2034c7334005852e021407280651b7a0ba400183031cad000e04280e5005e04947f48e631cd214f436f8e5e800300340008e5300064e940328dbd219e442a001c00d000e392c0328dbd000a001c72580030522021400180071c96092c726800d0002394c00781531cae03f40328dbd00ee020c72a92a121ed020e1419374800700340008e53001e001c725808501fa01946de806121f2000c02091031ca20ec40bd400f810a01dc04c80971caa393414f9375263e10fc71e4001801a01946de80071c960004002ce59036243ea000c00f001a001c725808501fa01946de81cd1cae00043ec87db249a208c4238e4f070e0914208912e8003003c04280fd00ca36f403d808300020012041c085000e392c1228e4f269e03f40328404800b073472b800f000e392c04280fd01ce01946de80611192448c87c8b670fa644d400285c501060b6425784830d8612ac72f41cda8fe00320a9c0071c9602140908e4f048a03f40328dbd00c2532c87c400f91d200360038e4b010a03f40328dbd00c2396c128800f1cae04940908e631c9e06c40068e53076e054a006c00f1cae003472d80651b7a02140038e4b0242393c0d881251cc6094407e806113c63954a7e87d71d41003e00680651b7a003c17e82f7039a394414b8e52801f021407e80651b7a01840038e4b1cb6094400788c90fa60034039c0731cb905ee14b808501ca0b9a039c0651b7a010c0bd400f801a396c0038e4b010a039404c8001001e39540398e51053239740e6817b0fa643c40f1923b1ca5078e1db82d6839b021407280651b7a0bdc1738e5282f7021407e80651b7a01dc01781fb00f64d3c0f14073801a001c7258e5b00ca36f417e80731ca60edc4ba4073ab16003672d80731ca639740bd800d00020ec40038e4b04a2021407e80651b7a073472b81250242398c72784c903624e6c03e41cd82f6025c726800d0762001c7258251010a01946de8077005e07349a78e4f036206148ab8809043e217c10a41cd810a03f40328dbd039a1f6c423830303ab1db41c641cd80ca4acc6de417b8762001c7258251010a03f40328dbd00c2232489187d3103a44240e6817b120d07360038e4b04a2021407e80651b7a018403b802f1cc64d3c0928e4f1cae46549578e4d2a2e44ba0bdc08500ca36f409082fe80e70ec40038e4b1cb6094404280fd00ca36f40308073245e0bdc72b81251cc6054e4308085024a398c0038e4b01fa01946de800d056a0612039c3b1000e392c72d8251010a03f40328dbd0362393c9a781211cae0bdc72e804303f613243c587d3001e43c416b4007810a03f40328dbd00c201dc017817b0b8a001c09281211cc6393c0a9887104e601ccaa781bd0dc239647328e530792178c72d8e5f048e0d9c25e905280e70734729807304e6054c04280070242393c07e80651b7a01840f382f31ca239641e48e5b048e0d9c46480991caa07549b24273810a001c0928e6302f614f429f95311cbd079e0e68e5302a643c403983b1237239540bd87a5010a001c0908e4f024a398c072839303aa29042ec948283ab073472980730762054c42b8085000e048472783ef084a396c1238946839b502c039c00702f602140328dbd00e6394c33587a1039901ce04280070242393c0bd80731cbe0494a998e6280e7054c4388085000e048472781251cc605ec2e280fd00ca36f403b84bd0a7a4e0c2e6848f1cd239843618fad1caa0d8443a824900e61b520e6c15310e2021400381251cc605ec2e280e500ca36f433588eb0d8639449a391510bd60a2472f92172699054e3e98085000e048472781251cc603f40328dbd02a639940de875e82a7) (ReplayFast.packedGroup 6 0x265e0508f729313025c8ec49878cb2195c69348e591ca41424bac40f081a2c820a8c2ed1522054455d49658a8252c24b1cdb51b761bbc6d549618c2a35c239cc0ed0a1a193c32892470f061ce24a6c7830e61251e07a80e3072924f62e585cc924712dc491492d8b8a550c3068ad28d2f1b1434b4923a47e010c7b3490f90b646d42e6490baa862bcc30d8d2492131e043c286e4920f166c0b348ed84c60862475c5950c4616ea474c55b0a212396641947691c703fc9dc414b91c63ca40a6814b1945238e5738a9302a22af23b8d4fb0ee1235630a8d6e86c70d9c1b18f7e91a701d4a2748cda922101c2078b36919704f48e648bf8b1a19942e848bd9952101c68048ab8f261e34670489984fe1e7c67a41e38cae159c0f1489196c2366a441c15b02c600e21c7c7a1071d0dde1d18376894f090c253487d84d2538243cc245216521d63cb94ba90cb140c5094861820628ba42ec10915e91f1e2a087c6900f00cc403483f849a20fa42dc54328d11fa626b87e89093147440243b5824a0ed236ec53d0db921161a395868077077c01d41e984b207a2421c1c513ad21063568a42907b03fc50e4839807a37ba41bc6231d3920d62a788aa83b3156c0ec4689835e1a22333c5c70ccd16f611085bc90670fac49643c5846a0f121c1c4dd07050f2611783c890630254506421d84be0872417c10d1f5120b62ce9242904b0e8c61d4817821a4aba403c01f18b91fd635294088fdf0e84aba47eb8162529a3f4c55123411f1632e8d2a8f7f1cc439b855f1c3d1bae08a86ea853f191c14f47bb80b642d23dbc24b148d09f613e84488ed70cdc52447618c8e415a3afc3790e5a4b923aec4d724411d5625a909689a31dfc7df41e783ce2ddc26084b9096638ea0f3c1e709a213342628e3e89a33fc42688e3883cf079c7f9475382ca057461f47518d0a26c431d47298caa4a4a38ac65d28751b5636a8ccc8b0316044bf47078cb250ea139c25d04e50df6350942f0dc60df4a4d46f985ca526a370c2e305511b56665870f1705079e0f38ffe8d8b1b146d887491b6d1b1639f87411b5d1a5e6da8dbb0e7a36e2348cf551dfe06c4718467b98ca067a335c7370c8b1cc41bc87628c7b3a547cb462f8d42557a307c5fb02661c9a0bfc3e307ca0dec0bf46079e6e3b8c0d88e068bf33dfc1fa8f8683fb13c40fe87208be73a340f545f1884a0e7c49445ed880e30222f0c53d0ae1164602484770fd202a22bdc61d216d0e2e033838a8ad301ec3724513a2ee0afa26fcfc31ef20bc47d044c38bbe276a0e6c37f04d208ec0e68433041a3e6a0e6c561039a036a1e8c407172d0f062038b92839b08ec11f8135084a3b6c26f84c3013e1e9491a8acd252e3fd41e983d114da0f044b081cd093a41a40af805300b606349768a7115462a7c3818a9689f7268c66844f982ca3f6a26fc23b00de01b4134837f0ac244fc33c820d08661e946ea44d58a7a4d5a261d3a9248d12ee0d8824523d512a60dc9212894f06dc362400f8a8e003a247d27f0949120e29e89c288cf1cfc64742d5868a0b5222fc8730faa1224067807c88b30c0435a808128ba11ea210c54f0a21101609682d287f315149a543f38476015c11c43d980b6016411e43d7827253921e7d1d1191a0ff21e6c6b924ae1a9481c43cb826a085a1e4c13504ae085a1e2c1150787015c061438f8c4a474a006c00d0df20e3c38386fd1b390e3e37c8da70d661be434b432d806e0c9c19683791ced0e361c6838f1bd60bcc79a438f85fa0bc46f4438d9e5a379c17b8f2a8717425c2a587c4871301240808223268207fa1c1c1df13a5023e02a808e87030c741a94377aa421d34212813b273e0fa21b4c193073e3eca1b0c6a91e250d362cf84a30bf50cae7458f2485ff00d4011816685db0bb40a6814f16610bb65a0814b19410b7e631856b18490b3630e82cc85bb153c296851485b3028c2ac936885af195c64a42cf80c6019c74942cd8c1a18546af42c59df23afc0d68e2a8583324c6cc42b78cb236ca15ac2571ddd0abe2e0862c84f309e4573860315e50a7e131911a8523098c864428ba70e0a2c74881bb1bad0a2e0da81af1b9109e63098ade84e7419433c42158efe1e1c1f141fb96f21cca0f6c35f2221079e5bb84c91c81078e2788c9f1cdd07362ed855d01b5063653c9166831313aca18417b882e0e740be860f188d054e0ac931081b709a433c40d7863a1cda069c5070e6d0216297853502320302041c0bb0a6901ee3c2877d07c101de03a8cae80e70dfc9b64065826a1eea01dc05324d900be0879266801f113c9a1400d9a5a4d8c7ac8d40800f1d6c3b1855b0e6d001604e80bb2195000e28092b08003003c1d8800d1ca6001c7258001010a000c4758e5127ce2eea001c00f0762003472980071c9601946de80051c9e06c400080db010a03f472b83590006395472f90130d863792007c00d1ca6001c72580651b7a001472781b10002021407e8077005e395c1ac835d0006395472d8e5f053e130c57a800f0fa64774726402f801a394c00080071c9602140178e5b007639549f38e51052e0b0201dc02f1cb600347298369000e392c0328dbd000a393c0d8808501fa01dc14f800f1c9a472c01d80411ca20d1415e402f810a0494731800d1ca60da40038e4b00ca36f40028e4f0362000406d80d701fa))) (q (ReplayFast.packedGroup 6 0x386203897700ea038203bc11100ee017a088c0ef158200a40798793029223f442583b1095e01bc036806b00d2009c00d891f12fa060c498816d07da053c1628ebd1d223aec75a8dc91d5e539c29e8179009e04441ad878a83072bac077414980de01a4a9787a881e700a44c640ef97d600a601494ef066a00a43878a1a81c301b4035839f084a0fa2014c02900ea52f402f402980be00a4037806b01c2468c0778027003605a4036806907da4f946e482fb1d5d03be037806d00d61e9454d8a550f0e10e41f440e1805203cc3d2814901c203bc1438655289218047f393e50306009c00d816912ba24ec1388dc0830701b403592ff030625444b6890d12ae104ca1a4183881e42fc499414980da01ac1f584d1159903ce5758029004e006c0b480e101de0a1c1f6892f1d3e2cc2078c3ed089100a601480f10292017c13680f301de060c32a8677041a54844ee89eb071a27ba0c1c26d26ba0ef44ee89eb13de27843c686590d9d052602f814900520a044a7814901e200a41368a8b0f2628f4367865526ba298486289d4829303c4014828104da0bc40a48a370c2a0bdc17e935d14b6060c51942fd8f3203cc07786550cee1a1c659820d1182104c80f83ff0f5a1e145398a8485ef03cc077862d0cf2292c1c2865d088229e20a4c02904da0a0407882f1205a187448188c702920bdc02f414984da052217bc02904da0a0407882f10c3a40b448188c7146623f444f806f00d64d7451682fd0b0616cc0a789c485e31e644a4893b0d9e1954242865926ba24fa078c029050209b417b80f11276253c1c68655090a196449f859d05e10e363c686ce81e30bdc014826d0c3a0e3451e857b1206231c343838d005228f421980f113b90e3617b802904da01bc035839d086e1e3436786550cb210cc4f0838d0cbd0ef6037806d00d60ef221bc61d04da27bc219868725fe053c4ea443380de01b40358655077b017c54d87a514aa10dc2b2439d85ee1874014826d202e240c463868d0ac601bc03484e281e31954037806b0cb203c420b89fd13520e362ce82fd80ea17fa078c6590caa03c407783b108660bdc30e802900de01b40348b730e760bf44fe89a920123f7c946950313fe0b4448c898f1c110bf617b861d16e61cec32c901711f6214432a80f101de0ec4219879300520a04034839d077a0e3463089c30c5a4a347ef900905f90e3601483b127790bde0148445005201b403582f713d610fc1ef42f7940e2a2c07880ef00da01ac03483b1082e10cc7c38e2505ee111c4fb4385946e252430a8a8b01e603bc3168679149619747f041839186227c29589ce8053009c00d802915d6017c0b683ed1d3e252449d89351bb2060c4a742fd80de01b437f8a530f421ba2178c06f00d617fc3d086ff1281060e80b88fd116a01bc035823903ee560449f94390b3a24dc37f90c1128219546e5402995d6009c00d816d030603cc07880e100da01a400d80290afa4c441ca8b208307006c013816d047e017c5fe807501e603c4077806f00d600a40c182f105860d243a690c90b3a295474092451eda2abc4d586ff28b10bce21c89a085e301b403582f1088610f41ef42f18b8a03cc077806f00da01ac0348a9116660e341a7843907d21e1c3c2839f26762954a5586351d021c6433586c32712380426f8ee91f0a383c08884d48307006c013816d047e2ff402f807501e20384037806d00d600a41ca82bd018a060c17882f307d21e1c52a8e810a5d0bce212899285e301b4034838505e637141788dc685e70bcc17e8eac9327101ca1b438580da01a47548dc305ee3aaa0c1c0f101c20e54036806b00d2006c0148933057a0e140c1838c870b272c1c28992966701bc03680691d0a3e0c70e82f11bfd29ce037806d0e761d04a818a729663103c4994b21857a25aa58ac6350a21234e469805e95eb02fc1aa4aeb80ea01bc035805f0c4a51248d14ae9819601f256fd0e70f6d2b36037806b0c4a4b4a560c62100bd2a6e037806d00d6134452a4a9180da01a45314a7980da01a470c49a78506269a53ac3250805296694d813b2642097cac44a578f1e1e4c5c64a518f0a1e043c386e917e63ac22f9d3210be51aee35382970d752926029808c948f027ca4e4a438aa215fa385c40717fd1a5638586951ec234bc3898bca8e1729046a0870b17b929067ad8f610e0a2e8a517c6591b19280e2918049096211344068f6508f1062e501818a897f37e400884be8c87190c2ac8cd2905f15044174a1d8dfe2872515cda31af2362c7378d4a943313c4a5a48ab8f2222aa4f3d0150b810b364958eec84f30b3413c46d99b56369c6d293d51b191b5e14b86d70db24ec414b805500d2422c174818f058603ac97d89e68db31b5c36c908b052e32ac1f58a18943b342c2038cc494334b1c4f34a1380ce152c8904859910616fa211c24d08460fd442c8811040128362d7804d08f5282e3c48a058b4a168c01c49df8c262ec236cc29727611b5e02a90ef01ca4e3414b86d90dae279a36cc6d913be015487780e5140a4e3236cc05521de03949c682970db2279a40bc09b102d281614b8f6d0585280e2a5942693f3035c2ad92f093eb016416149f38816101c59949e99aba36143018d6e93af35e432e8da89387282c71249c1863a0d424ddc55b140926c608884c72959268e36e92c32515) (q (ReplayFast.packedGroup 6 0x4e7c3a68b37241610b621682e8878f2bac9cf83e5225a0f1c5999399271a1c345a7caeb0e9a28745a78fb1155d2d3e50e8b62955f2c8437b8aae96671b040c543e595d61bf40c586c127320a5c65586b90d4a0f945998b4f1337066c4cd4b4f8316009449b82bb169d2d8e1fe8a4a969f2bac9cf874d166f292c50ec70f14392cce0c58aeb0d720f9435286fd1eba063c65691ff003e07a42244b3197ae1bdc5ef4b21970a1c4e2078b1a8e1b039407c857c8dfb1bf45cf8ba10dfe34d237ec7130e1a1bf45e94b199aba1c3c51ec61314792bae9dd818a95c7007c566c6c1140b4b5c01286b90f061df450241fba73e07ea560c9370d7121663138858885b0dbc1a7419387d610b40c983de831f00941f2818f126d2abe5c08a9b881e2c62548d51906a1216696b80250d721e0c353885887cb1e143be83e515220f8a472c6a511c92a4635d8caa9517184c5704a85a72a0d3a53cc613175d29ce32e8c6894b7296c5e786ff1b4129869fc83de94b71bc43848bd694ab16746264a538b2e3c0a525ca4b080e10345b14a4b96ea10245af4a4781c6039c33b42e5873e109401582e48657038c5be42e5aa421d34a6a832a83331e8c1f083e305ca06649f14a3f8b2e1e222e9d1f30a6d17461de893a830b08441ff41778c0a161484281770ba2174c0c2905f0ea907461f081d107d128f63058baa8863015c1aa442f885e10c407d4a37817a40e21eac78707aa17fa516c5bb1437166444185c29417157433886790a67098c32840b18a66192c0588950870b0e7c1c249f5869e27d41a846e38f06179c3714a078f1a19646344a058f761702247c551091d280613480fa8317062c37a4773a18a101c6c88fc51a15062e3b9818b0e121c0434a8a0124822ec2500c18b0e021c2450089c5163528060c587090e021dcc34a8a0115464c3c2038b97084a51ac5e190c50f1a2f7a500c49d0f4a065c312838f07d6538ca3b859d042a3e6c37149ffa87236424fec56106e603ea3b9c9c50ee527de1cf842529ae54823b9c18b0e121c0458d8bb7261e182c3c887090e021ea447d901f17be451c2098407172e5484a3581f70ee62f0a4f7c61d0c162bc2373c3730dcd270e66084071a1115a63d1837106e615a21c2c38507fd24a61cf83ff13b60fa20c5c929138632f434a8bc70d8627bc24e92411ac6184c0c58b0113ee1e346d4418b8b8a12bc1d881a9032e1894a7183eb05023bec7ea86551ea236a4122818b16d127be4948cbd138635e44f7916493ef101c8628d051f8a362a4f7c39f13d60ffc6d4841312cd27ae0fb820d0ee6362a4f3d2fd02ba00e2494c9290e1e2e4c203930e93c3057400d49298e1e270c1cf84252a4251ac0fb8bbd0ee62ed449483eb13c127763c6865913b924a6387892913c32f3c54f878d0cb218744eecb690ece31a24eacb4f081e32f2412c8251975273e21680fa939719743058b68938b103c98749c3a61e103c4d5cb4f0e1e2c5a4d4cd630e1e2eb24cfc59f12911d462c38750932f04d40b44993881e1b524c7c401134e20ca470c833125d17f614987570eb220cc47080fa8bef17f42fb84a314dd1dc605f823a861b0c342038771190926360a3835a8ea319643a849838eae1d6407d497d8eae50142ab92b092ef163493a4973840a24b2035c06b047925be18d8736861b0c3467d401b8036279a4b6c01b132d257600d8a4692af006c505495180362812166c01b0599216600d88588f77006c3dd48838036220a39cc01b0e711efe00d87be8ea7006c3a944f9803613e216cc01b05b10f5e00d83d6929f006c61f49498036310a002c01b0009250600d910c828b006c0a24073803601ca49fc01b210124ee00d8c448de7006c379493780364bea49ac01b130524ce00d94fe9263006c724492f8036329a496c01b277d247e00d93a68ff3006c3fc491980363b92485c01b2195234e00d90a0905b006c41648338036267a3f3c01b15c51a3600d8bf88cbf006c611464180364dc22c4c01b2af115ee00d95008acb006c8d944df80364daa268c01b267d121600d92c88883006c95d44378036491a219c01b249103ee00d80fa8073006c01c43bd803640521cec01b20310e3659e840f19150e164ed83e286b702fca18823d09d6190219ac0f501c60e54419430d99ee1c0467c42fd817e0d4a17bc4070da90bc618e956101ad0b2e00d820d183e143cabc42c580ae1702153c2cb0e350a2e3c3871a82f305e41fd89b8830715848c241798a0e034c39a86a9246904465008edf0f0604420a4c7a10c61044628380d3147e193a079cd1f054e34c2077c0770f1103861d3816680ef006c8f34075925a242a037c60b18d101b600d9335045a0c64502406ba32e08fa034c01b013a53fc0b74047808e0cec14680a70fce0c3202fc133034100a661a81a0804f113423b401b80be00a40c18beb00d2009c00d858902d901a6034802903060382034c029030626345f5805f00ee24c430e80690c4225f4037806d00d63a7c136843b07be25cc3c9902d0d9e23f432a889f00ea25bc2ff85832a8901a60358069051611046bb407780ee03bc575942a81df01dc2b1802900d601a4013801b01de0444079893102920a2c469816c829325bc498802700361804560816d12fa3a7c0a7826d27a1044601480e192de03841f64077805225bc03b802912e6) (ReplayFast.packedGroup 6 0x1c4c9878b290d261c245ce8f3d16aa160c40d41c185ea0b0437e8713197a2e842038d05050207045a78b77202e27ac47e889f116a42a45b38605028e50e49888d8b0cae28aa0e0c177214a12745b18b6714a2405c6d488fb203e07046c5935d1756304217ac2c10dfa1c04387871317422f24987840717260a041ad8bb516be25fc47e8903113e22d4463958f13521614302814705ea29e21adc70f0e0242945908bcf0e7e27742c58b6885eb195c1ad92a517490b1e1de8f3c85831bd43c986fd095e1b0c389930f0732101c2ea8b6d0c3a40b447d8851114a0bd45bb87cd02fa1f2c84e8b67077e104c16383670a521c245cb82c10e52120a294cd051b1627ac1538c11252610042ac948912110bd681688fb10a223f444f884b0f2605dc24e852914a22d9c50e852b029e2f2c6828d8b29ce304417a89528bab4c3c20383990e261b0c3c986fd095e1c043878a9f170a2e4c81688fb10a222943918bb50f9a05f43e5909d13520efc5de929306ce1752391c70f0e022a7c81688fb203e23f446c889f080e2e4c5e487930dfa05dc24e87a10a522f3c5d38b9f0e452eae32a92e88bab1954241458b8b162ef2160c7930f5223ec42886c31aea05f484e83bf06ce0b04241c7a91206231c47d88a518d21a1c2ea810f04de120a391cd611b1e3624aa288c50e7e3fdc2c187750caa1c8c20985ff060a3c242004ba78e0214ac4ee8d66974300ac5024b9fa6ba19544624b8b8e1e1c040bb8b8a973b42943894b858c3a2a7a5c1c73f10e92e0635584970b46385a4cdc99b17bd2df61a5931296f32f6437f8dac96ef2edc3848d7896eb3f745804b6d95461c245804b679ac61c245d84b6393be184c3848d629653368c3848bd8960f2c1c37f8aa2963f35fc37f8bb695232a445948b1e8e271c4c4eac9d516c524fe29b852f017a02dc27f893e96c74eec98749d58e26103c4ea8701277626aa49fc833127d27564ea93bb0e252ca62048b2880330064437847a966713ac3924aaf82ee2ccc5c74a9b82ee0b261648ce28e27160438986f70e1e2a6a389caaf0dfe1c4a5afc60b17692d563058bb696431c0430989a893ab27543848b20969f182c6bc4b378f221e4c66e4b338dfe33a2598c3bd12b6059c00d4aa18c26182c6ad45898422162432787871d9916261088650841f00d400f892f0b120c5410780fa832b12743128aa10f0e065476691a28d1745243454b1389ae1192093c6f115d9021e043812696232cc4588840d16252cc6207841116bd2a2e30e8a8a8a534294294460f97e2302a294c7a1093a18842ca860f0a512cb634f83ec940b281463a840917cd2a863d0849d23a90eae1d5839c952310442058be28dfb2a8437e43c795220d3a17cc2f9078d2c8e30090a300e92856591840d142917ce8528161050208fc2f9823896472fb42048c7887730ee470d4aeb985a3c5c7154ab3881e2dfa550d3bb0d290eb61d690c294f350e45de4a1d829e185c3d4818f11fa1ad444f9454940b101c2068c0092572dfc2078b1691a704cca4c485984ce19ca216d39f08591dce23981688317062c37f8d688e1b016402d823e8daf00e449b892a8b03561453c44ad9c421b040ae8a04878f2fa4204841118ee00ac59642f9881a101c2078c0300562c8a15bc6130c3a2b920c7c7a911fa227c42594d3075d062e5d786f7176105de57586fd031605dc1e384ad0e1e1bfc15b860b0c3a1b046bf8b07031e0774294418f8dae01546d9818f20fa481492090ef1afe047c195865d1e8e0be47c944ad82ee2bac37e818b10b2229c30e82b7878e05dc59986d711a5063e02a818e82ef2bac1f281770e1e1bfc50e8db3198a35a41cf90b7081e2d5415b8fc51b210ade6d982b7199105de1e38b3300aa05dc87780e520fa47cc36b8aeb07ca062c92b84ad08261c3469d8351149505de1f583c716661b5c57583e515421c3c37f8db3198a35a43c6840f0f5228745aa88fd11f6227c45281770ee62c1a0bbc78d076206a45598d7f0cba259c4e58581048e05da550caeb078e2ccc36b83e50316495c256841300f61ae253ccb810dee2e124cdc6ff1b650f1e57586fd03160f1c30083e524824b5c8ff43e587ca277c37b8a7887cb1c3c37f86131ad10f1e1e38b3307ca234e4698e210315234e575818b004a016c4cd8a1d084a234a4cdc05b0316495c5758025095a104c469c6b90f0a1df4598893687cb2bac9cf874d143a0f92453caa10dee2a8a1e3c18b24ae0f1a1f2c3d10dee2e521e3caeb07ca0f1c38786ff1b6633145838d690f1a103c3b98b54878f2ccc1e38aeb11a62cdc386c39f03160094386920b05761ae496b88a70efa0fa2386caeb0e19234e5758b3715d60f9459983c70dfa062c01286b90f0a1df435283e914960aec4cd893687cb2ccc575818b004a0f9438786ff1b6633143c6840f0f5228745aa88fb0056407c90582bb25ae234c4858fab1afd0f9657583e5166f104c256418f831e1ae21f2c3c715d61bf40c583e50d712cc609983e8955f2d542078cc48e1b00ac55744ad96622dcc8d7873f0dee2f421f2c7850efa1a9462d8cb123fd0f1e1f28aeb225a062c9cf870d052e2de40c082e901f232ac9cc83c70dfa13a42718aeb03164b5c25685d70bb62d3c3a6950f143a192c59b86f707a30f445c24b3797ae2f445d38bbf2b262eba386c18b15d6)))) (q (q (ReplayFast.packedGroup 6 0x141c2cb924125ea26e41318d18938b1acc4e24b1b8cba2d124e2c9c50e021c2458d4b3589d649ea595c96719b9296e3878b9293df296c9a9493b8d5224ea09ec2b70c0227bc2ca93cb031e04f450a46e1966a2caa30dc0310c351ab635686e08b6f17142db4b238b3216ea0ccc3a3033113e60ae84f887172c8c63f40b181be02c2034c05700d105e625a838a822305e408847158f2e1c5239cc0e70e71010626780408713090c1c448cd84ae3c9a3e0c7c103162f243808709119a2f4c1e848cd97921c0436087c103162f644664bc98d821f040c58bc917be2f4c1e0870f22c92f7e3608bc90f82062c59a8bd9804a38d418e90490726008c37a86a9052627e45d0898317af20cc108840097a738d41c0932d013a02e44b9883313f21e1403b820911ad2e8606b89f90a212cd6203840f16692dae5d08b6a97a33b3433c4bc98d824c3a4b9c31d05e21004a42855b12e51f0636087c096d736a43878bce8f831f04206930e8f832dac38087c096d72dac3878c4e96a72d4c2078cc0978f066c0bf4bc18172421a3bdc73b0ef5296e02b8a5a977f165c42a928d12c10bb63c182ed0b812a463a69521273e2a42465d2370f4a232a5ddc259050d2ee600f816500d52a46a6a83de92eb25d454846e187421b825dbc99f00721e1c25185fe94b329647924bb1884a33ba170c2e11319249e13d8926975f24dc35f4bab8ada281a5d3c5550a5d296e52d83c301ca0cba3d7d39f0f5d2e86384870117bd2e7e32f853685470a8c49b80eb05d10aa61548788973b1c145ad42a985520ef25cbcafb09e22b725c6c5ef09c12e2e6a68d8d09e236925c2c50101f50ce619c8d9696fb01645be4b799732344c3828d0696db30cc3018c3c96c754546b2489990aa226235dcd830c0635b2175c6bb05d528f651e8bb90c062eca5b0d257031511b601080c081e711b40794b5f9b02180c6b549eb8c2a35924f0c9e113d5232e46583fe865b01dc196803896ab158433547278e4e14ba5a7c6a918392d1e69e8d1709e234a2594cb0b161a1cfc587472b8d621caa590cc1b1f6d2abea8285348e5701dc39580a112c927664ec89510c9929e610685a30a1e1942196c32d14f11cae3ad80770e5603ac557449388b6124c3354a5ba03a0d3a236ca5b1aca11a42368d4c94b711ac2368d4693ff15b44ff496394b6258a58fc17d1b09145e28b8464960f19746c14ae598be10445ac4ae398c610445ad4ad18d2e3f92564c6571b1d29865308448955f1abc4b2905b0ec529e6282873694ab08d429a49619932193246ac961161d20b646a8b0c8c37295430d882c94cf111c11d44fd89fa1192448cb611122195c6c34a5f8a0a48c250ecef11439292e2ff81c90be928ae2518a50933314844874517933200d428b4a1d8d52267e849899f0071285635485aa877314bc53783b8917f22fc34849ff9a8215ac68b4949954a25245c849eb95a215ac56448cb93b60f7a30dc50901f512f625e8e0680eb186c03a48bf919622fa4f0c5670ada2b6a4eec4d30619186eaa1861a93533e440da8ee2896f373425b499b93361b243658fd893373e2c3638f94897b3e2c25e8f8e931b001c399497f82424c2a4b2c7330e6a028c03b433b9ed639ec19d8f7e92a73f2477e83b71f2524be07280f5050d1a761a2869c800300fc01e8000919734e449743ab8f061dfc1d544d39196134c2638e268c37186c3048af2929305f45dc44b7896e3f3a497d4c11a8524262b38d5491cb028c29844b79c5a12dc7ea48cb9c56133c7e648bf9a6634fa453c16510a922666f992f7212a40e402c801b2416219606080e7023214642974851873e2194346481ba65e253c49d4807938e14ba3fcc20d12bd1f366f9920b0576006a3c8c98d213d1dbe9f58e068ed7541ca184729a5ee482c5164727938e1382391c3a506321c4e2018a6707951c2e02d8f308dc7424c4a446178b1608345fe42ed82ca057449b415182a20bb457244839952103c5a3440581f2120a107c0ff080900b6016820e8c0b1a84472456986de15a21eac78107a917563d086e280db276403645b78f2222622d6c797117d164e07f876a89ab041c26a458b806a201a2c2c3d3119513e62dc84f88b03018487c445980c24ce2020c04108b114a61bf8a5e89cf0d7c4b2448381da1fe2202c0490b250efe0dd8404875b0434a86402f849200ba169c1bb05a507060e08c1886cf552449741c18c32303a0c7c7a1093a1654310872680bb02ec02e418b83820d9c90583ad0e26160420383bf09062abc5bc907103161e4c1cc818f05020f943d484e711fa1bfc425889f0a5216dc8ad814713fd139e5e98699155e1e4c3d4881b11f616142c3901f163e2f0c9ae86552a76266a0c7caaf0f26062c0c78b06890716040bb86f70e1e2e345ca8793175e120c14083e507321e4c3d488fd1096227c27385298d721b0434782ab103616b41d744e78b6e456c0a39439177d120e453818f829e185c3b7818e877f009496b8ae313c200e21d6d3bb03810d9e389802b14961c3c50a435b86b62f942048c7286b7103438542c1972e1c2468241c183820b0454d42f5831e1ad41d642c19716070637a82c10dfa0bd40e087090e260a045948693261e101c5cb835b16c62d9c40d85830b0a161c5db8bc3071e0834a1c871b038a08ec41a84e686b71bf416082f50382) (q (ReplayFast.packedGroup 6 0x3e9421283eb066a02bc03d891b0892236c142850d01f501eea90839f211e10941f58fa50e9a0c8c0578e8100ea32944e38325180e01ec55483df066a21141ca897f2636546c09280b11f8a08fc44881c915d63f84270838a81633e9451540af884a1d34192839f00ea301c1f5807b15523e943e5866b0c964c6c48d88da80eb1d34191839f211e3e94a9084250f461aa4058807507d632941b4890713ee0f8c104891b050221141ca931b2a3604943c49541047e169c0e4913d08c249fc29a92ed09c21f044ff407582ee02c40a586a90f461d34192839f211e3e94a90842525621e240a180af028e0f2403a8205046614d41679153139a4bb4079930f1876248420686010426319a167c165077901d60a187a329aa085c0b583e9221e43449ef85b90a6a248403a40af9f4a28aca90839f0d521e8c3c4814302964ac4058874d064a423c1028983050608fc8f980b5015e046401c82cd077a49fc31684e100e9052e7d2814b055b05dc515414baa420e7c3d1874d211e0c8c0a5820512fa03ea109cc3318920b7c600415197360ab4ab98bee829702c435487a3073e423ca90842501c6039c3c493fb19a6406c5e487eb05061c34360869481631aa43d1839f2a4219240a5842507d60e7c847874d064a30fca9082111f8a4a647d292b11306495c14282bf089205140588bb282971e8ca908213042230fc2ce9589073e3f1494c86a9147e3e9421283ef076205ac014838508861114958862d04f21b7c167814b02a21c3c58842cf9daa3b447528ec31d6e0b3c7658549102d30fe3d1839f0d521e225d9c7c1145514ae5e68bb3170e2f745f0852b154930ee3d19229093a56225cdcbcd055a3142515cb271ee1267e0188a2b133d2e4e13484d08dfb1bf46a04a5fa5da55ea519c6a3293e0c7452f8641172519962c6866524e924a630a8a328f5f0fac3d747098e12348c69286ff17351ebe1cf87af12511c269dd8708967b10fc48547099a4a2e6c3848d2091ab103c59e42b985760ae401c4001800201f217ac2f511a906c60d88f40986b019c04d8543224530c611f823b026a2732616c5e30345206e88e881a98574edc5f24c2788ca128c5c44c25985646f2564cac91ae635f2611c8d70f0a035a0fec693204a07f445c888d0ece14923e6c0bf20e6165c3e6920b13cd0c26558830915892a6681983548ef718743098a9885c323f447d88b5203e1dea0fdd39f05c207ea54bc1f3031a2a5a2f0c4b10bc130864318ed89833200443885cf0a92346c2794c13808601f47a081071e752b266b98ac880bb059402e4c0f8aaa1d8a412c77f10492b463ad867111222b423f8c5610fe1302e7c585491f251b665c586d88b3f167c85e85ff0ab219da604cfef1619054e96b81531805301e9cf8cab07f92c6e32c8b1a9807482c27e8038978f1e943468bc7007113f615d86c08943128427e4c018cb242b484f4a33946642ac84f4bed8f4a2fb25ffc6a313192fe634292df298d1efe2ab87be811b023453845fb8f4617ea10ac6f5042a1a525cecb9d16392fce880872697e34e4c8ae4a91a04e484246dca910f4627da295c40d16e2101c5cc874d1f4a0c145ed86931cda2fc446d8bc5114214aa5bbd46d2862158c5bb4bf1881e101c58e8fc517312abe557857681e72c9431980f3121215dc7fc4bed87464b9a5f5c2ff21292336118835084e709cc46640758ce222442bb890900ea18c48054bc393b625825dcc4930a0a1192412c7830f0e209259cc50528611f9e59187e702ca170a4f9c9f318f6103c59c45ed8bda2fbc2048c7a8bdb10342f64b8585022e124ffc5770c5227fa5bbc4eb205511be6ab846f1ae127fe0798c7f1ff224264ff89091a812dd6217802c96d7301c7bd4b678b2e2582583cb071b7117eea9381331975125624a85fa90370e7c40d4b5593061cca57ac9650e6e156c0394aa39eca009a2eac11f0a6d08560cb849d071e538c2ce82151f3617524efc3192ac9272e05c8bb8920f109491b48e18b76241c2e145138a262bd2452d56d1792212e282852e8f972d54398471f8a0a00e2283c5070f06060a1e8c5050d5e267217ac6132aed063e2ba90ba827b062c3848701138a1acc34a818f027a277c30590a516ed063e359869517d60bd40c587090e021f2c3e0930f0dea2a8c8bd8b6b0e3e063c1e88b7705261cec4e547cb83162fac17a87090e0200944e286b305021f0437a8bdf0d520f4418e89f91742223c470820d07e504f609e861d16e90bd617a818b0e121c043598695261e2a6c37a8aa3205a04f447d88a50e3e49045a28b770f962f0a38fc7010d662a6c81688fd113e212c5b3814f28aa1ad4a7342f5938a0a0438487010d662fac84893110e3e051c9878b6713be0bd25f5c7090e021acc618930e82b308240ac8238974f14045d34493892e124a5f4c3bd01dd12ee02184ba97cf197ca364be597be1eea4b9c97313812f8e73b8733064a00e22c4c9830b112e160af8cc2800b1ac4357878507fa001439785348a0f141c38d45898e661cc43e78b848307141c6df8edf041a16240c14bdf806e52ba5ecc88f10650b2e20982ca97932f2448542cb914e0b2a0cfcf09033e0e9c1ff4a1b857e1f024adc6271436256a5e4c32506cd1c4e19287128ef73a5c3bd927a8223141c06b82f10f0604425c9c31d25d627e49958832968b) (ReplayFast.packedGroup 6 0xd0475786c5026e3e343e58794826f04947c081191cf6048c79b811f1c0e0f9c7ca854d0f3a0d0475786c509ae1b5c77187d5104e1f843e98801007a039c06f845b20b229bc83185c50bae4a044d08187026e004c3dd8f6b23be0cfc93847cb82463cdc1f38f950f3a03f40928f81023239ec08f8e070a9a0d0475787d910461f4c03080e3044a0d741ac8f871efe09dc10f82231e3604d49b943418faa1f841a092b68f3b092412382451f263e1c77185df10f91b167c587d910461f4c400854d07ce3e5408f8e0700c2048c79b81191cf604947c080fd01c61b142a18c0b1f1a1e742e285df1dc61edc3d7ce811e351e7614f92691e351b163e98871012a0eb47c3879d0b8a21f47c98c191dc6072402f454d823e381c08c8e7b007a048c79b81251f02038c0d481bd0c0e06dc7c88eaf00be17142f185df1f16302c362854d0fa621c43ced23f1f111b1608f8e0702463cdc0de8f910c0e038c0d481b71d5e017c2f18e9a8a9b03f4181807e87cf047c70381191cf600f40918f3701fa1b147c8854d1f261e7474d83e700fa152e0d48607036e177c4698eae87cf1e747c5854b0a9a3e4c0928f8106be047c7038061023239ec04a81231e6e03f43e983e71192090c78d479d8d8a3e442a687959f26176c195454d9f1204947c0811f1c0e018408c8e7b02463cdc2a6824928021dee3eb92b28eeb3abc390c22904ed1b5e07380e30bc6072491c46c59f1204947c0835f023e381c03081191cf600f404a81231e6e03f42668a270fa61b147c9854d04922322362c0fd023e046473d81231e6e3e24703803d099a289c3ec8823037a0f9c345cf1b0446090c13b43e78faa1f843e98f89024a3e041af811f1c0e018408c8e7b007a02540918f3701fa0f9c1d688c91f0e0914771813b0c9214847c68647090e087410f85930c970fec7bf4649815602a419b821f26ea3dfa1f3c5471f1a191c52343b78bbe3b8a1d7cf371c0e181c0db91fb1d5d0dd6140808a8577141c015428381720d52105c68d07cd054e10581530d81082e051943082a74b5c6018153262204d43b8415382a6111c7d8415382a6481413d826d25ae300c15d920b05060c141a283af01f20dd422289a1286214643e68951041626944b0865517da51b42b186b927761a3c1db8bdb17c22f7486e8b90876f295c3bd868a875f2cf469d428385064c443b8813525da413459c82b88507111c141827b1f620c5ca18894128d9054e140815286ef0c1459942ab86320c9401540b1998e55c415586491a1a192c0588315072210044668db10556192c05883910c92343418a8fb11aa210041068d932aca36d46ca834f1b5e1c3492b82c281630aac6d886491a1a192c362875b06ee038c07b820504f61dc46a8857d0ad602c21bbc64b0c92343415586c51b5e0edc3c38db506ee36c41d784eb0e410ede1bb82ab0c9234343258a771822364c5f38d5109e20eba058c64b0c923434155820508020c74058901307fe1e1c6758db50d2e3e8c7f683b71e1e099c116900d0cb2364a362d2eb063a1e144c6437786ee34da1d7cdb5055636c43248d0d0c9629dc9ea8d93182208343c389a712c208b433680fa86ef1dd46d842ab9b621924686864b016233ac2098427085236d43cc82ab1b3e0ebc6d786c51fee244446c86d716ae0ddc1828e6d0d1e1ae23bac71117a90dde3248d0d0c9622d40588ceb0f3229dc5ea888f01f61c4469b83770eea1e543908787080607dc10693b51b251e56275855927aa4cd46c947218c9234343258a770e36364c6ca879486ef23640588ceb198e0e643258a7711e21c842c184eb06ee1e566a887778cbe2ab236bc40f198d0ebe18e8bfe85570aac6d8437789d6331c3248d0d081e13c45ab871b1b250ba6138892885571c145ea40b18162192468640b19b6202c43d28d811b6a01d46638daf2a4207dc5c1840f12222d5c45a8fc522ba364a058ccc70e9a192c18c8315073e109405882e907c102c65ea83af05560ac46cf95711b620ddc03a8daf14ee3f146c980b11b6a36546a843af8dae01d43a684250f5e0fac584879d2a4236c418281f71b5e0ebc20787770ef22d5c3ca8fc511be364c6da88bb27691b5e5ea84250f5e1d3432583191b620ddc18280751b5e0e7c53b884d11ba1c143ca8d9f0d1e527c36b479d828e053c6f18d6a8f2b39b46da464b998e103462c4649880e331a2f5c60d17e1152677889828a571e743ca8cf487bb103c5a8438596a2103c65f43698cba469443a43438c8e2512166c7e5081a4ada164c44f0a420fe41a180a8857b008452742b38132494a142c7670ae1084e1648cf082a318d4338414b80ea00aa0a1cd511aaa531c6ab4083850603ea03ac17700e901ee0a882b280eb1d34192839f00ea301c7d2842500f602bc04187af0efa111451586f50d7e03ce38682bc8163297c5d74083aa4210943a68325073e01d460387a507d2050ca6a819d06ee01ec057908f08861114041872f0f124f7c16683dd0bd61c34058823f198620d40a540b1939a4bb44b5852a81071d34192839f00ea301c03d80af088a548421287a507d2050ca6a819d06ee0c8c84780b10f124f7c16683dd0e6217ac3868083181e052c61880f2829747cc079c4e125da03ca058c0750161050e1cf80751fea02c635186f4815f10941cf88ca80f71d34191839f211e))) (q (q (ReplayFast.packedGroup 6 0xec45548c4b0c5a3c6c6058f9304da08ec2d4821f04ca3e1c07a8f8b0492041c03080e1040215340218265020e01c414c819d0faa01fc5318347128d06761368869004e146c9bc844881c316a47c5844d00863e1c124810700c201c491f842310e621ec2a68ab510d21f7414c847b00fe0ac47b540a780e23a6c7c48f871e36302c7c5813300c217142ec85e5033a39ec02b842301de4e5479f408d80ca01c413681bd1f22152c6058f8b005206dc75786070266041c0d4805f075e06843d285c50bb22bf40538e7b013a015c49b8bf50c423e2474d8043247e21ec3ee807f17ca0232053cf1b18163e2c7c98249020e088c01e81330342171404b806100be164c7c4923f059221cc88f80a71f190196038826d037a3e442a58c0b00523e4c12481b71d5e181c09981070352017c12f8f0913b619ec0328e7b04e20382032c09f27e208cc032842f27da0f0a070c9db0b8a3e2c01e80e11f1a164c7c485cd0a42515a070c09513b6171412f806100be164c7c4923f10e6447c053c7e122463f1c1ab89411f1d00a6038826d037a3e442a58f93049206dc75786070266041c03081a900be1e1c3c0878501c239ec04a803d054a0ec41e9839f07423e1c7c485930cc63e2c605802904163c6c04f821d2536097c4ed929d043e186c4a085c5014e1eec7c7833b1345082e01e8f930492041c11182c904163e32014c0f506ae00a489185c5223e48fa105cf87007a3e4c030820b014e08067bf83630401029e04a83270b420cc47ca80a706d64492331c1330bc606844ed80e91e36088c1648f8d08b6271c3dd86e51ed616840238f7e8b273e2401e8071095e3a6c26485e320b23e3c91389db1f1a0bfc78d821f05910a960708e7b00e209b40de8f910a963e4c12481b71d5e181c099810703520ebc8fe8f09136e30b407a8f1b0b8a3e2c60582231d36082e7c4819d9f0e00f404a806100be48fc439911f0fc2448c053835d06620e547c040e18f0a1e04038826d037a3e442a58f93049206dc75786070266041c03081a900ae082c132825f1e3606744db8c2d054a41ec3b980e10d7e188474d830c854b302c7c585c5012e3e1c07b80f500ae02743c28787043e108c152803908963a6c244911f22460d741b58f811f2a4de41a383290e5a0f443198c270ec5108e7c58f7f0f8653f400a911f1d3612220cec25f1e36025c1328f8701ea015c04e8f93049204cc1d8839f07421a340ce81670896087c4ec854d1efe0d8c1fa820119fe18dc7c6845b1f16302c74d93a084030fd404b866307ea025c1008423102a19a22a6c26d064e0d1c224420b80ae02743c287810a96181c09981a9075e00a41e9839f0742082c2e285e31f0e4fc40b3816d08963e2c6058f1b09f2025c74d8489223e53f48918f7f06d616847ca44df8d023e3a26ac6351db1130e0218a34867f07fc0978ee28243172c26a411f894e3c6a08dc3c90c6a191c76c8f8c822b1a0c7c840fd8bb61e547c5405f81fa3e4402f8e7b022a153479b405f8236381c07e8f910242047c7c780e31f120cfc0d489a9037638447578f8b0bde017a19fcf890d8a037c073812101ca164c79b84df1f02046c70380fd1f22130c08f8f8f107a3ae43e987dd06620cfc19b886311363dac7bf91c125ca3e5438c872d10923e32324c43f1f0d164e07e8f910a9b047c28fc6831f1d046e07e8f91023e3e3c08d811d8d063cda07ec121023e3e3c07e85931f161dd473d851f023a046c7c08f371f12148c024876d0bc22254449911f10fe1f8436e854d0b8a1af228fc7751cf6164c7c581211c0e147c32480df01ce039479b84df1f02047c7c7853d0dad19263ba86c51cf5147e73d8e07007a047c7c7826d0c921e542a587e31042220408f8f8f01fa32dc31a854d0a3e3e34323868a8a9b03f407194290152216c2a647758b261dd23cac5c50bbe1354771454b9e6e152c70347758226045c7c0811f1f1e130c271876d0df9164e09085db0b250a162a082848b270cac090c11f1f1e039c07180e51f2614fc3408f37023612140908e071cf63e042c986d78986047c7c780fd06061db48c8459381c60394073811f1f1e3e4c3408f37090a164c73d46c5823e164c7c7464980e209b4261811f1f1e038c88f87d7107a06a430381b71d5e017c2e286dd1f110c0e18188388baf14747c445938a463e222a6ceaf0f2a3e32261c11f1f1e131c7c443e79f1e3e2c2588f88826f3c6c77181d30985048e0e98ee2823f04947c0811f1c0e046473d854d02460c0c4714123823e381c09184cf1f11048e3ea87e107ce3e5408f8e07023239ec01e81231e6e04947c080fd026e09241238243048a3e4c7c38f1b1dc6073409d84870c923e342908f88826f1f64411854d02463cdc08c8e7b01fa1dd409b8f910faa1f843e9887107ce3e5408f8e07023239ec01e81231e6e04947c080fd01c61b142eb8f8b1f12199c7c98795014e477c2c983310dad1e5610f82231e3604d4492470b9d7224e419883370daf3dac3af8f7e8baf04dc08f8123024a1b5c82c89a10bad1b5e22d87db108e0f9c7ca811f023239ec0928f810aea26844dd88611efd1b163ea87e1023e381c08c8e7b024a3e047c689a11f1214849558df712720cc419b86b31ed61c2c7bf45d79f223cdc54b85ef068319fc7c9413787ce3e540918f37023239ec0928f810f3a) (ReplayFast.packedGroup 6 0x3e4c42e8f9512323e02014d24100163a24827801d954e3e4a00cd4d10a9e2954832400b835200a479b801d1f1e006470380af1f2226a40dd8eaf27f243ac3d2800b164a165420294d08017017c0d480291e6e00747c7800b1cf6006470380af135209647c881bb1d5e011c7c093f902660a1c10f822f1e3600f47c3883f1efe24c49208f9526923dac53181ec807b00a479b80191c0e02bc7c881bb1d5e017c0d489a904b20a1c1178f1b043e43ac0058e7b007a03fc00e8f8f085625048108f8d206a3e4c1648f88808f00a479b80191c0e02bc4d48f9103763abc9fc90eb0f4a04cc12c800b1cf603fc00e8f8f0352017c143843b043e08bc7c38aa91e3610142b28f7f2482011c9a48f6a815f002c73d80191c0e03fc0308095003a3e3c0148f370352017c05782870cea090412d82591f263e1c771813f095e135c7c58c0b1f12173c2268489223e21ec89187dd06ba0d8c41c8f8105b629c209fc0291e6e017c0d4801d1f1e02bc38b8286815f00747c7800b1cf60064703803d01fe017c10f80af0afe15dc2a8854f0aaa146c7c58f8d1f2a02a422a87e3223e0a52057c01d1f1e3e2426b8f8b089a0094257821f00523cdc0058e7b0032381c07f80950352017c0cc830310723e04538843b015e0b6c13d8f871e360d8c0a2822f1f2a3abc0bc81ad04aa3b8c09f8f928333002c73d80191c0e00f407f801d1f1e017c3e987d510e21f8499380a91f2a146c2aa857c815f00947c5800b1cf6006470380ff012a00747c780291e6e10ec13d8f87028a09347ca899b06d6284a00cc01d1f1e06a44f880291e6e00648dd8eae803300747c781a9028e00a479b8f91035e3b8c82385c31f12002c73d823d02763c244ed80af0b8a01ac59286350b3a12bc26c93a31f163a044cc8f8c801700747c780291e6e06a40cc82351d5e006428d80bb0a5a3e347c4844f0016381ca089055095e13647c88f8b0a86078443388710c1a1222005c01d1f1e00642968f8d0a3600a479b819904623c6c11a8eaf025a087c0d481ad03763b8c7c882b1027e10fc2238f931f0e3e042a2863706ba04240054019803a3e3c2bb80291e6e111c00e8f8f00523cdc0cc82351d5e006470381bb1f221fa47c58f89089a12bc0d481ad1dc604fc60582311e360ac412c803f012e04b404e8f811342042422c878b257e0d5c48f899a803300a479b819904623c6c04b82351d5e04b400e8f8f0352017ca088051095e137426c8f890b863e447c585af00ce113400c8f810afa06dc2aa87691f2906660148f370352017c14390fd1c0e018400e8f8f1f1200a479b824104ae097412d82591e363e4c7c38ee3012e06b47578447078a3e0428d852d02120d747c6844f0a8a1fb41fc401d803a06a48f981991f1600a479b805f03520a9414382591dc609747c985cf04ae3c6c04b825b1f0e0904832892f0a7a019c00e85631c0e12f408581ad1d5e0f14223851b1f02139c1ae8f9522461d8c88f81b2854b06647c5853d00ce00742b180291e6e06a410f823504623abc78d812d054a381c25e810b035a06ec7718f9104b20ac47c4844d027e3e4c21f8f87056a12242e281a5104a0aba15ac09710e6447c40891231be207fc1ab8f950c6e12142ad8f8c827f096409f42b180523cdc0d48259049e3e4c09fd4db0bbe04fc5e18670854b43f400e4199803a06a48f981988417015c83a4199803a00a479b81991d5e08d40d4805f177600740148f3703323abc87f8331046a381c7c48043021601840d4805f1dc619d47c9853f04a60a1c12b825b1e363e1c04b820b1f0226841ae8c96841744ac1a38a7104030d8c98e41999c0e3e24264810b00523cdc0d481ad03763b8c7c885e303d2276c01a8f1b033249ac4e394211f263e347ca86370a3a3b6420d8284833306a40148f371c0e06b4771825903763e442f181a51f1207a4100801d013a017c24d81990856475a100c9db1e36069441284c920b248e43848f8d0aba3e4c32986370f89007600e8f88836f0adc416407f820a3814054401d8352017c00e84af09920244703401d803a00a402ac4471e6d007600e8e071f0239ec3bd804f8a461f8c440889511ce24e43e38331066e3dac7ca8f7f05321d7c1bc83291f1a1c64402401d9cf6148c024804f003a007c02a80531ed63abc35a807f036e3e046ef893910521f8c00b8456836f148c02481b704023e2c43584db08fa16bc7c8407f835201fa100c0291e6e06a43f18fc70373087c11382b51e3506de291804900523cdc23f844d1c22280c23c8f911336219c48c88711f261b742e785c5035707a4771404f8352013a032c5410a7e3e5448c8f92805306a402f80291c0e019477181ab23523aba027c05f21dd006683e93771ed63dfc02786b5051a00620cec5230b21029e3408f9280cb00a470381a900be019475781b9014e3e42070c05f014f49648bc8f9300fe137426f408da3e639ea03fc05f012101960148e0700be0222014c26d035201c40db81bd0c0e3abc7c881330a963e4c01480650bc630b40d085fb01ee12ac26b84de80cb00a4038826d037a3e442a58f93036e3abc3038133020e06a47c580651e36023403f816b0b523c9c7c48e9b008611340b382ff00ae39ec11182c90b22148c7c6851b08423e3a03fc26507fe087c07a80e91f260924099810700e23e2474d80a70346)) (q (ReplayFast.packedGroup 6 0x46e7c48043007612bc005821f041e39ec11a82331e6e3c6c56f8a26822b08cc01e402f805e3e22027c8711002122400a8186805f00bc7c88f8f0362013c79b91bb00be00ec017804f1e6e0454771825d1f1e002c70384e102623d042ae82870fa62004431811b1e361edc87985c5076206a208ad3f901122e3207ec5ef0cf1013e7c78115005f3e3c01d84af0016017c30080fd0c4a076c0ef81c91e6e381c77181611f163e247a080250fa61f6c3eb8863108e1a047c9815f1e3600bc7c089a10eda013c88b8e7b1f0e015c41784371f29057e2ae829f04c63e3426a8672805f002c7a087d510d21f4c400802500863e2c1228061021e017c04b812f0f6e46543cf81ad005e23247c985410a763e547c684372506116c7c383b303661ee4144803900b6057c7b5816b1d0506ce228845323c106b6021805f06ae06b47c386811f26157450041ad80be0d8c518821f044639ec1a3955682c303f40ef847f09c600ea07ecf8f00be058407e81ac82d7017c28d8523078639ea07ecf3700321a047c980fd0c5905867c78f8902c246ec7034161803205ac098c00b043e08d49318e7a80773e240b080190c66077c703804320863cdc08381c91dc618a42e28601028e002c01d807d0fa61f54400886910f223bc00a81310d2a1acca30847b0a3616cc2bb88a31f1e240c80b8908807705847c4805f00763a6c0d7ca431f1d058634a8f910032320400c81b31f123e4470384cd0086002c206840f038223e473d86c1069645bc7c08f7f02120d6403e87db108e26841c3413f8ce218d40058e071e821f4c4318ed91f1a1564a3c8c1b0cf10486a478f1a8033058470380191f1e04fc7c881211f1606bc771800b1f123a247a087d310021a0c0db8f370b8a06ea0b0c1610367017c52441af827e3e4400c8f8f02423e2c0d781b18cfa3e4a0d7ce8920cd048609f8f9100323e3c2d484b9035e171409086831e6e082c0d84121836606bc2e2813f1f2200647c781611dc6048470390610239048600594230242417479b81bb8f6e0f2478d41b3827e3a220d7c13f1f2200647c784b902c21c242e38f931d1219c20b0c13f1f2200647c785a9095e49047c48e89036e3e2c2708161035e06cc73d41618b9605840e28ee2836704fc74492411f2200647c781b31f1606de341867d1e6e3e4c2ae904a836704fc7c880191f1e11fc27086830cfa3cdc7c981d704ba08d477741b19cf63e240d7c6dd0092148c55141a9a8f22c820b0c5c70b963e4c4698ee2827f00647c785a900be16e47c481610c4e188409f851b035206b68d48e06835300ec005810b00863d043ea87dd10d2226c013847708fa3e2c225844f1f1a028c4e382850d6a3e547b592830db61eea0b0c0191f1e002c0d4851b02c2188c4f041a980323e3c7c4803b0b52002c0d4862303be381c0218f410faa21a401384771f16113c82c8f8c835300647c78f89007616a4005805f2766381c0218f410fa61f544008869004e11dc7c58015089e3e3482c8f1115aa17142f18f930cc2061c771403b80be12c42648f8b0076381a09fc13f00323e3c00586270c422b5c2b58af0827f3e2400c8f8f0b52002c2e28161095e06a47c5844d035a06bc7038043027e3d020d7c62700be46a20d6cf890c4e12bc02f85231cf60f1402b83c31e6e087c1198f1b035a43bc70341ad8486002c26141a98c4e12bc7c485b90b52002c02f84db1c0e010c7a080250fa61f5440788690352148c28e8e7b1f1a0f1402b83c32076116ca8789c71e6e087c119815d0c6a24ec78d8f2724b6090c19f41a980162b7423e870115b505867c480191f1e16a4005805f02c23e2c01d90591c0e3e3426480431e821474227813e82c33e2400c8f8f0b52017c258844d0c6205840e481db03be0f0c7718f371c0e39ec02181b10a4604fea2687d4803300642bb8f8903523e3422780190b52002c02f84af027e3e440d68161078639ec024852108ee219c43788710fba20f470384d910863e2c49e8ee2835b04fc7449241003904fe0d485b90c4e188400e813f25e906a600c81a380be066200ec00b0ce200720ccc54f0af905e67c985530af904fe2998ffa815f062c0584047898200a201ec7b71e3500a67e0883c8033146c00c803d03b600a479b403d8032058428d85a91f222c8c7c488eb1d1200f4257804709b202bc0e19067024f0d0479b40af9c0e010c7c8800b1dc607cc82783c91f263c6c2e487b71006202c43488b1015e11f2023cf9116463e2400c88eb1d1200f42b984af02c2146c2d4800b1f1611340238ee30b9619c47c98c1910ce22b423a80af938a187a023c1c31e6e19fc42c8f92807b489c7c584b30e12172c2e38ee31f26099c35b40198a36006479b80291f22002c7c492f70b763a243bf87830f0e165409c882503463b8c01e80471c0e014c26c8ac11f161ba42e58aef024e2bca023c4af1f22146c2d48043144e1f4c3ea880110d211dc00a88ef0b9219c47c9403d9f22002c4e9848f1f1612dc50b40298b52017c1c18e071f12041c014803d14863a6a01ec1070052010c005807d0fa61f544008869004e11dc7c5844b002a154425285c50bc623bc77140298086002c25784d700fa3e2c3ea8869004d006628d85a90016006425792411f124bdc9fc8ee30052137426b8e071f16010c013886710de21c460c87dd0eaa) (ReplayFast.packedGroup 6 0x3e44105820f1dc6003c75781f303da47c47c9420f9f22003c757800b00be09640e5808b003e06847c489c91379082e7c8800f1d5e002c2578f890b5e082c77181cb0b862b9c0bb818b027a495c570420b9f1611340078eaf0b5e002c09585cb0416505c7dd80d91b9e200c405886911622834378861e841721cc871822b242507ce344905f0ccd07b60078eaf045600520efc67f1f21076e02f85570afd075e70380ff033907267c8800f1d5e14b46fd903b14463ee426c8f8924ae381c2d781091f022df47b58a710d6a2eb20c3c4d720b2070c40187e10aae135c02f875d030e534479b419d9f223e340ce81c58cfa3e3a08fc00f1d5e096412f811f1e6d06767c88e0700be153c2be854f001e3abc01f800b00be146c2968e7b1f12133403e80ab0fa61f5410f8229044e215c40087e11e6e3c6c344895d1dc60d5c223843f25363e047c383ef0e16095420f87ab1f2901fe7e0807c802b3e3c7c484c71f1e3e247e387df10c6002c9318e070a46003c7578045014a07247c880150b5201fc7c584db038a416431587091f1a14c40f28ed91676195c11b815f1f2501fe7e387e310d6447c291807f089a20343778478802b3f1c3f187fb020a01140ce801502ad07267e387e30ff604142d79213002a067203fc53d00fd07162ed8f930386200c3f08fc71f1101fe29184b100fd070e0078eaf001617142f18fd71dc506ee04a800f1d5e002c02f812b04a6441c6e78357100625743f094291e6d06660078eaf1e36089c703800b00be3e2493181991f1d06ce02f922117ee52a20aac00f1d5e04ac114804500164fa4401905d21c60b340aa41ad8a36003c75784eb0a5a061c7c48e7b0fc61f8404a8101221206cc78d81ad283253ac77185c527d106ce0078eaf0c02158c005812d071240ac3db8ee303a627c20d6c00f1d5e06b413186470d6e17142ef81b1a7d23b8a0d6cf8b00ce003c757800b00be3e4c6058249023645ac6e783571dc6097c4a041a9801e3abc110812d00163e449098f88830f003c757851b0a5a50a473d416f80be25042a7800f1d5e204c8f4816f1f0215941b885f882df090c005812282d7002c1b981231f01049e0078eaf024e381c0838169877e3e22093c00f1dc63abc096800b1f12484c3fb88011c161edc7c585c529d5048e08682768243199c47f9212823717142e7811513b63b8a08ac5c70b9e048c7c840cf89b6079404840898ad205dc4d08aa4807b54643e0403b89b6074c91c402f8aba0f6a014d0770a5d00660218a26801f002c02f803b095e00bc7c4800f0032087c014851b0a5a39ec02480ab1c0e0e0c26c80891f223e2c77185cb007a02a43f187df221230643db87af1f2500f601d802f001612bc00c821f0052146c007852d1cf63e2402480ab1c0e13647c583831f22017c0448ee30b96033c08094171e6e21dc117905d007902ae41e80ff24bd00a601781a3001d0066007802f00be006429683c2803300bc0078f89007612bc02f8e7b0052381c1c184d901123e447c58ee30b9646a40eb8f37020200647b586b5089a39ec024854f00be15f428d847910ce21ac43887e3264e12340558f950d863eb419d40198052381c02f8019235200ec01784d91f160e0c7c880891dc6172c029800f0146045451e8b191b0a1c1437d8d7b27762d7a08ad4770d72085437a8a6d07561b8a014c03b1cf600bc007854f005200ec257800b005e003c2a7801900be15f428d8eb9066218f2014c4af1cf6002c41e87d50fc2017c7b5857d0a363ae449c833106763e044a38564801f3e2401d84af0032017c7c6802902660224703800f1f22072408d816900ae016c08a8e7a82373e2402f80290112381c0218f8d007612bc005821f023639ec41e80ff0a42497a08dc029001e3e4409981c922f23e4c7c6802f0076135c7c5854300be02247038f89001608d41198f371e36193c083863725522a7437d8af8801f00a4007826704b2049a07ec67f1e6d003e0078e7b003200a408d805f005e00a40448601007613942a8800f1cf608d479b867f01fa3e4a08dc13302dd003e012805f003200a40448601007613947038f891f1a113c01784af0016083c41e80ff0a42087c3e98eb928c2218c19886b30d6a3dac02d90411e623cdc7bf8223066e003c78d8f811f2a097c1b988f280533b8c7c68f89007612bc0148f910236015c029805b1cf6381c08acf6b14e21ad46fb40299f1200bc01d84af00160e0c26b8e071f16150c09080290b9a248c73d8877134229c482e811522550486017803b09ae3e2c1c18e0700c63e2425785c50b9e3e4c2a98121043e0584a3c8f3682c3010c5184121805e154c01d84d71f16150c7c483831c0e010c227809b095e017c09887d310e2218c51086c3133621f47c381211e6e0eb47c092a30e320db42be412183b619d208dcee3005e00ec00c8601023617142e485cb1f263e2c2a984d904f251e40f9411b9dc63e347c4802f007612bc005811b09b23e2c2e6887310ee1f8482e87b71e36048410f822f04663cdc73d804902023c1a090c00b007612bc01784d91f16173443b905d0f6e3c6c7c48019132e075c79b81210a36148479c8e7a824300ec257890f0c6a0f2c131834082373b8c7c68f89007612bc00c800b1c0e010c08d81310fa620043db81208263381c0058081107a2684538912b1cf5))))) (q (q (q (ReplayFast.packedGroup 6 0x7a402a8259003e3c6c04b8127049e3e4c2ac9478824f14f47c480a300be448c1ab80fb0ab63e54159874306be3dfc2f08f810a364dda08ec53d002e023407f800b1f12032c7038f410fa620043eb810b00c2017c2798f93053e0b6478d8357012e092c89140ff801e3abc094812b0355032e0008e7b002e07948f9408d9f12005c00580cb0fa63d0470381e50119032e2e28f89002e21c440086dd1f16176c0e18f92811b0234000c017001e3abc00081e5020a06e400a4001819602947c480170016381c07f80010bb63e4c0e1905d0fb24602000ce070b8a3e2400b800f1d5e002c7c58e9b00021f4c4388801247e03646058dcf076d032e00b800f1d5e032c78d8227002a041408e84af20b23a6a08ec00f002e3abc0658f1b044e00540828e071f12013400580ab0a360662082c1e513e1032e7c48017001e3abc00580551dc604ac2f48f93019603f47c58c0b09e6173c405887b096a48fa07ec187002d032e00b80551dc617a47c98253001e3abc0958063012a3e24026800b00be3e3c00a8105043e032c29f8f8b0aae41644ae84af09b60d5c8698130819712c429e80c789e6173c405887b247d015609d81e8802f3e2408e821f01fa116c2ab80c7002e3c6c02a8f93049e003c757812d035239ec7c8800b24261fdc400880f0d1207fc77186350a2214b47c78683019504760d48e7b018e014402a8f931f22017c061852d038903f60d48e7b018e014402a8f931f22003c757805f1f16171c07e80c30a3614b47c78f890dba3d940f040fd80aa3e4c7c88f8b001e3abc00b8f1b025a002c10f81211f11031e02a8f93035239ec275805f01fa3e3c060c54f030101560078eaf002e3c6c09681a91cf63e44005805f0182146c2968f8f1f12031c05f80551c0e3d0408587d505a621a411081e11e6e3e2c12e828703e217bc09f40cba2863cda02ac0c1035239ec0078eaf1f223e242d7804d0a5a3e3c262851b00aa005c78d812d0016032c7b5811d24261ffc43786b508f904760078eaf1ed63e447c485af0b861b0435a8d6519fa062c0fc90891ac1032e06081a91cf6031c05f800f1d5e3e447c485af0a5a3e3c26285c30ab2005c78d805f22563e043b680cb04423cdc12e8287039627a437e8d6f0cee16741c783e481973e040d48e7b018214b47c7876d018e02fc0078eaf1f223e242d785c31681031e00785c31f123abc7c885af00aa0d6a060c559001e3abc00b8f1b025a06a473d8f910016017c7c480c1018e0314746821f0046381c90983bf0a221fdc0658635245503060078eaf1f1201342ac80171e3604b404b81a91cf63e44005805f06620304011805100b214442d88e071ed618d438c8061099a129c79b82d906ae0c5c7bf828d061e20ec3eb87bd1e8201f42268f8f03923e2a060cf890c8615640078eaf002e3c6c09681a91cf63e44005805f0186087c90987f7101e047479b80c10a2a162c4af863503fe032c125824d05a63b8c7c38e0724663a8a08ec00f1d5e3e4400b8f1b025a002c90987fb0d063e3c0b78267024d030638c821f1e36003c02f823905b20c5c7bf924f0c9101567c8800f1d5e030402a85af1f1103060078eaf009a3e2202ac3ef001e3abc00b8f1b0016030479b811d10261f5c3fd8f8900be0b6402a8559001e3abc00b8f1b025a06a473d8f910016484c10f81411c0e3d047c781818a5a15f20a0c0a300a2440479c83150a061904201411d80be0b6402a863507de003c75780171e3604b4101824d084e3e1a02ac3ef0ab2005c78d81a91cf63e440078eaf0016017c7c4804d0b5e030479b82d904ba015482b907705ba145401a8f8b1f1e146c0f0886710de21c43ee863f0dba3d0477185c51c0e072c0d040c1825a0884a3991e880ab1c640078eaf1f2206a473d8f890b5e01341f780171e3604b4051800b00be0d5c1918f7f00aa055c3fb9139249e075c1888f8705120a3419884371ed606048584055835239ec02f821f00aa030c011894480ab003c7578017035239ec1918f7f1f223e242d780a30b86141402a87850c823f8c02880bd00b23e047b58a6306662d9202ac3230805005e0d48e7b0146017c0dd8f930ab2191c13180fb002e087ca3782190066007c01a814101821d849758315086e0dc49d689f4802f01547c78f91035239ec0dd8f930ab2191c7c484c5001e3abc2d7804d04c6017c05180fb001606fc771812b24261fdc3ff913910e221bc31f8f8b20764a7c28d8477002e075c08e88ec83af1c641ab83ef06460c4c7bf41bf835239ec7c880551f1e06ec7c98487023b08c408e41bb80aa3e3c33e8f90833b111c7c040fd9c0e042c0ce4055835239ec275805f0a5a06ec7c980fd043e3ce4703819d0212041c02a8f8081fb06fc0078a2300be06a473d852d1f223abc07e95191f121f042d78b4281fb017c0d48e7b03763e4c07e8f90837f017c0d48e7b03763e4c7c881bf01fb08c407e41bb8a5a191c131834305ba00d401186af2192031489f92f0835306ec79b81df1f261ebc0dd8f3703be3e4c0078eaf045200547c8812704ce05bc3fd81a882df20840b741bb89d606ec0eb8f931c0e3e443d780ff001e3abc1138168837707b40dd84d903b506ee0f68f890aae02947c8800f1d5e3e3c00a8523043e089c78d90471dc606ec7c9853727ed06ee082853f0b9206ea0f6cf891f16) (q (ReplayFast.packedGroup 6 0x3abc00587208027004c7c4401980c2434c5134013805e3e1c1b58247002e3e440008f8d0136003c757800b0b5e0064703801300c600240338ee31f16030473d80ab019614747c785c309b2283a065c0011f1a113c0078eaf009a002c23b886710da218c3fe84f502ae18d410f822129aa3c6a060c5211ce1004e0008f8d0136005c7c8802f1f0e091c1b580191c0e003c7578013015639ec08085211f3e45aa055c4af27d5004e0008f8d0136005c7c8802f1f0e091c1b580191c0e003c75785af0026043c080810d1f1e39ec7c0808910ce21c43aa8f8b09b240f47b586c10b86262a044c0011f1a113c0078eaf0b5e013450684770d6a146c5be8f6a802700047c6809b048e0dac00c8e07089e003c75785af009a002c891916b25961fec4359129103a11dc28d85211cf6014479c8e8d043e0cc409192131f02004c9bb89711efd006603084cd020e434c00c402f802e3e447c9826d00023e340078eaf00be09a4017855309a23dfc7c4804d0b5e113c0448e0703ea0184266810700321f4c3ea87d710c621a423b85211cf6027421b8f95056641bc12182450c6a3c6c771821d027610bc92d4089801e3abc00b8f911f1216bc7c980011f1a002c02f80891f2a3d5c21b8e7b013e148473880a7825a3c6a044c00f1d5e3e240268f9304d2017c017855309a23dfc00b826d00023e341b280890866027c04e8f1b046e265473d891d0a42449a044cf811efe0d940008f8d0e3a1cec0078eaf1f223e242d784cb0ed202247c584d90b863472044c7550d8e26fa017c0170a3e3e4200bcf93002e00bc04480c1014e02ac25e40c19f2600bc02f903e81574fac73d408981123e4a053c00f1d5e08a400a4089805e0224046c101020e1dbc73d4089814e154c0008f8d002e3e2c2a18455005e02247c4808d103e1f540078eaf009a019c04d800b00be01f470380c122d60d5c055809d01f6098c8988f1a8157017c0538553000200bc24040a780023e3400b8f8b0a86115401780891f12023444987d5014e122c033826d0136002c7c78c13021e25ec70380ab22d603061218245026d02ae36183570e8629ec7ca40a7811200bc0008f8d002e3e2c22a854310e6023643f80011f1a017c02a8f8f0aa615e428d815109e9015643f80548113005c7c580011f1a003c0448eae805f005c7c580011f1a003c75784af005e02262e285df0b9a0234771402f895e00047c680171f16150c033809b001e3abc005805f1f1200bc2a984dd1c0e041c9549181004a266c3e9879d11920d5c07d826304ce3c6c771822102c100be00b802e80ab054476c402f9f1200047c68f8f0a3a043c2578f8b005e3c6c13180550bc22254449911f10fe203476c899b0c6a2aaa02ac02500be1db43b38f8113fa3e52017c02500023e347c7851d021e003c757804d08aa150c033809b0016017c0968221002a39ec02a89b1050a00bc7c08f951ed60dcc21b93090d6a3e1c4338e8f0f861ed438c8f7f05120d1c19440558442090c44b882321b500be0008f8d0a3a017c4d882851f023e541b9834b0729005e0008f8d0136003c757800b00be176c7c4804d089e005c7c7810f0a76147401784af09b6381c7a094610fa61f7435a880f10c6226c7b584f702be25ec4d887191e361c147c0869d025a090c8f4858108b20c2c7bf402f8bb61574252845d001e170431440178aba3852000c00f1d5e005c0008f37005e39ec11480150112135c02a8f111f2502260178e7b00023cdc0078eaf045200547c4804d002e002c0d1851b035a381c74d80aa80ab000479b802f1cf6003c757822901fa0052017c0550a5a3e3c0008f37014e02247c580011e6e005c0078eaf1e22176c01784af09b63c6c7038151094d00be2ed8263005d02260008f3700aa14b47c7810f001e3abc7c4804d0016019c29e80cb1e36025c09682430442022446480dd0fee20548c7408981c2030404480a300be0d5c07d82691f0e0dac1b1835d1f2a3e04396834708da0ca2070c00f000208e4065c0c1011201542968f8f1f1212c429e80011e6e043c00b80a30016017c13180fb06ae0a7c2e285df1dc6091425f40c180aa14b47c78001014e3cda044c0550a5a3e3c0008f370ab2029a02ac1a31f1e000479b8f89002e003c757808900aa17142ed85df1f163b8c29e84b1247e023682f93e880ab02240d18f8f00023cdc00b800f1d5e01540468f8b207641649fb863509b63c6c2538e06811b02347038f3901120004007829f047102360d18f8f0a7a3e24226806700aa022432a80011e6e043c0078eaf009a13ac0058f4125521f4c438880f0dba1e6c14f8f1b012e04b41218221120207fc8f487b5201e16341cd869b213102260008f370346029c7c7406581c23b8a02acf89095e12c482c8f8a8003017c0008e7b01823e2400b80a30016017c7c7808d0196381c030810b1e821f4c40780ff00aa3e2c2ab845b138e0224771806501f60b644ae824104b63e4c78d939d1f0e14fc4c4836b06c610547ca872d040618d428c406580be002c05180171f1e023406580551f16155c4e380891dc63e247038f410fb6211c3eb810b00c20d5c0328f8113420752032c0f500be01941b885651f0e2dbc7bf4089839e09640d2808923ad01560058f890196381c7a087dd11361f4c43887d70216018404680011cf6005c406811d1dc6) (ReplayFast.packedGroup 6 0x124400c880310fe13dc34c871910b6202442f85cd095e005c0078eaf0256019c04d805f1f2a26143a586d10e7a1d248e78f6b00961ee4144828f00a23c6c125863911e2214c030841317620eec67940619f0e0fc420f405180ce00047c6809b001e3abc095845500961ee414480091e6e09742a1887f09ee1c6442d8635095e017c0288f8704a2107c1f791970432007c1ba405187f633ba00ccee3001e3abc0048f3700160062017c00f1d5e002479b800b10ee417400ccf630c91005e7718f8b00023e340078eaf0016381c01f80171d3600642e640179c0e004c7718f8b00123cdc2e285cf1f26005c25791f10979005e0048f3704ba003c757803f00023e347c584550a86002c00b8f8f021601f43e987dd10e2218c44d8a2110b613dc0178570809f3fec7c7403b80123cdc12e80011f1a150c0058f4102161f4c3ee92a910c6226c4248ed912f600be39e863515563e5200bc0091e6e09747fd4013801e3abc771812b00023e347c585430016017c28d80131f1e3e242908e7b002e3a6c0638178803321dc43d905d0fba2ba46e74017801e3abc09580011f1a150c0048f370016014479c86eb20aa087c78d8f91049612cc2e59213009e1fda009c0010bae3e32004c00909be002412480011f1a003c757800b1f1201340098019002e12bc26e84d71c0e3e2c083807d0fae30d200bc01900263e2400480011f1a003c7578065002e00bc73d81010a4250a43f187df0fc2195c884822500e24fa40308f8b1dc6381c2a881c304be00ea017c0650032004c004824900023e340078eaf00fe3e2c0468c35005e44240318e9a805f004c0078eaf1f120134004824900023e34005808d186a447c3eb802e802f005c00980011f1a3e24227800f1d5e013400485450492002c03f8f8b011a30d4038911f0fae21fc27a8469005f01f42e6802f1c0d01fe02f8a4280e3004c0008f8d00121514124809b00ce02348b54065802e00640008f8d1f12113c004800f1d5e002c78d86370b7a204c40c9109110a0fe428d852108d239ec2538e071e8a3b8c0d987b6802f003c7578f89009a00240008f8d0016019478d812d044218dc00b815680cb006400980011f1a3e24227800f1d5e013400485450492026c02f85770afe146c2a88f8b00ce0234891916b221221ac3f0847728523a6c73d80639e8a046c0d8401983be002200bcfcb0b79004e004805f0026171400b8e07003200bc6e98f8a805f00242e385cf022a01947c8401989b213747c585c71f21005e0668357001e3abc7c4804d00023e3400485450016005c03184af00fa1f4c0388f8b25523064771802f00323e040128145133501c6257800f1d5e017c26b85511f221a240128ee3003203ea031cf89099e01c404480130b8a0d5c0078f89001209b402f80631f161544913803101f600640f590950c55018e00580cd06ae00047c6854525521b0c6078f950e861bf200cc0011f1a097c44e811e802703340078eaf1f1201340008f8d0016006477180131c0e018c04480ab1f163a6c03f40ab8bc6133c38440899c0e3e24136800f1d5e002c7c881f50b5e13342e18aca80c7003c7578f89009a00047c680090a8a002c257807d0fa621c491f8f8b09ae077a009c009002613740ef401380323b8c0178f8106ae3e2400486550002003c7578063025204b478d809f04be004c479821d1f164a7438481a10966074c7c8406380323b8c0178f8100c63dfc1b283b51f29018e00c8ee3005e3e041ab8f89001200047c6800f1d5e002c05083b51f2a0dac7c3826511e63e2c03181211f223d1473d852128524b0c3aa4063801e3abc10f8229202239ea017c05f06ba0d641af8f871efe3e5405091ee80333e240078eaf00124fa400b8e0702aa39ec9f5800f1d5e04ac0008f8d0a8a002c25784d9018e3e2a00bd05d0fb203340078eaf1f120134005805f00e201f474d84af1485004e04f805f06ae03ec2aa8f9506d60d943258f8680133e247c9801700023e34004853b1f1e151c7ca80131f22003c75780191c0e00fc51387d910461f5443487d32272036429c805f0b5e113c23b851b0a4213bc2768e7b094e027478d826312da03ec0a28f7f02d63e0410f93292a323daa00ccf93002e00047c680090a863e2c29d8f8f00263e440078eaf09b23e242d7801904ce17bc9138035281e347c0bb81a68033003c7578f910b5e09b40008f8d00163b8c0f7812b2822030473d40139f22132c7c440099f12005c7c884cb00263e540178f87048e005c7c88f9300023e3404d800f1d5e017c0048e07007e041c00c836312da098c78d822102d100260098f95005e3e1c00b8f911f2600047c6800f1d5e017c055800901120d741b18f8112da0b541318f6b1e3604b41108f890d6a113c2548a0d10de1ffa004c0171f223e4c0008f8d001e3abc03180091dc6030c7c78f890b5e147406540c380ce3e2c0318ee30bde3e440078eaf09b2489c7c4940f0b5e283a055cf93002e3e44136800f1d5e002c0878101021a3e3c73d8f81013a0514131826724e607bc7b586c11f121ad42e185af15c102260178f87048e005c7c880011f1a026c0078eaf00be448c464886b103a02ac73d80510112087c061851b0d063e3c81b8f8b03c23e22044c24700023e3404d88c9103a02ac73d912310d6002c0918f8101123e22055c247001e))) (q (ReplayFast.packedGroup 6 0x18344da405f841a017a084cac515861c3c04440458d2a011492b8ace808b011456940898102101c54a8109153e2a94044818a82132d84552410797ba041c0bb8b8e820f2f741d8813d16c22f2a032d08f00c904160a682e882071aac25041018d420a8a07fc3eb0be100f601e8cd080071d5c00140fd8f422eda070c4af0771037697b8b9e81b318744f540cf8d5e124a066c6a90e55032e03a82e4818f1a545b08ba2818710bca464017913e22d400b4019803202c2056d2d718050246a0885d5012102ae9ca8352815302a41338e89279a19c2054d2410cf102366818ac502fa335a03ec5bb0b861e1c2cc8713110501ce39f836880e3180431380ab161a02b40398add00e201f43108081254a101c56288c1203e2bcc0468b0b15e601d42db8b0f0ce20b2c3d8408da54a230480f8b83161d01ce03e80ab0c4e02040398b0302a60232039c6270c4201f404080ad01562bcc300807315f62ddc046c40d156101ce0468b0b0d262c345878b290f2e2e0c9eb891109d6236460f94310612119a038c627015601f43108af30c0202a4562929315f601cc5bb807080e7189c055807d01522b149498afb00e62c2c3108af30c023024815894309d607dc61180708153189c054407380fa189c055862115e6180438c80c309d64bd457d807316ee00ac55884091589030e05586270e3202b43108af3161e2ca43cb954d27ae02c434980c1a7762c0a056c0ab0c4e01f432a862115e6195c57d80812526101c562407d8156189c03e40ab8c4e02ac0568b61160102b605586270f9102ae0c592570156189c0408b05080e022456340ab81561e3431086270c02062c37b870116c22b6457f8b450d522bdc3d482e10b1a2bb2055c78d0c42189c300856b16c21c045398aec8153101c04040a78b2e193442a955b29e5020655d8081157902369e1859710aa00744dc408980ea04f2040c6f70e022ae49dd8ab680ff2d742078cd480fb2a4c2078abc80e72e5c58540719562103455e406781d603b43b2406590660ff2031c8eb17d501861aa834f017a0c6401c405f8516100a02ac31517cd01464db8a450b81013e336935c809b183432e8c7c8097260c14940478d724bdc17640458e32062a020c315084e100201fc58705c100f65b0930c807705dc09e402f90ca40e200fc4132835007602b81350466059a00cc2d10001005e2c38790802b02e41a8401395421aea007d4951c61002e7848a11148a1932004c78f0a5500067c48017095e003c75780151c0e00fc0048f37001600043ea8081088e2682000c00f1d5e004c7c885af0016005470380011f1a113c00b803f095e01047b580091e6e017c43490e308ee146c2908e7b2a32087c11880a72425004e00b84af001e3abc00a8e07007e004c0048f3700023e3404d800b00be135c7c78f8902163d0428e8025089e51843e987dd0d6a218c44d8f6b10923b644bd89b1050a1c6431a87051f023e5434e90790abe01cc7c98f870cb6080200bc0151c0e004c02f8f89002e13240d7401780323e4c00b8f89002a381c009800b00be00740e1905d0fb23d040d7401d9f12004c0008f8d00be007428d851d24423e3a00ec0170016003c4e48eaf1f123e442d78acb002a07c40c8915900023e3400c8f930a8a113c703803f00123cdc23b886710de218c3ee84f507f220f431a8f1b0b1e39ea00cc0171f1200547038013001e3abc00585ef0bb6179c0f88f910b7e16bc2668aca802f00647c7801700be15fa00cc0011f1a3e2400a8e07001613247a087d30faa218c02a8ed9130e3e4a00bcf89002a381c00980011f1a002c2a8855d1f1e3e4c2648f410e121f4c32b8c20802b005c7c880151f1e004c0008f8d001e3abc0058f89009a113c262851d0b5e11dca06886710da18d443188af10921c640c5861f0b8a06da00bc01300123cdc02f80ce802b000400984d90aa2002479b805f2442487c29a401380123cdc0008f8d001e3abc0058f8b0a86004c00b8019043e005400e81cb1f12007c7c885c30b5e505c43990e315ce484c0bb81291d45007e0e589f0803b381c74d800f1d5e005c0008f8d1f16002479b800b0b9a21ec3ee8c410212067200ac3e70032002479b821f002a39ec7c78013003e042c00e401f80023e3400b8f8b0b9a21ec3ee801900123cdc10f80151cf6004c0078eaf0016310400ed1431c0d006600b80091e6e004c12c80011f1a3e2c22a800f1d5e002c02f9047050e381c0e7803f1f22011c2608e7b0b9a117c43b88691f1222bc0f085af0a3600f430f401780123cdc00982591f16171400c8f910b8e3e4c0278f8b00323e4400980091e6e005c8238e070982171c7c985c500763e2200cc01700123cdc009825900be073c14340178b8a002479b801304b20a040d289db104a258400e40139f16002479b805f1dc6005c00985cf0b963e4c7c881e50cea087c8f980091e6e39ec08280148027005c009800f1d5e3b8c09580011f1a3e2c22a854300ce002479b809b005e173400c880310fe1f8442d84f70c6a1c640258f930c6e3c6c00f821f046239ec02280a9020602b43dc8f8106620a2418390071efd007e0048f3704ae12bc0078eaf042e007c9988f9103e63e22025cf8b00023e3422a85431dc6004c01784910032200c43f84f70e32012c361875a80973e2c0008f8d08aa150c7718013005e) (q (ReplayFast.packedGroup 6 0x1a646068b7b060a1d3466c41578efe055c2ae837c82af1e1c5e841559a522d1c9e98d3c829b0e9453a414994f219044ab41458bda00ac515410d821a3c3a0a0c833030904fe7d382f8821f043c58d8b48827703a40768678826f103c55a41358e1219746a2413198de0b445c3401180221072096c7a300ea5484212874d1f8a3a2c52c401190be00443f9405b8c62016c319412985de404c1508ed2824f3c8c058412586f60dbc2244123928e09f2080cd571a924b446a340f988b6118c37640d5963e084a060cb5b16b21cfc5ae4089961a022437d80b10e0a0302068d3bb0161033618e85fc802f005ca3688c325f103264978440813714045d3873080230324008809b00762992064c01102ee04f43878b611301026e5b08010813308ec793825d16cd025e06680d6812b27e4049c31d17b100464e8809b012e03e452e809514724b3c45d8917151a0404049894b013228240088a4d01fe27b43cc87ad0e764ccc2098125290a2a0498b8a86802303e4080809b012e297404a8a39259e22d446188b7115222842c380930192004406a80d10c060c7c3cb909b210a22cc4c885ad186e12c44e8840f04ee208488f9109091623d43668b7a820303e452e86591519026620389d0812b2a344e8812301f2024c4a589d114ba025c04d92f3080e282445d89171172237432c8099214a2934543831f081a531c392873b135a086c1498a80812703e452e8093012e026c04a809913a20404136827112d22a349798659117222ec44688dd122e101c5048a8725c61034a638725145226b410d8a81017e0a4c18e8973039a39fa080c0f914ba27440938a390136040416b8a4c824f053c30a9304820304044e84123881e25a2080c40f12d2001c09240f993a204040938a8101f225a4546802b1f8a27b43cc8a87041a2a3404b809b012a026439f8123294628a420980bf054e10040ec8e72824f274407c89690126049c53c820d081a26b418e8bd311ae20c402c8640824f04044e84125881a26b2091c09b012a026444392da8203101c50440f9881e2742055c7830b36165c2cc80e11742272c01c40a18a5e14dc05d812a808b10ac4e740318142028c07580ed14f9009607082c2800f001c6f1400d925a03ba003c04502ba165400392fd2482009400687710ade1daa012c0cd01ae0c744fc80a3131d0036022815d0b2a001c97e800d004a019a006d241008a4294003859525fa057402d808b00622b34006403180621e844a784a30a2d022e4d380410c35011600389a7248242942ca92fd008a057402d876b0aee02ac07c85ab01160ea4221920b13b903e64a786a112f102ae9208007134e1dac2bb90a50b2a4bf4022815d00b6213c0558937061a0fb426940ab8d721bd2045c05b0b2a1e842d583a905362a12022d0610116044c11d40079bc608cc0ae8165013e016c2ca80070f42253c2d5804507520a6c0554045813e05940ae894f0f424294784820d040a1904251859e800f378c852924127b6040407c80071bc608bc852805b1e1249040918044820303e46f1822f0466490402d857702023ec48a28448824703e426940458eb622fc0224101824a2aba07cd0a500b60fb2003d0a500b60fb46f1815d013e059403b8233214a016c78492410b2a03e41a8873706a625941c88e81000e17dc0a4829d01f903e66f1822f2482016c8a28449068a04c2077d17506a9038601b86b10636049a047c06313e5019e01c86411e01018e09e86e080b7490434a805b27be490403380630d81019e0cb86230c09018e02d93df00c6023c0338de2811f2564176406780c64904047805b0b2a18bc3d2925d088610e41f4938d273e039407c857f078e03844d94063a4821e9402d85950c5e05fc0cd93df0d4e1a9407784fd178e04043fa93c525ee2894033899a80b73d74920805b01de04a202dc05b025a018c9d583a1074616542e081650072128c006405b87460e841cf80ef00b6048a096c595025a0e84aac82c2825b0e7c07783a10b2a27bc2e0405ba5ee016c4758de30072059c22d9430824720dc03183a307420e7c3c280ef0b2a4bdc02d8de30072059c85e87710a06048a094c129001904865ef935280c703bc1cf83a100c6048402dc595017a170402d9352825329b475886f907a90486090806380c61a34223890480c7018c2ca85c1088a111c49383a10062490421f839f0f0a03bc3d28595046a4a341a88c2f292e03e41ef94d128da04a409685df0af64612096c5952012145427c85f4825316548f240ef81de04d4096812907420e8c0518039159a2f7a09ad24102634bb434a412d825203bc1d083a30f0a1cdc0508039217a127c25186448257028c38f41299bc6016c02b8129248214d429b8501153104a60778121873e378c02d81650241049e39988e90e6d048e1d1839f052227ec86441218f8227ca077cde327be1abc35186b1142a1e942ca812301de110c21e8c2b085a0f82077c595120a220c07781650241048e50a859527be066c35186b10f4a048c1f48eb30859048e21c817e8243241417f87bb0862059a08fc9df0055047613f85b71b0d046e61e813d1871043e32e810e80a7170c02988e0822b20cc1ff4109a3e646ec88792110475020604084070211042e2c6810a805f2c8c44c81631d1200ba087c6571695043677586d31e150136138804c8217) (ReplayFast.packedGroup 6 0x72016c7051b75007600e8ae515c600b4208811b009a319a016cae30e0a2c72013cb45031500766d38da51af62d440268daa801700340228b81168a3a2442a94a5278a00a4005893f057a15d42b984d700a620cc0168c2900c20d4c1c8892d14a2084479f400b8052003402293bb00c64904a528e89001a009c0148b450b2e215452984ff00ba05e40058071003a03c498a8443221e1a4413880c080bb05c45b3402784e62efa00ec029294a0fb442a800d14a613fc0228b451d1200a492094a500163b5c0468027057a00747938b671e2a036c07a8f4b065e0fd47a14027a77604dc0138ded060223dc797400d80ba0034a36405d857601149dd8b450052015e0a28049827a2812022cb450b2e2154a529241008a47cc02984e3138e0122029c59710aa52942968049803a1942022ce8900e200a492094a500164f141f686f50a6e1b040238049026e422c053800101923bd40578e291e9e3bdc0b78271097500a602280692482014c01485bb0b863a24156814b02120afc3388177011201ec4488e031efa06d40de8ee127f23cca014c045005215cc2b192410c02135c02b80810ce2043c02e839f00ea032c3a683cf1d1604fa040c0570052180402285630296017606885ed140e183a02bc02900d227c40228053057e49049e288550b2e02043f7805717020172040c0530de9015e096897480a71b04029955b00b20f32029d2f7008a3a545604045a5ee02a404c85bb008a02fc3f380ef08862a4453340458152026474492410ce2170c022806900a6238447b805706aa110c2238081021e3f8471781bd1ea502a697b80290ae615d4034839f00ea54845ba874d062a0c6432f8141040a2fac51b8b30813301c4014806913e2011492080bd001a02a40bb8890801b02fc97b8573248221540ab88a701320574103800d007102a605f86711396144c221844714ce276c0ba404580524bdc2ba857302a602b45ba80bc805301a4920853723e600a40ad8726805301140148537016e14bc97b946d00d202a428080c3017b05dc4f940a9a3e6058a022c7a3277600a429b80b7017a4bdc297946d211221542cb8c7109fe21443f7803902662dd48bd804507c60fa42219497069d00a69208029278a21542cb80a917021fbc09689e712e904b61cf812c815300a403492410152174c27140a98b2e271c50592f4805302a40144163a0ee138a054c0690ba500a6054802909c502a6034924125ee14dc29791f30a0a0604054807502c617043bf87830e66388427182bf138e1b7c15480bb12e9058e92080690a6e47cc97b852f0a0a015c27189c709d216e449d40a9815217043bf85c30a5e1cbc39680690a6e47cc03a90290dca056a054c52f25ee14dc282806923e6015c05485bb1276056e02484e2815314dc87f80570a5e1cbc39692f70a0201a48f992410b3616e41de8be30e4e0a6492b80a901a2056c32c860e82b705dc03d808596d63df2034c6272b1e56340ad85bb02c61dfc3c1878700d243d45f48085064a0c6c4ba4085810a14dc313958f030a4404274418580d256340ad8163010a14bc28085370c4e16ec3c190f50efe1e1c5f4958f248202dc0c2872703ba210c02283e2830b02dc3c190f516aa0b8c0c94085ab1a056c31385bb0f0601a487a81630efe1e1c5f4958f0aea0214aab852d12dd0216ac6815b0c4e16ec3c1806921ea058c3bf878717d2021414b81932b1a056c04286270b761e0c03490f502c61dfc3c38be90532259414b85350aea25042a4837f03a20612042c0692b1a056c31385bb0f0643d40b1877f0f0e2fa4042832106360cd432f408597d20aa435681fa80d3189cac681632b1e061c0349509010901a6313958f030e16ec3c387830efe56340b194a5032201a41718c25010901a6591815b110601a44724191830e189c59194a52b1e49045f99038830f061c0bb94a524820fac56841878c4e2c8ca529039016e4bdc516958d0b761e1cac787830efe49041718c2513ca14bc2b983eb008a29820c2cb23248247fa0c0c787058a1a32024d24109ae201a013cf4d0b52146c25785371cea137426b80491bda3d3c013945d1071017602e87530ba104de29b853509ba5422017c729005d043e09b810e82ff42dc8b0417d9afa4304680417981b60984326416f85f638a2068c0d1007605e2093c16f024d05e60bc9257031603420bccbbd01a21c3c6c540d181a20ce46c640d1978a365c37d80d082df15cc801416b8eb21cca0b4c27b29bd049e4198bc881a71cec3a0812680671ac40198325074a0534069950a82cf27144d540af8d9602ba0b0c41916c5057e30a801682af02fc8394149882607dc96a40178cb2005a09ac6590b0e2552063c1350dfa1c3c06341359916235434a813524ae34f209acabf19f61c640158153026a055c55f8cfb0e3200ac37e8149266a4d6c1bb8d44826b2afc67d871900561bf446e891502ae05247e2935d19b2351409a88c482af345c37e8d291b2a35120aac0930d5227e20a4cc8b029219b433788d5041a01044d3893482931c240aa83a50f0a1e043c38a1f0dfa0e34106871b071601044d382d90ee20fcc48481491a8a01cc69e41559d9a322c1c6820d11ae25842c18d450caa1bf40ab859d0d2a05540a988d482af44546a28d3d0dfa1cfc32a87090f2e1eb448888d91226160c34a81570162)))) (q (q (ReplayFast.packedGroup 6 0x2fc7d8843d12e500b60c580290d522d840bb86950066018c238402980921c3c5b0803b02ee1a54016849d0f42062c014800b0d5236a40348d630dd2184c4f18cb516e500b60148b61007605dc34a800b02c205fc47d901f005a015c6d480692171015e3878048805b2d8401d80490e1e275a014cb610052017401d8b6102ee2cdc0248065005a015a034cd05082e338a016c0490e1e2a6c20b802c80af00ec4b3805680cb00ec6d48d4f1afa15ac0374029831600a45b081770d2a1aa43d0859d093a29443c4402983162d840bb86950d520384031847116c200ec02480290e1e36a2014cb61005200b45b0840b02cd00a65b0803b009200a402bc70f1af100a60328b6102ee062c0168ef10d2a105c0bd802900ad019601d8b6102ee01243878ce280c71aa44f1816b05cd015e01d80d100c62b240b0817d02fe163402b406380762cac67340618f1227e406b8cd301ae0c74723405d8076017432e88bc80bb2d8401d89c280af240c46388fb203e23f445a803b01a22b2431d84eb25621cec6ed8d4f254a36a202acb611435010e36a8407165e103402140538b2e2e22028c20d00823044153811f08021e1c3c0878503b20b9c11687f10e9e03e4a3c87710b610136316801a80932d84026803b179e014c028803b009242dc48188c700aa03441068057121a1a1c209826d080208ec8b787c080af195432e935d1769015602990b71206231c01d8049174a1964952810680a700ec30e86130c162a7c5d690a51769012601d8053179e42dc47e8903116a231c083805501a22eac3a8804880ab00ec02a8b1700a2141c0c5405580762aca029c03b0c32184c024c049018d014601d805116c20f02028c03b16fe041c37b93bb1729013601d892a8093002c5d64047840a01547d8404380563012016c2c10e02296a014c071001602ac2dd4025804a490434a40258d2a189414089c504da009464e8c6b19821e4c36786550cb203442ce88d119721bfc5bf40258502271434a862504da2cfca61878d0d9e103c32a8659162e03442ce88d10dfe2d32011ccf119da365466d40199b72333c6c140159de6006465f83dd200a32fc012808901a2008c6d58007005a359406c814f260600545c54025997e0f74012802301fe339406890a5050235942c3802b1b5628bc6d280d11b4e1b644628771122207dc8a7402581a2008c1c290a51aca161c1408dab01fe33943cc8a2f02b2369c802831d17a6034c38687ad012e244427594be8047401400c80231b4a32fc6bd80d10db20f746d58a69017e05a46d380290e7e4f54063831f09d607dc0208776804732fc6bd807519ca0e6400c80d1063a36ac3cb80230e761cd427592f10d1e1992011c58d10ea0c7c48881f7116a2cd46114019997e0f7480280191de636ac05f820d0de61dc402182811605006665f8a6900320a0401284071a0e0834116871b008a42a42d8808b0045009677385970b3a008e0b08022803332fc04480250b2e03642038018804b022465f8a69004a3b9c106822d0e36011402089a705b2185a012c0071af6183402380198046341a00accbf07ba2f3465f8a6900ea3394a9a8bd3008a0c7401280e1111e02e400a9151019a25cc21a8018808f101c65f40239b4e35342b58dab14d208340228da50b161fe40398d7b0b3a4d748b886550b622fe401b80230162206c4cf4045841a0c74200888f0e7220ca021ca69005a00be05f80d102d2083402089a70ee203ec21f84ff054d00b66b2810502be2d42014c6090ada01ca013c0bf02d201541fe401d804e00746d5402782a601fa00ec02d17c1006e0f384e1018d003630a814f1801002e0058b610035002e005800d13e5006e005800d0052023a005c0470016003400d85c10b3600a403580bf005d006e25692410052002c00d8671003a00a4920958f00a20fb477e8fd1006e059410f800b095e063c37a90ef1c5e010c5188f53046a09ec81c884101b90076005801d25ee0f340b2815d0a6a04ac01c800d00520484017401b8036224200ec0bf001a05940ae809d00720cb416780290752002c9208027003a0bb4355843900922b42013c0bf001a027401480270f120bb4017c0490bd9009e11a8233016a027401492412b1e014400586710f4e09ac24b810301f600a4ac783ed08920494373401d82ca0274006815d017e0cb416780290752003401492410f121e9c9dd8056803704f4564400d8016003400e818f25ee170484a87830b36009c00d802f017e049c015402fa5ee08fc81c8bc9064a2bd2013c5c10f0e42540c7956d0176330c2b99039047a25741918064803b003497b800b02ba059400e87e7059e00e401380bf0056141442580771625009e00692f7001600740b2815d0a6a04ac1e6802b004e05a45f340278f9e0b0c17e401d82ca063c97b8037003a049c81c401d817e08cc0a6802a801b4904014800d003a002c448802701120e14028867107da3bf406a87051291009e97b800b2b1a256c3918a2a801b002c00e92f70d664eec006862700fa009a006c00b0052490400683ed15a1007600e818a804f189c017401d805204f497b800b248200cc4ad925711560344564833d02fe23f445a833d18d2158c29784eb201e120a006d2f700520e149dd82eb07da02c45198001164e04c2005cb45008a4eec005800d1d1201c40149241004e) (q (ReplayFast.packedGroup 6 0x533c2d88559006e1aacaa38bd080ab03d403480d080a3009400e8057025a00fc00a8059001a1a4c278952100a200641cc8055000e012405585870a4a222c46788a10b6a3dda02ac12500aa02dc4bb4059804a030c18e80e50801009600e80c3007e081407f8025063a1aa402589f90e6e02cc58a8bdf0701009607f81f7003a015c02c803f002a003408080c7000e0154ac78024818f015c02480ab018d0406278812d01120404003804905ea2862080c12500aa183445940fb817e05a402089a728da197c55740c392c600fe01f80ff025201044d380690276030c2ac810b0f0e03f407c83ff0572019c21e8282818704a407f8041134e01a409d80fb022a20cc0b4878508020d2435f40698202040c49a403f8186495c006815300d201bc37d803e80d304c402c86fb00d104c627886592a9904b62b58058825303fc087802d01a2028c3c184610251043e07f810e825703dc07380ed0f7d04a615c86be80a7014c006412780de1cfc02b41258cb2195c02a40c78b0e07f203cc079018d04862b680c6823f1824063411d8c22031a08dc6350b4d044631a867681a31934068410f8c9e0342085c65101a1042628680d0820f143c06841058a120342081c66d01a1040633780d081ff083406840fd8b46034207cc5a501a103d62ce80d081e31e5c33240e59de20552070c37b0251012e778804a81bb1e841a640db8b32309a06cc94f01f9035e3578bb881ab43d45f1401980324c3a069c711018d006601e801901971bec06140c98c621f9a061d3bb015d030603780570cba21d45c180ad0e760a4c00640bb81760192029c693060a4f02021c4070085009600680c708d6078c02980d0804700940114015804a005200ec025003902f60128b6c817700947af40b9804a0402044c025011102de012811c8163009427d40af804a02c203dc02500f502b601281428157009423740a9804a17b2053c0251739029601289fe813b00945154099804a27ca04bc02516f1023e0128908811b009416f408b804a2a22043c025151d02060128d5e80ff00946c2407d804a351a039c02519b501c60128d4880df00946aa406d804a2c72035c02516b501a60128be080cb00946194063804a318a02fc02518cd017601289ae80b300946dd4057804a355a02ac0251b0d01460128cf4809300946b84047804a2fea022c02519e1010e0128b98807f00945d4403b804a30f2010c02516e100660128b86802700945c84011804a35ba006c0250076009401f80d1008636e402294b3008e354c00680c70ace1f446b680070aee360c33886092016250c62b8630801b00940238d53007e034402180451b7252cc00886d5002602246db856b001a35b4003810b1b05004e01280450502011c6a98db9007e010ca59801101a22a0c0ac8021003207dc0098d6d2a8202e41634013804a36dc2b58db90f321b542d4858726be22dc45d88b516f6245c461868f0f5a1a1439d8697183a004a00cc0250032104c02280471aa636dc2b58281007e03446dc8a8307fe08e411d90a907e610043c387810c82051c9bc8d6d089230040e3869f092a004a00cc025008a0a040ac8021008e354c6db856b007e03446dc94b30daa00441cc8799150642bc3838911111200640fb823b21520fcc0528d6d002600e4293813509d61a3c4ce4019804a00fc0688043008a004400c8db88043009401f80d1008601140088db91506008401b811f00ce104c0fb801980324b540038d6c808f00940218045150602fc0b48051009202241408771008e0e445f34051804a01146db804302a62902027c703018d004601286d5299a0094676804f011254840fb86d507de00fc06880431b7236dc00880071ada00340af856b1aa50046012803f01a236dc6dc8a7f1b0600642f5831f04ea09bc3a287470021013e012952103ee10943a6839f007e03446dc83eb01fe360c5838ad10f2e1e8c4fb83e3123605cc4228c372a82004a024c025007e03440218db9001635b40af810516b100fe36a8025299a009401f80431b722a0c1068fc50082269c6768055009202e441586d502d229ac5e080fb02ca02240278d6d190e360a024c025007e010c541804900be1c6c18c895080930094021803f041a01b44d38db71f8a012400a8a830ab220cc37780510161015610689a700820f64841806d12a21c6c2ac82d9106608ec1a48400809300fc02480450ff21ae2024c02500861b540a994cc808b00944c98b58807f009401dc2f71a2100ce0128ced19e21cfc67a402d934a0342014c59701a100960c592570dea00940148054804b00ec5b0802500522812012c18b006600b401240338d5243d407280f506462d52016c18b0d52060c4ea402596c200ec0bb86950016062c01486a901a200940b0817f18a60b8401f858d1ab100960c589d502ee2d8401d869500161aa487a83d1005a2a2c0128b85032a2f242c4865f087a02d4043402d96c200ec0bb8695031612743d0802902fe23ec80f8c5301a23a5c39d836080532d8401d869503163bc40148293063a1cec0168033001604449958161159203345b48b528067062c01482930eb205dc3e0923b16c2012477886a917be2e84022831d13f200cc4e08f3900b20bcc1b3403387262f5c496402d831600a43548b6102ee1a543d0849d005a2944030402d831600a418e8ef1005a) (ReplayFast.packedGroup 5 0x19ac398928108c9007e00380170056004c006823b04720fcc00e811701c605341ff8bc908921e141d38e6b0cd6036400f8bfd126618c406784f8803f002409283ff0476045c2248785000e00ac08c814d0d3e03cc35f807b0109007600380170056031408a87870c82035c6444017806200aa004c0090146037c07480eb01da24d40874009800e00ac00980090212043c08585611299004e3e7840308021e148004009800e00ac004814d001a08ec11c83f31216190401c8403005a03e4099815917260cac085808902261cbc23985dd08720632006c27b0105002607e81070215001e00380ff001202fc5338905005d002601f801500120034349800701fe00740209521134e015413f80130826005c087810b0caa160c3c3895508060c146488019073200ca00bc0130826001c07f8041134e5484004800d003a13ac051950f299e4fd441980af020a156401b802d0efe1e0c03394250dd9004e004800d000e03fc00e954907fe1e1c08580d1006e13ac32a954d015d002600380ff063a308c20080a30212024a003c0090026003400b80070012007400f95210089007e03784f10cb200fc00a86930f3200943bc839724f60ffc45d8413122e4cca00bc0070012022c07d40078012001c05f8a67120a03ea003c01d0012005c006873f007e005434986591b2a009c038800700fa161c011830521ba326c00f807280471964200840308260e5c1cf89550f32008a013cd950b1a1e5c060891111b223c460a8e6c802f0024009c31d11ae00c420087850129002601f8015003a07dc00b8019001200343498027017e004c18c9565087a03ba009c03f002a00740fb8017003200240068693004e196404f8029009e012c46287050025012e32c804500221e641cc804a809f001c00590910191012e2c3909926bd00a648888b503124bca013c00d0cb2008c3cc8399004a365439f88c5063e244403888b5000e4d7c03e402580de13c493a80f10b0e01fc00380108013005c00e8659040a07dc18e802505e25214275873b25e622ec48b87ad001202bc447804a804b00fc07286f4802f00fc00a8017004a22e446e874d00ea014a012c01703ee007401280750019005e00e865903ee027c00b8007004e01c4060914d214d009e005874d21220aac02d87e6802f0e7c0fb809f003a00fc00a8029084a009c00b804f0021005e08e801680530e7c32c807d26be22e445d88dd122e02b43d18029001a1aa4030402980de049c23393190f65009627892f2803b0144012801d0186021c01f80412a42269c02a80370f0e00a42018115014a0c6424d839c806f01044d38055019a548408580d12a1e))) (q (q (ReplayFast.packedGroup 4 0x534004821f07de10fc1408447088a0ffc0cf87870f021e1409587310eae158417785ff024a3bf47da8fc91e42254c097835d22e5001607b80e72a42001c01585010a16153c2ab8559279e10fc14083ff1792067c3c3878110564bf42ff804c80035484003802b002605340048017043e003411d823907e6051c00284eb106a007407180b50226044458a80350d5e116c00d860100220ffc20184390e5a000409281a7147605d404485f3017500061f785c5143a2bf405780e100020224312808f021a4cdc78f40018d22000400786d328663bda008c007002e00ac009800d04760fcc0028835003a044c00480b5162a116c00d860108c2038c088811709d608e40a395210f02007c21c80111f3a292c8fd4011882604942c28a3b02ea02242f980b900920044040856b0e29007e11d883508b6006ca908b2d089100760a680c5022a0e9c0504005800e005c0158013001a0fcc11c823b001200740a8811101c610a47668267018a00145e483a707a219ac06d80dd02da1a7c091401d800e00ac0098017001a08e41f9823b2a420534004801d01c60464089801f0872008c16783d70272046c22e801b09c618a2011c0070056004c53e83f707e608e40a68009002e008c0998159011205d40928a1d015e485407086910d920002011c03900ee) (ReplayFast.packedGroup 3 0x245c46187ad298e1a1439d80af017a2d3c0e040058006001c0108063005601d402e800500160004090805f03ee08141048659001200ec852859501120fb404892fd00f201dc06a8e2f0ac20442002c007011a00ac03a800103ee0014044958f214a00ec004c11f128500160108063008e305c01d924101a5000e07f800880035484003802b0026053400480170002039c002823907e64f3c00182ef001a0ffc21c8011001e1df404d400f87ae000c05780f7001e1e2401a8529133612649774011800e00ac00b8151024a003c0ae81590c5a09e47f0400f80ee026a006c785013500160038017000a03dca90802b0026)) (q (ReplayFast.packedGroup 2 0xe00180070086000c0038407012e032c0004003800602a2000c03d0162103c206800100d500160038005014e0052002c007019601b2001c40d000300242b1800700be000c0028065005601d4023805d011a22940a480008013001c001805f0cb200ac03a80470f320014032800100c607dc9af88bb116a) (ReplayFast.packedGroup 0 0x32000c04c8007081e00140004007813a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44542 : (runProg 6 (evenMask 217) (s44542,get4 s44542 0) p44542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h48 h52 h64 h84 h90 h96 h98 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u112 := (R u48 Z2454 48)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have good : Claims4 f s44542 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3422,Z7827,(R u1 Z4 1)⟩,⟨Z623,Z4403,Z623,Z623⟩,⟨(R (R Z1497 u94 94) u125 125),Z5229,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2242,Z6800,Z2242,Z2242⟩⟩,⟨⟨Z165,Z3665,Z165,Z165⟩,⟨(R u96 Z796 96),(R Z4715 u124 124),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1770,(R Z5353 u90 90),Z1770,Z1770⟩,⟨(R u48 Z2463 48),Z6985,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u7 Z336 7),Z3861,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u52 Z986 52),(R Z4891 u120 120),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1900,Z5553,Z1900,Z1900⟩,⟨(R u52 Z2677 52),Z7258,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z509,(R Z4167 u84 84),Z509,Z509⟩,⟨Z1177,(R (R Z5083 u84 84) u90 90),Z1177,Z1177⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5809 u124 124),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 Z2957 121),(R Z7578 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3471,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z653,(R Z4510 u127 127),Z653,Z653⟩,⟨(R Z1578 u32 32),Z5264,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2270,Z6834,Z2270,Z2270⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3710,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z851 65),(R Z4763 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1803,(R (R Z5379 u90 90) u120 120),Z1803,Z1803⟩,⟨(R u121 Z2535 121),Z7075,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z3911 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1062,Z4923,Z1062,Z1062⟩,⟨Z1931,Z5674,Z1931,Z1931⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7359 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z541,Z4238,Z541,Z541⟩,⟨(R u121 Z1276 121),(R (R Z5135 u84 84) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2125 121),(R Z5856 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3058 121),Z7618,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z705,Z4598,Z705,Z705⟩,⟨(R u96 Z1649 96),Z5286,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6865,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z294,Z3758,Z294,Z294⟩,⟨(R Z913 u84 84),Z4821,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1827,(R (R Z5407 u90 90) u127 127),Z1827,Z1827⟩,⟨(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R Z7133 u28 28),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z430 65),Z4030,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1090 30),(R Z5018 u120 120),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u7 Z1987 7),(R (R Z5705 u120 120) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2830,Z7422,Z2830,Z2830⟩⟩,⟨⟨(R Z572 u28 28),(R Z4274 u90 90),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1368,(R Z5168 u84 84),Z1368,Z1368⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z6733,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3323,Z7715,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3613,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z745 71),(R Z4646 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R Z5309 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u48 Z2411 48),Z6895,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u71 Z319 71),Z3818,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z954,Z4862,Z954,Z954⟩,⟨(R Z1866 u98 98),(R Z5480 u127 127),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2659,Z7212,Z2659,Z2659⟩⟩,⟨⟨Z479,Z4102,Z479,Z479⟩,⟨(R u7 Z1141 7),(R Z5058 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z5762,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2875 u120 120) u127 127),Z7468,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z588,Z4338,Z588,Z588⟩,⟨Z1389,(R (R (R Z5192 u84 84) u124 124) u127 127),Z1389,Z1389⟩,⟨Z2223,Z6761,Z2223,Z2223⟩,⟨Z3373,(R Z7763 u28 28),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3428,Z7837,(R u1 Z9 1)⟩,⟨Z631,(R Z4415 u124 124),Z631,Z631⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5233 u124 124),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u48 Z2247 48),Z6809,(R u48 Z2247 48),(R u48 Z2247 48)⟩⟩,⟨⟨(R Z188 u84 84),Z3672,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z811,(R (R Z4724 u120 120) u124 124),Z811,Z811⟩,⟨Z1787,(R (R Z5360 u90 90) u120 120),Z1787,Z1787⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),(R Z7012 u98 98),(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z3868,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1032,(R Z4896 u124 124),Z1032,Z1032⟩,⟨Z1908,(R Z5576 u127 127),Z1908,Z1908⟩,⟨(R u52 Z2681 52),(R Z7267 u98 98),(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨Z517,(R (R Z4179 u84 84) u120 120),Z517,Z517⟩,⟨Z1205,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1205,Z1205⟩,⟨(R u57 Z2091 57),Z5824,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7589 u28 28) u98 98),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3491,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z663,(R Z4547 u124 124),Z663,Z663⟩,⟨(R u96 Z1582 96),Z5268,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z6841 u28 28),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩⟩,⟨⟨Z269,Z3719,Z269,Z269⟩,⟨Z859,Z4775,Z859,Z859⟩,⟨Z1815,(R Z5384 u90 90),Z1815,Z1815⟩,⟨(R u121 Z2544 121),Z7082,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z387,Z3955,Z387,Z387⟩,⟨Z1072,(R Z4938 u90 90),Z1072,Z1072⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5685 u124 124),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2757,Z7392,Z2757,Z2757⟩⟩,⟨⟨Z546,(R Z4244 u120 120),Z546,Z546⟩,⟨(R Z1282 u90 90),(R (R Z5146 u84 84) u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2136,(R (R Z5861 u120 120) u127 127),Z2136,Z2136⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7636,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3551,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z714 7),(R Z4610 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5290 u124 124),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2339,Z6882,Z2339,Z2339⟩⟩,⟨⟨(R u7 Z302 7),Z3763,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z919,Z4838,Z919,Z919⟩,⟨Z1831,(R (R Z5411 u90 90) u127 127),Z1831,Z1831⟩,⟨(R u52 Z2620 52),Z7153,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z450,(R Z4042 u124 124),Z450,Z450⟩,⟨Z1108,(R Z5028 u127 127),Z1108,Z1108⟩,⟨(R u7 Z1995 7),(R Z5723 u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2836,Z7437,Z2836,Z2836⟩⟩,⟨⟨Z576,(R Z4295 u90 90),Z576,Z576⟩,⟨Z1373,(R Z5179 u84 84),Z1373,Z1373⟩,⟨Z2196,(R Z6738 u28 28),Z2196,Z2196⟩,⟨Z3328,(R Z7738 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3633,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z751 71),(R Z4688 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1723,(R Z5318 u90 90),Z1723,Z1723⟩,⟨Z2418,Z6900,Z2418,Z2418⟩⟩,⟨⟨(R u71 Z324 71),Z3825,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z966 u84 84),(R Z4867 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1870 u98 98) u116 116),(R Z5500 u120 120),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R Z2663 u116 116),Z7221,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z488,(R Z4115 u124 124),Z488,Z488⟩,⟨(R u7 Z1148 7),(R Z5065 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2042,(R Z5780 u120 120),Z2042,Z2042⟩,⟨(R u52 Z2885 52),Z7490,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z592,(R Z4359 u120 120),Z592,Z592⟩,⟨Z1393,(R Z5203 u90 90),Z1393,Z1393⟩,⟨Z2228,Z6780,Z2228,Z2228⟩,⟨Z3380,Z7776,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3443,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z641,Z4478,Z641,Z641⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5249,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u48 Z2253 48),Z6813,(R u48 Z2253 48),(R u48 Z2253 48)⟩⟩,⟨⟨(R Z192 u84 84),Z3689,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u1 Z823 1),(R Z4748 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,(R Z5368 u90 90),Z1791,Z1791⟩,⟨(R u57 Z2509 57),(R Z7043 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z344 7),Z3882,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1047,(R Z4904 u84 84),Z1047,Z1047⟩,⟨Z1919,(R Z5582 u124 124),Z1919,Z1919⟩,⟨(R u52 Z2685 52),Z7287,(R u52 Z2685 52),(R u52 Z2685 52)⟩⟩,⟨⟨Z523,(R (R Z4186 u84 84) u127 127),Z523,Z523⟩,⟨(R u96 Z1210 96),(R (R Z5100 u84 84) u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2099 57),(R Z5829 u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3021 57),(R Z7593 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3503,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z680,Z4570,Z680,Z680⟩,⟨Z1591,(R Z5274 u120 120),Z1591,Z1591⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6847 u28 28),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩⟩,⟨⟨Z286,Z3732,Z286,Z286⟩,⟨Z879,(R Z4782 u124 124),Z879,Z879⟩,⟨Z1819,(R Z5391 u90 90),Z1819,Z1819⟩,⟨(R u121 Z2551 121),Z7098,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z3978 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1076,(R (R Z4949 u90 90) u120 120),Z1076,Z1076⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z5696 u124 124),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7404,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z551,(R Z4249 u127 127),Z551,Z551⟩,⟨Z1341,(R (R Z5154 u84 84) u120 120),Z1341,Z1341⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5866 u120 120) u124 124),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7688 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z722 7),(R Z4619 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1668 1),(R Z5301 u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6887,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),Z3782,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z926,(R Z4846 u120 120),Z926,Z926⟩,⟨Z1836,(R (R (R Z5415 u90 90) u120 120) u124 124),Z1836,Z1836⟩,⟨Z2630,Z7159,Z2630,Z2630⟩⟩,⟨⟨Z459,(R Z4058 u90 90),Z459,Z459⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5045 u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2010 71),(R Z5745 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2848,(R Z7449 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z580,(R (R Z4307 u90 90) u124 124),Z580,Z580⟩,⟨Z1378,(R Z5183 u84 84),Z1378,Z1378⟩,⟨Z2210,Z6744,Z2210,Z2210⟩,⟨Z3341,(R (R Z7745 u28 28) u98 98),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z141,Z3642,Z141,Z141⟩,⟨(R u48 Z771 48),(R Z4700 u120 120),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1730,(R (R Z5326 u90 90) u127 127),Z1730,Z1730⟩,⟨(R (R Z2448 u112 112) u127 127),Z6925,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z3835,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z971,(R Z4873 u120 120),Z971,Z971⟩,⟨Z1879,(R (R Z5506 u120 120) u124 124),Z1879,Z1879⟩,⟨(R u52 Z2668 52),(R Z7238 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R Z492 u90 90),(R (R Z4128 u84 84) u90 90),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u71 Z1163 71),(R (R Z5071 u84 84) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2053,(R (R Z5788 u124 124) u127 127),Z2053,Z2053⟩,⟨(R u57 Z2939 57),Z7515,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z596,Z4374,Z596,Z596⟩,⟨(R u30 Z1450 30),(R (R Z5207 u90 90) u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2234,Z6786,Z2234,Z2234⟩,⟨Z3386,(R Z7798 u98 98),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3449,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z649,Z4495,Z649,Z649⟩,⟨Z1571,(R Z5256 u124 124),Z1571,Z1571⟩,⟨(R u48 Z2259 48),(R Z6829 u28 28),(R u48 Z2259 48),(R u48 Z2259 48)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3694,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z843 65),(R Z4758 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1796,(R (R Z5372 u90 90) u127 127),Z1796,Z1796⟩,⟨(R u57 Z2518 57),Z7053,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z364 71),Z3886,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1054,(R Z4916 u84 84),Z1054,Z1054⟩,⟨Z1923,Z5663,Z1923,Z1923⟩,⟨Z2719,Z7301,Z2719,Z2719⟩⟩,⟨⟨Z531,Z4221,Z531,Z531⟩,⟨(R u57 Z1239 57),(R (R Z5113 u84 84) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),(R (R Z5836 u120 120) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3031 57),(R Z7607 u98 98),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3519,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z701 u94 94) u110 110),(R Z4583 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5279,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2313,(R Z6856 u98 98),Z2313,Z2313⟩⟩,⟨⟨Z290,Z3738,Z290,Z290⟩,⟨Z897,(R Z4794 u90 90),Z897,Z897⟩,⟨Z1823,(R Z5403 u90 90),Z1823,Z1823⟩,⟨(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R Z7128 u28 28),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z422 65),Z4002,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u30 Z1081 30),(R Z4977 u124 124),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1977,(R Z5701 u127 127),Z1977,Z1977⟩,⟨(R Z2771 u125 125),Z7416,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z559,(R Z4254 u90 90),Z559,Z559⟩,⟨Z1361,(R (R Z5163 u84 84) u124 124),Z1361,Z1361⟩,⟨Z2166,(R (R Z5871 u124 124) u127 127),Z2166,Z2166⟩,⟨Z3319,(R Z7705 u98 98),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3608,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z736 71),(R Z4638 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1680,(R Z5305 u124 124),Z1680,Z1680⟩,⟨(R u48 Z2404 48),(R Z6891 u28 28),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R u7 Z315 7),Z3803,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z940,Z4853,Z940,Z940⟩,⟨Z1851,(R Z5452 u124 124),Z1851,Z1851⟩,⟨Z2655,Z7195,Z2655,Z2655⟩⟩,⟨⟨Z467,Z4068,Z467,Z467⟩,⟨(R u7 Z1132 7),(R Z5052 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z5755,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2864,(R Z7461 u98 98),Z2864,Z2864⟩⟩,⟨⟨Z584,Z4316,Z584,Z584⟩,⟨Z1385,(R (R Z5187 u84 84) u120 120),Z1385,Z1385⟩,⟨Z2219,(R Z6756 u98 98),Z2219,Z2219⟩,⟨Z3355,(R Z7753 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z161,Z3649,Z161,Z161⟩,⟨Z785,(R Z4706 u127 127),Z785,Z785⟩,⟨Z1735,(R (R Z5337 u90 90) u120 120),Z1735,Z1735⟩,⟨(R (R Z2452 u112 112) u127 127),Z6940,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z3854,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u52 Z977 52),(R Z4880 u120 120),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1895,(R Z5529 u120 120),Z1895,Z1895⟩,⟨(R u52 Z2672 52),(R Z7252 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z499,(R Z4136 u84 84),Z499,Z499⟩,⟨(R u71 Z1171 71),(R (R Z5077 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2078 u112 112),(R Z5804 u120 120),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2947 57),Z7552,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z609,Z4386,Z609,Z609⟩,⟨Z1485,(R Z5219 u120 120),Z1485,Z1485⟩,⟨Z2238,Z6793,Z2238,Z2238⟩,⟨Z3413,(R Z7808 u98 98),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3424,Z7831,(R u1 Z5 1)⟩,⟨Z625,Z4404,Z625,Z625⟩,⟨(R (R Z1498 u94 94) u125 125),Z5230,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u48 Z2243 48),Z6803,(R u48 Z2243 48),(R u48 Z2243 48)⟩⟩,⟨⟨Z166,Z3666,Z166,Z166⟩,⟨(R u96 Z798 96),(R Z4716 u124 124),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1773,(R Z5355 u90 90),Z1773,Z1773⟩,⟨(R u48 Z2472 48),(R Z6994 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u7 Z337 7),Z3863,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u52 Z989 52),(R Z4892 u124 124),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1902,(R Z5557 u124 124),Z1902,Z1902⟩,⟨(R u52 Z2678 52),Z7262,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z512,(R Z4168 u84 84),Z512,Z512⟩,⟨Z1182,(R (R Z5084 u84 84) u90 90),Z1182,Z1182⟩,⟨Z2083,(R Z5812 u124 124),Z2083,Z2083⟩,⟨(R u121 Z2961 121),Z7581,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3472,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z654,Z4535,Z654,Z654⟩,⟨Z1579,(R Z5265 u120 120),Z1579,Z1579⟩,⟨Z2272,Z6835,Z2272,Z2272⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3713,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z853 65),(R (R Z4765 u84 84) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1805,(R (R Z5380 u90 90) u124 124),Z1805,Z1805⟩,⟨(R u121 Z2538 121),Z7076,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z369 71),Z3915,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1064,Z4932,Z1064,Z1064⟩,⟨Z1937,Z5675,Z1937,Z1937⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7370 u98 98),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z543,Z4239,Z543,Z543⟩,⟨(R u121 Z1277 121),(R (R Z5136 u84 84) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),(R Z5857 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z7626,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z707 7),Z4602,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5287,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2332,Z6866,Z2332,Z2332⟩⟩,⟨⟨Z295,Z3759,Z295,Z295⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4823 u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u52 Z1828 52),(R Z5408 u90 90),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2613,Z7141,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z431 65),Z4031,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1093 30),(R Z5019 u124 124),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u7 Z1990 7),(R (R Z5706 u120 120) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2832,(R Z7424 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z573,(R Z4278 u90 90),Z573,Z573⟩,⟨Z1369,(R (R Z5169 u84 84) u120 120),Z1369,Z1369⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),Z6734,(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,⟨Z3324,Z7718,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3620,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z746 71),Z4675,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R (R Z5310 u120 120) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2412,Z6896,Z2412,Z2412⟩⟩,⟨⟨(R u71 Z320 71),Z3822,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z958,Z4863,Z958,Z958⟩,⟨(R (R Z1867 u98 98) u116 116),(R Z5496 u120 120),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R Z2660 u116 116),(R Z7217 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z481,Z4103,Z481,Z481⟩,⟨(R u7 Z1143 7),(R Z5059 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,(R Z5776 u120 120),Z2030,Z2030⟩,⟨(R (R Z2876 u120 120) u127 127),Z7469,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z589,Z4346,Z589,Z589⟩,⟨Z1390,(R Z5194 u90 90),Z1390,Z1390⟩,⟨Z2224,Z6772,Z2224,Z2224⟩,⟨Z3375,(R Z7765 u28 28),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3430,Z7843,(R u1 Z11 1)⟩,⟨Z632,(R Z4416 u124 124),Z632,Z632⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5234 u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u48 Z2248 48),(R Z6810 u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩⟩,⟨⟨Z189,Z3674,Z189,Z189⟩,⟨(R u1 Z814 1),(R (R Z4730 u124 124) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,(R (R Z5361 u90 90) u124 124),Z1788,Z1788⟩,⟨(R (R u48 Z2479 48) u64 64),Z7017,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z3875,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1034,(R Z4899 u124 124),Z1034,Z1034⟩,⟨Z1909,(R Z5578 u120 120),Z1909,Z1909⟩,⟨(R u52 Z2682 52),Z7273,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨Z518,(R (R Z4180 u84 84) u120 120),Z518,Z518⟩,⟨(R Z1206 u32 32),(R Z5096 u84 84),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2093 57),(R Z5825 u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3018,(R Z7590 u28 28),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u30 Z669 30),Z4554,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u96 Z1584 96),Z5269,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2290 u112 112),(R Z6843 u28 28),(R Z2290 u112 112),(R Z2290 u112 112)⟩⟩,⟨⟨Z270,Z3722,Z270,Z270⟩,⟨Z864,Z4776,Z864,Z864⟩,⟨Z1816,(R (R Z5387 u90 90) u120 120),Z1816,Z1816⟩,⟨(R u121 Z2547 121),Z7084,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3963 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1073,(R Z4946 u90 90),Z1073,Z1073⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5686 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2758,Z7398,Z2758,Z2758⟩⟩,⟨⟨Z547,(R Z4246 u124 124),Z547,Z547⟩,⟨(R u30 Z1294 30),(R Z5148 u84 84),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2140,(R (R Z5862 u124 124) u127 127),Z2140,Z2140⟩,⟨Z3231,(R Z7663 u98 98),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3564,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z716 7),(R Z4614 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R Z5291 u127 127),Z1659,Z1659⟩,⟨(R (R Z2342 u110 110) u125 125),Z6884,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z3775,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z921,Z4839,Z921,Z921⟩,⟨(R u52 Z1832 52),(R (R Z5412 u90 90) u120 120),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2623 52),Z7154,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z452,(R Z4043 u124 124),Z452,Z452⟩,⟨Z1114,(R Z5035 u127 127),Z1114,Z1114⟩,⟨(R u7 Z1996 7),(R Z5740 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2838,(R Z7444 u28 28),Z2838,Z2838⟩⟩,⟨⟨Z577,(R (R Z4302 u90 90) u120 120),Z577,Z577⟩,⟨Z1375,(R (R Z5180 u84 84) u120 120),Z1375,Z1375⟩,⟨Z2198,(R Z6740 u98 98),Z2198,Z2198⟩,⟨Z3335,(R (R Z7741 u28 28) u98 98),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3635,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z754,Z4695,Z754,Z754⟩,⟨Z1724,(R Z5321 u90 90),Z1724,Z1724⟩,⟨Z2427,Z6910,Z2427,Z2427⟩⟩,⟨⟨(R u71 Z325 71),Z3829,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z967 u84 84),Z4868,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,(R Z5501 u124 124),Z1871,Z1871⟩,⟨(R Z2664 u116 116),Z7222,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R Z489 u90 90),(R Z4116 u124 124),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u7 Z1149 7),(R Z5067 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u48 Z2044 48),(R Z5781 u124 124),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2888,(R Z7491 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z593,(R Z4362 u124 124),Z593,Z593⟩,⟨(R u96 Z1426 96),(R Z5204 u90 90),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2230,Z6782,Z2230,Z2230⟩,⟨Z3382,Z7777,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3445,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z644,Z4482,Z644,Z644⟩,⟨Z1553,Z5250,Z1553,Z1553⟩,⟨(R u48 Z2254 48),Z6814,(R u48 Z2254 48),(R u48 Z2254 48)⟩⟩,⟨⟨Z194,Z3690,Z194,Z194⟩,⟨(R u1 Z825 1),(R Z4749 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1792,(R Z5369 u90 90),Z1792,Z1792⟩,⟨(R u57 Z2512 57),Z7046,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z361 71),Z3883,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1049,(R (R Z4905 u84 84) u90 90),Z1049,Z1049⟩,⟨Z1920,(R (R Z5584 u120 120) u124 124),Z1920,Z1920⟩,⟨(R u52 Z2686 52),Z7291,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨Z525,(R Z4190 u90 90),Z525,Z525⟩,⟨(R u96 Z1222 96),(R Z5109 u84 84),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2102 57),(R Z5830 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3022 57),(R Z7594 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z683,Z4571,Z683,Z683⟩,⟨(R Z1605 u127 127),(R Z5275 u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6849,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩⟩,⟨⟨Z287,Z3733,Z287,Z287⟩,⟨Z882,(R Z4787 u90 90),Z882,Z882⟩,⟨Z1820,(R (R Z5394 u90 90) u120 120),Z1820,Z1820⟩,⟨Z2560,Z7104,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z415 65),(R Z3986 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1077,(R (R Z4950 u90 90) u124 124),Z1077,Z1077⟩,⟨(R (R Z1974 u110 110) u118 118),Z5698,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7408,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z553,(R Z4250 u127 127),Z553,Z553⟩,⟨Z1353,(R (R Z5155 u84 84) u124 124),Z1353,Z1353⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5867 u120 120) u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7692 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3574,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z723 7),Z4630,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1669 1),(R Z5302 u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2347 u125 125),Z6888,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z3799,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z932,(R Z4847 u124 124),Z932,Z932⟩,⟨(R u52 Z1837 52),(R (R (R Z5416 u90 90) u120 120) u127 127),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2632,Z7163,Z2632,Z2632⟩⟩,⟨⟨Z460,(R Z4060 u90 90),Z460,Z460⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5046 u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2012 71),(R Z5748 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2850,(R Z7450 u28 28),Z2850,Z2850⟩⟩,⟨⟨Z581,(R (R Z4308 u90 90) u124 124),Z581,Z581⟩,⟨Z1379,(R (R Z5184 u84 84) u120 120),Z1379,Z1379⟩,⟨Z2212,Z6745,Z2212,Z2212⟩,⟨Z3351,(R Z7749 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z153,Z3644,Z153,Z153⟩,⟨(R u48 Z773 48),(R Z4702 u124 124),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1732,(R Z5330 u90 90),Z1732,Z1732⟩,⟨(R Z2449 u112 112),Z6931,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u71 Z329 71),Z3837,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z973,(R Z4874 u124 124),Z973,Z973⟩,⟨Z1883,(R (R Z5507 u120 120) u127 127),Z1883,Z1883⟩,⟨(R u52 Z2669 52),Z7241,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z493,(R Z4130 u84 84),Z493,Z493⟩,⟨(R u71 Z1165 71),(R (R Z5072 u84 84) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2057,Z5790,Z2057,Z2057⟩,⟨(R u57 Z2940 57),Z7516,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z597,Z4376,Z597,Z597⟩,⟨(R u30 Z1455 30),Z5211,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2235,Z6788,Z2235,Z2235⟩,⟨Z3388,(R Z7799 u98 98),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z650,(R Z4502 u120 120),Z650,Z650⟩,⟨Z1572,(R Z5257 u127 127),Z1572,Z1572⟩,⟨(R u48 Z2260 48),(R Z6831 u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3696,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z845 65),(R Z4759 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,(R Z5374 u90 90),Z1797,Z1797⟩,⟨(R u57 Z2522 57),(R Z7058 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z365 71),Z3895,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1056,(R (R Z4918 u84 84) u120 120),Z1056,Z1056⟩,⟨Z1924,Z5666,Z1924,Z1924⟩,⟨Z2731,(R Z7322 u28 28),Z2731,Z2731⟩⟩,⟨⟨Z535,Z4223,Z535,Z535⟩,⟨(R u57 Z1242 57),(R Z5129 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2119 121),(R (R Z5837 u124 124) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3032 57),Z7613,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨Z35,Z3521,Z35,Z35⟩,⟨(R (R Z702 u94 94) u110 110),(R Z4584 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u96 Z1640 96),Z5281,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6858 u98 98),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨Z291,Z3739,Z291,Z291⟩,⟨Z909,(R (R Z4796 u90 90) u120 120),Z909,Z909⟩,⟨(R u52 Z1824 52),(R Z5404 u90 90),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z7129 u28 28) u98 98),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z4010,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1082,Z4991,Z1082,Z1082⟩,⟨(R u7 Z1981 7),(R Z5702 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2825,Z7418,Z2825,Z2825⟩⟩,⟨⟨Z561,(R Z4258 u90 90),Z561,Z561⟩,⟨(R Z1363 u28 28),(R (R Z5164 u84 84) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z5872 u120 120) u124 124) u127 127),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3320,(R Z7707 u98 98),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3609,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z739 71),(R Z4642 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),(R Z5306 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u48 Z2405 48),Z6892,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u7 Z316 7),Z3805,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z941,(R Z4856 u120 120),Z941,Z941⟩,⟨Z1853,(R Z5462 u124 124),Z1853,Z1853⟩,⟨Z2656,Z7198,Z2656,Z2656⟩⟩,⟨⟨Z470,Z4074,Z470,Z470⟩,⟨(R u7 Z1135 7),(R (R Z5054 u120 120) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z5757,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7463 u98 98),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z585,Z4322,Z585,Z585⟩,⟨Z1386,(R (R Z5188 u84 84) u124 124),Z1386,Z1386⟩,⟨Z2220,Z6757,Z2220,Z2220⟩,⟨Z3357,(R Z7754 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z162,Z3651,Z162,Z162⟩,⟨(R u96 Z787 96),(R Z4707 u127 127),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1736,(R (R Z5338 u90 90) u124 124),Z1736,Z1736⟩,⟨(R Z2453 u127 127),(R Z6961 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u71 Z333 71),Z3858,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u52 Z980 52),(R Z4881 u124 124),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1897,(R Z5530 u124 124),Z1897,Z1897⟩,⟨(R u52 Z2673 52),(R Z7253 u28 28),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z500,(R Z4142 u84 84),Z500,Z500⟩,⟨(R u71 Z1172 71),(R (R Z5078 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2079 u120 120),(R Z5805 u124 124),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7558,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z615,Z4388,Z615,Z615⟩,⟨Z1487,(R Z5220 u124 124),Z1487,Z1487⟩,⟨Z2239,Z6795,Z2239,Z2239⟩,⟨Z3415,(R Z7809 u98 98),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3425,Z7833,(R u1 Z6 1)⟩,⟨Z628,(R Z4410 u120 120),Z628,Z628⟩,⟨(R Z1499 u125 125),Z5231,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2245,Z6807,Z2245,Z2245⟩⟩,⟨⟨Z182,Z3670,Z182,Z182⟩,⟨(R u96 Z801 96),(R (R Z4722 u120 120) u124 124),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1779,(R Z5357 u90 90),Z1779,Z1779⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z7002,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z3864,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1023,(R Z4893 u127 127),Z1023,Z1023⟩,⟨Z1903,(R Z5574 u120 120),Z1903,Z1903⟩,⟨(R u52 Z2679 52),Z7264,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨Z514,(R Z4172 u84 84),Z514,Z514⟩,⟨Z1195,(R (R (R Z5085 u84 84) u90 90) u120 120),Z1195,Z1195⟩,⟨(R u57 Z2086 57),(R (R Z5814 u120 120) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2962 121),Z7582,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3488,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u30 Z655 30),Z4536,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u96 Z1580 96),(R Z5266 u124 124),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2277,(R Z6839 u28 28),Z2277,Z2277⟩⟩,⟨⟨Z247,Z3716,Z247,Z247⟩,⟨(R u65 Z854 65),(R (R Z4766 u84 84) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1813,(R (R Z5381 u90 90) u127 127),Z1813,Z1813⟩,⟨(R u121 Z2541 121),Z7078,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z370 71),Z3931,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1067,Z4933,Z1067,Z1067⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5678 u124 124),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7373 u98 98),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z544,(R Z4241 u120 120),Z544,Z544⟩,⟨(R u121 Z1279 121),(R Z5142 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),(R Z5858 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3060 121),Z7627,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z710 7),Z4603,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5288,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2334,Z6874,Z2334,Z2334⟩⟩,⟨⟨Z296,Z3760,Z296,Z296⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4824 u124 124),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1829,(R (R Z5409 u90 90) u120 120),Z1829,Z1829⟩,⟨(R u52 Z2616 52),(R Z7145 u98 98),(R u52 Z2616 52),(R u52 Z2616 52)⟩⟩,⟨⟨Z436,Z4034,Z436,Z436⟩,⟨Z1103,Z5021,Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R (R Z5707 u124 124) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2833,Z7427,Z2833,Z2833⟩⟩,⟨⟨Z574,(R Z4282 u90 90),Z574,Z574⟩,⟨Z1370,(R (R Z5170 u84 84) u124 124),Z1370,Z1370⟩,⟨Z2189,Z6735,Z2189,Z2189⟩,⟨Z3326,Z7727,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3627,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z748 71),(R Z4683 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1706 u98 98),(R (R Z5311 u120 120) u127 127),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2413,Z6897,Z2413,Z2413⟩⟩,⟨⟨(R u71 Z321 71),Z3823,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z961,(R Z4865 u120 120),Z961,Z961⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z5497 u124 124),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R Z2661 u116 116),Z7218,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z484,(R Z4110 u120 120),Z484,Z484⟩,⟨(R u7 Z1145 7),(R Z5063 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u48 Z2035 48),(R Z5777 u124 124),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2877 u127 127),Z7471,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z590,Z4350,Z590,Z590⟩,⟨Z1391,(R Z5198 u90 90),Z1391,Z1391⟩,⟨Z2225,Z6774,Z2225,Z2225⟩,⟨Z3376,(R Z7767 u28 28),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3437,Z7847,(R u1 Z12 1)⟩,⟨Z635,(R Z4418 u127 127),Z635,Z635⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5247,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u48 Z2249 48),Z6811,(R u48 Z2249 48),(R u48 Z2249 48)⟩⟩,⟨⟨(R Z190 u84 84),Z3675,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u1 Z817 1),(R (R Z4731 u124 124) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1789,(R (R Z5362 u90 90) u127 127),Z1789,Z1789⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z7031,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z3880,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1044,(R (R Z4901 u120 120) u124 124),Z1044,Z1044⟩,⟨Z1911,(R Z5579 u124 124),Z1911,Z1911⟩,⟨(R u52 Z2683 52),Z7275,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z519,(R (R Z4182 u84 84) u124 124),Z519,Z519⟩,⟨(R Z1207 u32 32),(R Z5097 u84 84),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2095 57),(R Z5826 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3019 57),(R Z7591 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3500,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z674 u46 46),Z4558,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u96 Z1585 96),Z5271,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z6844 u28 28),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩⟩,⟨⟨Z272,Z3725,Z272,Z272⟩,⟨Z875,Z4778,Z875,Z875⟩,⟨Z1817,(R (R Z5388 u90 90) u124 124),Z1817,Z1817⟩,⟨(R u121 Z2548 121),Z7096,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3967 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1074,(R Z4947 u90 90),Z1074,Z1074⟩,⟨Z1954,Z5693,Z1954,Z1954⟩,⟨Z2761,Z7400,Z2761,Z2761⟩⟩,⟨⟨Z548,(R Z4247 u124 124),Z548,Z548⟩,⟨(R u30 Z1305 30),(R Z5151 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2145,(R Z5863 u120 120),Z2145,Z2145⟩,⟨(R (R Z3232 u61 61) u64 64),Z7667,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3568,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z719 7),(R Z4615 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),Z5299,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6885,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z3776,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z922,Z4840,Z922,Z922⟩,⟨Z1833,(R (R Z5413 u90 90) u124 124),Z1833,Z1833⟩,⟨Z2625,Z7155,Z2625,Z2625⟩⟩,⟨⟨Z453,(R Z4044 u124 124),Z453,Z453⟩,⟨(R Z1123 u94 94),Z5042,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1997 7),(R Z5741 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2839,(R (R Z7445 u28 28) u98 98),Z2839,Z2839⟩⟩,⟨⟨Z578,(R (R Z4304 u90 90) u120 120),Z578,Z578⟩,⟨Z1376,(R (R Z5181 u84 84) u124 124),Z1376,Z1376⟩,⟨Z2204,Z6741,Z2204,Z2204⟩,⟨Z3337,(R (R Z7743 u28 28) u98 98),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3637,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z758,Z4696,Z758,Z758⟩,⟨Z1726,(R (R Z5324 u90 90) u120 120),Z1726,Z1726⟩,⟨Z2438,Z6920,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z326 71),Z3830,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z968 u84 84),Z4870,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1873,(R Z5504 u124 124),Z1873,Z1873⟩,⟨Z2665,Z7223,Z2665,Z2665⟩⟩,⟨⟨(R Z490 u90 90),(R Z4118 u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u71 Z1158 71),(R Z5068 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u48 Z2047 48),(R Z5784 u124 124),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u52 Z2897 52),Z7494,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z594,(R Z4363 u124 124),Z594,Z594⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R Z5205 u90 90) u120 120),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨Z2232,(R Z6783 u28 28),Z2232,Z2232⟩,⟨Z3384,Z7790,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3446,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z646,Z4490,Z646,Z646⟩,⟨Z1564,Z5254,Z1564,Z1564⟩,⟨(R u48 Z2255 48),Z6815,(R u48 Z2255 48),(R u48 Z2255 48)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3691,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u1 Z827 1),(R Z4754 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1793,(R (R Z5370 u90 90) u120 120),Z1793,Z1793⟩,⟨(R u57 Z2515 57),Z7049,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z362 71),Z3884,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1051,(R Z4907 u84 84),Z1051,Z1051⟩,⟨Z1921,Z5655,Z1921,Z1921⟩,⟨(R u52 Z2689 52),(R Z7297 u28 28),(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨Z526,Z4200,Z526,Z526⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5110 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2112 121),(R Z5833 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3029 57),(R Z7596 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z689,(R Z4578 u120 120),Z689,Z689⟩,⟨(R u96 Z1637 96),(R Z5276 u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2295,Z6851,Z2295,Z2295⟩⟩,⟨⟨Z288,Z3735,Z288,Z288⟩,⟨Z885,(R Z4790 u90 90),Z885,Z885⟩,⟨(R u52 Z1821 52),(R (R Z5395 u90 90) u124 124),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2576 52),(R Z7118 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u65 Z418 65),Z3990,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1078 30),Z4973,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z5699 u120 120),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7412,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z555,(R Z4251 u127 127),Z555,Z555⟩,⟨Z1355,(R Z5159 u84 84),Z1355,Z1355⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5868 u124 124) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3317,(R Z7694 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3579,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z725 7),Z4631,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),Z5303,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2401,Z6889,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z310 7),Z3800,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z935,(R Z4848 u127 127),Z935,Z935⟩,⟨(R u52 Z1838 52),(R (R (R Z5417 u90 90) u124 124) u127 127),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2651,Z7167,Z2651,Z2651⟩⟩,⟨⟨Z461,Z4062,Z461,Z461⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5048 u120 120),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2013 71),(R (R Z5750 u120 120) u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2851,(R Z7452 u28 28),Z2851,Z2851⟩⟩,⟨⟨Z582,(R (R Z4310 u90 90) u127 127),Z582,Z582⟩,⟨Z1381,(R (R Z5185 u84 84) u124 124),Z1381,Z1381⟩,⟨Z2214,Z6753,Z2214,Z2214⟩,⟨Z3352,(R Z7750 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z155,Z3645,Z155,Z155⟩,⟨(R u48 Z776 48),(R Z4703 u124 124),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1733,(R Z5334 u90 90),Z1733,Z1733⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6936 u28 28),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z3839,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u52 Z974 52),(R Z4875 u127 127),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1893,(R (R Z5508 u124 124) u127 127),Z1893,Z1893⟩,⟨(R u52 Z2670 52),(R (R Z7249 u28 28) u98 98),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z496,(R Z4131 u84 84),Z496,Z496⟩,⟨(R u71 Z1167 71),(R (R Z5074 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2069,(R Z5793 u120 120),Z2069,Z2069⟩,⟨(R u57 Z2945 57),(R Z7539 u98 98),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z598,Z4382,Z598,Z598⟩,⟨Z1461,Z5214,Z1461,Z1461⟩,⟨Z2236,Z6789,Z2236,Z2236⟩,⟨Z3390,(R Z7800 u98 98),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3469,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z651,(R Z4506 u124 124),Z651,Z651⟩,⟨(R Z1574 u32 32),Z5258,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u48 Z2261 48),Z6832,(R u48 Z2261 48),(R u48 Z2261 48)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3707,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z847 65),(R Z4760 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1799,(R Z5376 u90 90),Z1799,Z1799⟩,⟨(R u57 Z2524 57),Z7069,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z366 71),Z3898,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1058,(R (R Z4919 u84 84) u124 124),Z1058,Z1058⟩,⟨Z1925,Z5668,Z1925,Z1925⟩,⟨Z2735,Z7329,Z2735,Z2735⟩⟩,⟨⟨Z538,Z4235,Z538,Z538⟩,⟨(R u57 Z1248 57),(R Z5132 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2121 121),(R Z5854 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3033 57),Z7614,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3522,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z703 u94 94) u110 110),(R Z4586 u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5283 u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6859 u98 98),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨Z292,Z3754,Z292,Z292⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4797 u90 90) u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1825,(R (R Z5405 u90 90) u120 120),Z1825,Z1825⟩,⟨(R (R (R Z2610 u98 98) u116 116) u122 122),(R Z7130 u28 28),(R (R (R Z2610 u98 98) u116 116) u122 122),(R (R (R Z2610 u98 98) u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z427 65),Z4014,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u30 Z1084 30),(R Z5000 u124 124),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u7 Z1984 7),(R Z5703 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2826,Z7419,Z2826,Z2826⟩⟩,⟨⟨Z564,(R Z4260 u90 90),Z564,Z564⟩,⟨(R Z1364 u28 28),(R Z5166 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6713,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3321,Z7712,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3610,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u71 Z740 71),(R Z4643 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),(R Z5307 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u48 Z2407 48),(R Z6893 u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R u7 Z317 7),Z3806,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z942,(R Z4857 u124 124),Z942,Z942⟩,⟨Z1862,Z5475,Z1862,Z1862⟩,⟨Z2657,Z7199,Z2657,Z2657⟩⟩,⟨⟨Z473,Z4082,Z473,Z473⟩,⟨(R u7 Z1137 7),(R (R Z5056 u124 124) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),(R Z5758 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7464 u98 98),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z586,Z4330,Z586,Z586⟩,⟨Z1387,(R (R (R Z5190 u84 84) u120 120) u124 124),Z1387,Z1387⟩,⟨Z2221,Z6759,Z2221,Z2221⟩,⟨Z3359,(R Z7756 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z163,Z3661,Z163,Z163⟩,⟨(R u96 Z790 96),(R Z4708 u127 127),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1738,(R (R Z5339 u90 90) u127 127),Z1738,Z1738⟩,⟨(R u48 Z2459 48),Z6975,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z334,Z3859,Z334,Z334⟩,⟨Z982,(R Z4882 u127 127),Z982,Z982⟩,⟨Z1898,Z5545,Z1898,Z1898⟩,⟨(R u52 Z2674 52),(R Z7254 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z503,(R Z4150 u84 84),Z503,Z503⟩,⟨(R u71 Z1174 71),(R (R Z5080 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5806 u127 127),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u121 Z2955 121),Z7561,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z620,Z4390,Z620,Z620⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5221 u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2240,(R Z6796 u28 28),Z2240,Z2240⟩,⟨Z3417,(R Z7812 u98 98),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3427,Z7834,(R u1 Z7 1)⟩,⟨Z629,(R Z4414 u124 124),Z629,Z629⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5232 u120 120),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2246,(R Z6808 u28 28),Z2246,Z2246⟩⟩,⟨⟨Z185,Z3671,Z185,Z185⟩,⟨(R Z806 u112 112),(R (R Z4723 u120 120) u124 124),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1782,(R Z5359 u90 90),Z1782,Z1782⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R Z7009 u98 98),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z3866,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1030,(R Z4895 u120 120),Z1030,Z1030⟩,⟨Z1905,(R Z5575 u124 124),Z1905,Z1905⟩,⟨(R u52 Z2680 52),(R Z7265 u98 98),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z515,(R (R Z4177 u84 84) u120 120),Z515,Z515⟩,⟨(R Z1203 u32 32),(R (R (R Z5086 u84 84) u90 90) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2089 57),(R (R Z5816 u124 124) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),(R Z7588 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3489,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z657,(R Z4542 u120 120),Z657,Z657⟩,⟨(R u96 Z1581 96),(R Z5267 u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2283,(R (R Z6840 u28 28) u98 98),Z2283,Z2283⟩⟩,⟨⟨Z268,Z3718,Z268,Z268⟩,⟨(R u65 Z856 65),Z4773,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1814,(R Z5382 u90 90),Z1814,Z1814⟩,⟨(R u121 Z2542 121),Z7079,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z386,Z3939,Z386,Z386⟩,⟨Z1070,(R Z4935 u124 124),Z1070,Z1070⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5679 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7378,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z545,(R Z4242 u120 120),Z545,Z545⟩,⟨(R u121 Z1280 121),(R Z5143 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2131,(R (R Z5860 u120 120) u124 124),Z2131,Z2131⟩,⟨(R (R Z3069 u124 124) u127 127),Z7631,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z713 7),Z4606,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5289 u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2336,Z6878,Z2336,Z2336⟩⟩,⟨⟨Z297,Z3762,Z297,Z297⟩,⟨Z917,(R Z4825 u127 127),Z917,Z917⟩,⟨(R u52 Z1830 52),(R (R Z5410 u90 90) u124 124),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2619 52),(R Z7149 u98 98),(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z440,(R Z4038 u120 120),Z440,Z440⟩,⟨Z1105,Z5023,Z1105,Z1105⟩,⟨(R u7 Z1993 7),(R Z5715 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2834,(R Z7434 u28 28),Z2834,Z2834⟩⟩,⟨⟨Z575,(R Z4294 u90 90),Z575,Z575⟩,⟨Z1372,(R Z5178 u84 84),Z1372,Z1372⟩,⟨Z2194,Z6737,Z2194,Z2194⟩,⟨Z3327,(R Z7737 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3632,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z749 71),(R Z4684 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1714,(R (R Z5312 u124 124) u127 127),Z1714,Z1714⟩,⟨Z2415,Z6898,Z2415,Z2415⟩⟩,⟨⟨(R u71 Z322 71),Z3824,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z964 u84 84),(R Z4866 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1869 u116 116),(R Z5498 u127 127),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2662 u116 116),Z7220,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4114 u124 124),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u7 Z1146 7),(R Z5064 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u48 Z2041 48),(R Z5778 u127 127),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u52 Z2884 52),Z7483,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z591,Z4354,Z591,Z591⟩,⟨Z1392,(R Z5202 u90 90),Z1392,Z1392⟩,⟨Z2226,Z6779,Z2226,Z2226⟩,⟨Z3378,(R Z7769 u98 98),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3441,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z637,Z4473,Z637,Z637⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5248,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2252,Z6812,Z2252,Z2252⟩⟩,⟨⟨(R Z191 u84 84),Z3677,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u1 Z819 1),(R (R Z4732 u124 124) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1790,(R Z5363 u90 90),Z1790,Z1790⟩,⟨Z2507,Z7042,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z343 7),Z3881,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1046,(R (R Z4903 u124 124) u127 127),Z1046,Z1046⟩,⟨Z1914,(R Z5580 u127 127),Z1914,Z1914⟩,⟨(R u52 Z2684 52),Z7286,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨Z522,(R (R Z4184 u84 84) u124 124),Z522,Z522⟩,⟨(R Z1208 u32 32),(R (R Z5099 u84 84) u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2097 57),(R Z5827 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3020 57),(R Z7592 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3501,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z679,Z4566,Z679,Z679⟩,⟨Z1590,Z5273,Z1590,Z1590⟩,⟨(R Z2292 u124 124),(R Z6845 u28 28),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z284,Z3729,Z284,Z284⟩,⟨Z877,Z4780,Z877,Z877⟩,⟨Z1818,(R (R Z5389 u90 90) u127 127),Z1818,Z1818⟩,⟨(R u121 Z2550 121),(R Z7097 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3974,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1075,(R Z4948 u90 90),Z1075,Z1075⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z5695 u120 120),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨Z2764,(R Z7401 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z550,(R Z4248 u124 124),Z550,Z550⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5152 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2151,(R Z5864 u124 124),Z2151,Z2151⟩,⟨(R (R Z3233 u61 61) u64 64),Z7668,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3570,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z720 7),(R Z4618 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R Z5300 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6886,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z3778,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z924,Z4845,Z924,Z924⟩,⟨(R u52 Z1834 52),(R (R Z5414 u90 90) u127 127),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2629,Z7158,Z2629,Z2629⟩⟩,⟨⟨Z456,(R Z4046 u127 127),Z456,Z456⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5044 u120 120),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2007 71),(R Z5742 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2840,(R Z7446 u28 28),Z2840,Z2840⟩⟩,⟨⟨Z579,(R (R Z4306 u90 90) u124 124),Z579,Z579⟩,⟨Z1377,(R (R Z5182 u84 84) u127 127),Z1377,Z1377⟩,⟨Z2207,Z6743,Z2207,Z2207⟩,⟨Z3339,(R (R Z7744 u28 28) u98 98),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3641,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u48 Z765 48),(R Z4699 u120 120),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1729,(R (R Z5325 u90 90) u124 124),Z1729,Z1729⟩,⟨Z2440,(R Z6922 u28 28),Z2440,Z2440⟩⟩,⟨⟨(R u71 Z327 71),Z3833,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z969,Z4871,Z969,Z969⟩,⟨Z1874,(R Z5505 u127 127),Z1874,Z1874⟩,⟨(R u52 Z2667 52),Z7224,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4126 u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u71 Z1161 71),(R (R Z5070 u84 84) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u48 Z2048 48),(R (R Z5786 u120 120) u124 124),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7512 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z595,(R Z4366 u127 127),Z595,Z595⟩,⟨Z1447,(R (R Z5206 u90 90) u124 124),Z1447,Z1447⟩,⟨Z2233,(R Z6785 u98 98),Z2233,Z2233⟩,⟨Z3385,Z7791,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3447,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z647,Z4494,Z647,Z647⟩,⟨Z1566,(R Z5255 u120 120),Z1566,Z1566⟩,⟨Z2258,Z6817,Z2258,Z2258⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3692,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z840 65),(R Z4756 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,(R (R Z5371 u90 90) u124 124),Z1794,Z1794⟩,⟨(R u57 Z2516 57),Z7050,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z363 71),Z3885,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1053,(R Z4915 u84 84),Z1053,Z1053⟩,⟨Z1922,(R Z5661 u124 124),Z1922,Z1922⟩,⟨(R u52 Z2690 52),Z7300,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨Z529,Z4218,Z529,Z529⟩,⟨Z1235,(R (R Z5112 u84 84) u120 120),Z1235,Z1235⟩,⟨(R u121 Z2115 121),(R (R Z5835 u120 120) u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3030 57),(R Z7605 u98 98),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3517,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z699 u94 94),(R Z4582 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u96 Z1638 96),Z5277,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2310,Z6852,Z2310,Z2310⟩⟩,⟨⟨Z289,Z3737,Z289,Z289⟩,⟨Z887,(R Z4793 u90 90),Z887,Z887⟩,⟨Z1822,(R (R Z5396 u90 90) u127 127),Z1822,Z1822⟩,⟨(R (R Z2585 u54 54) u58 58),Z7124,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z421 65),Z3994,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1079,(R Z4976 u120 120),Z1079,Z1079⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R Z5700 u124 124),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7413 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z557,(R Z4252 u127 127),Z557,Z557⟩,⟨Z1358,(R (R Z5162 u84 84) u120 120),Z1358,Z1358⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5869 u120 120) u124 124),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3318,Z7698,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3606,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z733 71),Z4632,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1675 1),(R Z5304 u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u48 Z2402 48),Z6890,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R u7 Z314 7),Z3801,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z938,Z4850,Z938,Z938⟩,⟨Z1849,(R Z5429 u124 124),Z1849,Z1849⟩,⟨Z2652,(R Z7192 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z462,Z4066,Z462,Z462⟩,⟨Z1129,(R Z5049 u124 124),Z1129,Z1129⟩,⟨(R u71 Z2016 71),(R (R Z5752 u124 124) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2863,Z7454,Z2863,Z2863⟩⟩,⟨⟨Z583,Z4314,Z583,Z583⟩,⟨Z1384,(R (R Z5186 u84 84) u127 127),Z1384,Z1384⟩,⟨Z2217,(R Z6754 u28 28),Z2217,Z2217⟩,⟨Z3353,(R Z7751 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z158,Z3647,Z158,Z158⟩,⟨(R Z779 u32 32),(R Z4704 u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1734,(R Z5335 u90 90),Z1734,Z1734⟩,⟨(R (R Z2451 u112 112) u127 127),Z6939,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z3840,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z976,Z4877,Z976,Z976⟩,⟨Z1894,Z5526,Z1894,Z1894⟩,⟨(R u52 Z2671 52),(R Z7250 u28 28),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z497,(R Z4134 u84 84),Z497,Z497⟩,⟨(R u71 Z1169 71),(R (R Z5076 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5794 u124 124),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z2946 57),Z7547,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z599,Z4384,Z599,Z599⟩,⟨Z1484,Z5218,Z1484,Z1484⟩,⟨Z2237,Z6790,Z2237,Z2237⟩,⟨Z3412,(R Z7804 u98 98),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z652,(R Z4508 u124 124),Z652,Z652⟩,⟨(R Z1577 u32 32),Z5260,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2266,Z6833,Z2266,Z2266⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3708,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z849 65),(R Z4762 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1802,(R Z5378 u90 90),Z1802,Z1802⟩,⟨(R u57 Z2525 57),(R Z7072 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z3903 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1060,(R Z4921 u90 90),Z1060,Z1060⟩,⟨Z1928,(R Z5670 u124 124),Z1928,Z1928⟩,⟨Z2738,(R Z7357 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z540,Z4237,Z540,Z540⟩,⟨(R u121 Z1274 121),(R Z5133 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2123 121),(R Z5855 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3034 57),Z7615,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3524,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z704 u94 94) u110 110),Z4590,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5284 u127 127),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6864,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨Z293,Z3756,Z293,Z293⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4798 u90 90) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u52 Z1826 52),(R (R Z5406 u90 90) u124 124),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z7132 u28 28),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z428 65),Z4018,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1088,Z5015,Z1088,Z1088⟩,⟨(R u7 Z1986 7),(R Z5704 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2827,Z7420,Z2827,Z2827⟩⟩,⟨⟨(R Z569 u28 28),(R Z4266 u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1365 u28 28),(R Z5167 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2186 u98 98) u122 122),Z6724,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3322,Z7713,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,Z3611,Z88,Z88⟩,⟨(R u71 Z742 71),(R Z4644 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R Z5308 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u48 Z2409 48),Z6894,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u71 Z318 71),Z3808,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z943,Z4859,Z943,Z943⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z5479 u124 124),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2658,(R Z7205 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z477,Z4086,Z477,Z477⟩,⟨(R u7 Z1139 7),(R (R Z5057 u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),(R Z5759 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2874 u120 120),(R Z7465 u98 98),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z587,Z4334,Z587,Z587⟩,⟨Z1388,(R (R (R Z5191 u84 84) u120 120) u127 127),Z1388,Z1388⟩,⟨Z2222,Z6760,Z2222,Z2222⟩,⟨Z3372,(R Z7759 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z164,Z3663,Z164,Z164⟩,⟨Z795,(R Z4713 u124 124),Z795,Z795⟩,⟨Z1765,(R Z5352 u90 90),Z1765,Z1765⟩,⟨(R u48 Z2461 48),Z6979,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u7 Z335 7),Z3860,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u52 Z983 52),Z4889,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1899,Z5551,Z1899,Z1899⟩,⟨(R u52 Z2675 52),(R Z7256 u28 28),(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨Z506,(R Z4154 u84 84),Z506,Z506⟩,⟨(R u71 Z1175 71),(R (R Z5082 u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5808 u120 120),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 Z2956 121),(R Z7568 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z621,Z4402,Z621,Z621⟩,⟨(R (R Z1496 u94 94) u125 125),Z5225,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2241,Z6799,Z2241,Z2241⟩,⟨Z3420,Z7823,Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44542 ok44542)
