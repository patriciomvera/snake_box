import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s19498 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963870381587218472) (lf 90117) (lf 90117)) (node (lf 6936768500368374268044) (lf 7674539163777948139528) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 8043744303020015894674) (lf 3440925)) (node (node (lf 112161729912964) (lf 981883680853590068) (lf 112161729912964) (lf 112161729912964)) (node (lf 9002857884217955877012) (lf 792710506137124876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1827037) (lf 3473749)) (node (node (lf 1515669) (lf 1026938369496236096) (lf 1515669) (lf 1515669)) (node (lf 13624729795) (lf 7010591501604692099110) (lf 13624729795) (lf 13624729795)) (lf 58830516477995) (lf 9060614172)) (node (node (lf 88859811120685952419553286) (lf 1103473178103300116) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1053955576194228418) (lf 2023639) (lf 1053967664244621323))) (node (node (node (lf 1335431) (lf 1117004865827602472) (lf 1335431) (lf 1335431)) (node (lf 1450159) (lf 6494019600652427411464) (lf 1450159) (lf 1450159)) (lf 65427317907527) (lf 3195179)) (node (node (lf 3288473609) (lf 1053941276368257076) (lf 3288473609) (lf 3288473609)) (node (lf 31339772813353) (lf 7674755343157132083220) (lf 31339772813353) (lf 31339772813353)) (lf 1876069) (lf 3342687)) (node (node (lf 156132597514252) (lf 9150611993433217990732) (lf 156132597514252) (lf 156132597514252)) (node (lf 14295867589) (lf 936845485422542896) (lf 14295867589) (lf 14295867589)) (lf 15906676909) (lf 1026915279751708683)) (node (node (lf 57728185999399) (lf 1103492970520854566) (lf 57728185999399) (lf 57728185999399)) (lf 112713566560397) (lf 1941725) (lf 918833285130780700))) (node (node (node (lf 13221568645) (lf 1117021358502264872) (lf 13221568645) (lf 13221568645)) (node (lf 1450156) (lf 6124985642184786214924) (lf 1450156) (lf 1450156)) (lf 1794139) (lf 3522869)) (node (node (lf 7748434236364146507923) (lf 963870383332311094) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 7674638252865355120666) (lf 34638576050203) (lf 34638576050203)) (lf 1892455) (lf 3506539)) (node (node (lf 15235063971) (lf 1026940569324912730) (lf 15235063971) (lf 15235063971)) (lf 98531217821735768159698950) (lf 974931) (lf 100059853537291)) (node (node (lf 90067113590792198824411146) (lf 1103509464403476536) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 6375989319) (lf 3260675) (lf 1026932871938015260))) (node (node (node (lf 1188959098322862084) (lf 963864885774172204) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 6863008549520194945170) (lf 6493992581253686394892) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1810645) (lf 3162439)) (node (node (lf 954862087049461892) (lf 9150539925943575281722) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738356244535) (lf 7305703376888051138596) (lf 35738356244535) (lf 35738356244535)) (lf 66527500755045) (lf 3539321)) (node (node (lf 125906229436579) (lf 1103472077786349576) (lf 125906229436579) (lf 125906229436579)) (lf 15637979273) (lf 2040053) (lf 7516717063)) (node (node (lf 24741897609229) (lf 5534689829625983565832) (lf 24741897609229) (lf 24741897609229)) (lf 14027448525) (lf 3260687) (lf 954857684640038952)))) (node (node (node (node (lf 155659) (lf 102262098051112) (lf 155659) (lf 155659)) (node (lf 8707709974640019669132) (lf 6789140484234552836104) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1531272257522515988) (lf 3195173)) (node (node (lf 647185) (lf 98963563216948) (lf 647185) (lf 647185)) (node (lf 31339772698647) (lf 1044912086343942156) (lf 31339772698647) (lf 31339772698647)) (lf 6913040483) (lf 3211609)) (node (node (lf 1269787) (lf 1026940568519524416) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 7674674288259443916838) (lf 15235375299) (lf 15235375299)) (lf 1630361895557480490) (lf 98959536488459)) (node (node (lf 1035923583015338118) (lf 1103496267847827476) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1679437) (lf 16577650871) (lf 126451354222603))) (node (node (node (lf 873787397950718084) (lf 1117009263874179112) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12819226791) (lf 7674638242969750470664) (lf 12819226791) (lf 12819226791)) (lf 1108007568553951430) (lf 3440941)) (node (node (lf 1543675923) (lf 9150422830154240180278) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136297) (lf 6493992586751244533782) (lf 66524279136297) (lf 66524279136297)) (lf 1603338648727339044) (lf 3424613)) (node (node (lf 4228112411) (lf 9150548947436481200212) (lf 4228112411) (lf 4228112411)) (node (lf 14295801989) (lf 936849883469054008) (lf 14295801989) (lf 14295801989)) (lf 15772475599) (lf 98965106720820)) (node (node (lf 57727649128485) (lf 1103483075184492586) (lf 57727649128485) (lf 57727649128485)) (lf 130306155323533) (lf 2023647) (lf 100059853537308))) (node (node (node (lf 11074183301) (lf 9150395803058917769260) (lf 11074183301) (lf 11074183301)) (node (lf 3557187619) (lf 7010429357724455305228) (lf 3557187619) (lf 3557187619)) (lf 1558297154224209946) (lf 3391803)) (node (node (lf 46732801187861) (lf 1026920778115612726) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911276699) (lf 6494001601647080685604) (lf 105015911276699) (lf 105015911276699)) (lf 15638257891) (lf 3482023)) (node (node (lf 12013887651) (lf 9150639022727563657306) (lf 12013887651) (lf 12013887651)) (lf 14430101703) (lf 679987) (lf 102258876825611)) (node (node (lf 129204361732267) (lf 1103509465343000646) (lf 129204361732267) (lf 129204361732267)) (lf 1712335) (lf 3178761) (lf 117655261069340))) (node (node (node (lf 106507) (lf 1035922479812231212) (lf 106507) (lf 106507)) (node (lf 11363446580124630417428) (lf 6272640659568023879692) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1576312102422495310) (lf 3293511)) (node (node (lf 10256777044239291965446) (lf 1116994970223247418) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819325103) (lf 8560081973902582349860) (lf 12819325103) (lf 12819325103)) (lf 66527500754985) (lf 3383707)) (node (node (lf 125906229436549) (lf 1103489669972656136) (lf 125906229436549) (lf 125906229436549)) (lf 1044949476048404616) (lf 2023543) (lf 136347495432203)) (node (node (lf 11068262641749675245580) (lf 6272559592575707807752) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 5839167571) (lf 3227925) (lf 1116987273641295912)))) (node (node (node (node (lf 548883) (lf 117653516058664) (lf 548883) (lf 548883)) (node (lf 3288719399) (lf 8560027915313891016712) (lf 3288719399) (lf 3288719399)) (lf 1098999269653364884) (lf 3227943)) (node (node (lf 647215) (lf 8486466143189543338036) (lf 647215) (lf 647215)) (node (lf 105015642742935) (lf 6494001592850987663380) (lf 105015642742935) (lf 105015642742935)) (lf 15772459235) (lf 3359067)) (node (node (lf 85232590957989897410068490) (lf 1117012562409111616) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11953868503918561476612) (lf 8560145025396877279270) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 15772442827) (lf 116557292929064)) (node (node (lf 26940786663461) (lf 1103478676735262756) (lf 26940786663461) (lf 26940786663461)) (lf 44535388872717) (lf 13872496543862660726840) (lf 94560953106460))) (node (node (node (lf 2483101701) (lf 119854284357672) (lf 2483101701) (lf 2483101701)) (node (lf 35737416605737) (lf 8560117987306438590472) (lf 35737416605737) (lf 35737416605737)) (lf 1108007568553853078) (lf 3178801)) (node (node (lf 10403094675) (lf 1026920777310011446) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023593) (lf 7674593214670058078230) (lf 66524816023593) (lf 66524816023593)) (lf 128108474425509) (lf 3359079)) (node (node (lf 6375858207) (lf 9150621005030519259220) (lf 6375858207) (lf 6375858207)) (lf 125908377182341) (lf 1892559) (lf 963869285364187188)) (node (node (lf 31339370061833) (lf 1103492971191943216) (lf 31339370061833) (lf 31339370061833)) (lf 8707854109071898132620) (lf 991345) (lf 1035930175722176540))) (node (node (node (lf 188423) (lf 9150422824656682041388) (lf 188423) (lf 188423)) (node (lf 12550840499) (lf 7674512144379207122956) (lf 12550840499) (lf 12550840499)) (lf 122610245001371) (lf 3309887)) (node (node (lf 10182981059645083369476) (lf 1053942375879884854) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 855787295844155546) (lf 7453232293481722200100) (lf 855787295844155546) (lf 855787295844155546)) (lf 15504007367) (lf 3473779)) (node (node (lf 29140078370853) (lf 9150639028225121796196) (lf 29140078370853) (lf 29140078370853)) (lf 14027382981) (lf 2007251) (lf 112155286831115)) (node (node (lf 129205167022243) (lf 5460866824533992112136) (lf 129205167022243) (lf 129205167022243)) (lf 14966972615) (lf 3293449) (lf 1117018059967332380))) (node (node (node (lf 1155085) (lf 7896026217641687826484) (lf 1155085) (lf 1155085)) (node (lf 103915996995749) (lf 747674509863337996) (lf 103915996995749) (lf 103915996995749)) (lf 12913148743045081579550) (lf 3457357)) (node (node (lf 118209782145171) (lf 963886874261880896) (lf 118209782145171) (lf 118209782145171)) (node (lf 4765294659) (lf 7674755351953225105444) (lf 4765294659) (lf 4765294659)) (lf 66528037642281) (lf 94560953008139)) (node (node (lf 1026919682161262724) (lf 134699301928968) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1663051) (lf 7986798679) (lf 963886877550231636)) (node (node (lf 97318390292645) (lf 8559955857719852957704) (lf 97318390292645) (lf 97318390292645)) (lf 14698586323) (lf 3277079) (lf 963869282075574312)))) (node (node (node (node (lf 1204357) (lf 128649974513704) (lf 1204357) (lf 1204357)) (node (lf 4228243495) (lf 7453232278088559411208) (lf 4228243495) (lf 4228243495)) (lf 52232775721031) (lf 3408169)) (node (node (lf 13825851526) (lf 1026919678603984948) (lf 13825851526) (lf 13825851526)) (node (lf 9076626847213796245654) (lf 7674638249566820237332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15504007331) (lf 3539291)) (node (node (lf 14631256219) (lf 1117019159478976576) (lf 14631256219) (lf 14631256219)) (node (lf 14295802051) (lf 8560081977201117233194) (lf 14295802051) (lf 14295802051)) (lf 15906726117) (lf 136348502523944)) (node (node (lf 31339370061863) (lf 1103478676869480486) (lf 31339370061863) (lf 31339370061863)) (lf 114912724082885) (lf 136905574121656) (lf 7516520476))) (node (node (node (lf 4630618117) (lf 1117018059967332392) (lf 4630618117) (lf 4630618117)) (node (lf 91882494582086001678942224) (lf 936823495189987336) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 189121973370964) (lf 3391797)) (node (node (lf 12013723795) (lf 918834387058524214) (lf 12013723795) (lf 12013723795)) (node (lf 16711622837) (lf 8560145016600784257046) (lf 16711622837) (lf 16711622837)) (lf 9003074085041039229092) (lf 3359083)) (node (node (lf 2886000675) (lf 9150611998930776129622) (lf 2886000675) (lf 2886000675)) (lf 12027664488512300269574) (lf 7584161841) (lf 98965107114036)) (node (node (lf 89464347826477860678582308) (lf 1103490772705525816) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5436465223) (lf 3187075) (lf 125351036977180))) (node (node (node (lf 1237127) (lf 94565516705836) (lf 1237127) (lf 1237127)) (node (lf 12282388643) (lf 675616915825278988) (lf 12282388643) (lf 12282388643)) (lf 999920078253801626) (lf 3195205)) (node (node (lf 12147925125) (lf 1053944574500143162) (lf 12147925125) (lf 12147925125)) (node (lf 12685107373) (lf 7674611236765148987428) (lf 12685107373) (lf 12685107373)) (lf 15503777959) (lf 3375481)) (node (node (lf 88253503491431971867082756) (lf 1117021358502314090) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14027382921) (lf 1859795) (lf 125351036977163)) (node (node (lf 1053944579064422562) (lf 6493884492663606050824) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 62127843434573) (lf 3326221) (lf 136347495825436))) (node (node (node (lf 81000834017446539126980612) (lf 9150422829054728552500) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915996881045) (lf 8560054939110678544396) (lf 103915996881045) (lf 103915996881045)) (lf 1827031) (lf 3244369)) (node (node (lf 1237129) (lf 1053958868151468096) (lf 1237129) (lf 1237129)) (node (lf 13356277955) (lf 7305703377987562766374) (lf 13356277955) (lf 13356277955)) (lf 16712016103) (lf 4295196683)) (node (node (lf 56628540153895) (lf 1103478675124649996) (lf 56628540153895) (lf 56628540153895)) (lf 120410416439491) (lf 16712130791) (lf 116557293158484)) (node (node (lf 130304007577765) (lf 7305586267904576503816) (lf 130304007577765) (lf 130304007577765)) (lf 14430134467) (lf 3195163) (lf 1053941275965161512))))) (node (node (node (node (node (lf 155653) (lf 100063074762792) (lf 155653) (lf 155653)) (node (lf 8707709976289488486564) (lf 6125057697579801018376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1744981) (lf 3473693)) (node (node (lf 13691617421) (lf 1026919677798383668) (lf 13691617421) (lf 13691617421)) (node (lf 1499191) (lf 8560081960708442816524) (lf 1499191) (lf 1499191)) (lf 1827025) (lf 3490133)) (node (node (lf 12416360585) (lf 1035945568885194816) (lf 12416360585) (lf 12416360585)) (node (lf 14161600707) (lf 7231952430489609371686) (lf 14161600707) (lf 14161600707)) (lf 199018786078794) (lf 7516422155)) (node (node (lf 100617059360931) (lf 1103478675661520916) (lf 100617059360931) (lf 100617059360931)) (lf 1053962173398221003) (lf 2023607) (lf 125353386180708))) (node (node (node (lf 1335443) (lf 963886874261880872) (lf 1335443) (lf 1335443)) (node (lf 11745452199) (lf 6789194527430081380360) (lf 11745452199) (lf 11745452199)) (lf 52232641372183) (lf 3244331)) (node (node (lf 5435957257) (lf 9150639001836842729524) (lf 5435957257) (lf 5435957257)) (node (lf 66524279136309) (lf 909808494495481876) (lf 66524279136309) (lf 66524279136309)) (lf 57731139264581) (lf 3514795)) (node (node (lf 1279038238836817932) (lf 1035940071998275660) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15369609413) (lf 1044931877553242160) (lf 15369609413) (lf 15369609413)) (lf 15906480301) (lf 1053936877918584843)) (node (node (lf 57727112241161) (lf 1103496269055787046) (lf 57727112241161) (lf 57727112241161)) (lf 121509793849485) (lf 1941693) (lf 1035926877187244060))) (node (node (node (lf 10000375941) (lf 136347495825448) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 6272559594774731063308) (lf 1466419) (lf 1466419)) (lf 52232909840411) (lf 3408183)) (node (node (lf 1220629) (lf 9150548930943806783542) (lf 1220629) (lf 1220629)) (node (lf 1414164371814629402) (lf 7674755346455666966554) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 57731273252903) (lf 3539307)) (node (node (lf 11476983971) (lf 9150612001129799385178) (lf 11476983971) (lf 11476983971)) (lf 13893165251) (lf 974899) (lf 981884780365135883)) (node (node (lf 90068884478223274941366282) (lf 1103490773510832196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14027448523) (lf 3285391) (lf 1053954470104891420))) (node (node (node (lf 9740061023700435124228) (lf 9150566939844758159404) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1482805) (lf 7453223273088327909388) (lf 1482805) (lf 1482805)) (lf 1810637) (lf 3211591)) (node (node (lf 10256632915856606773254) (lf 9150611983537613340730) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 96111964126363120197550110) (lf 7453277329477995986980) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 57731273498665) (lf 3187075)) (node (node (lf 99517413499013) (lf 1103473177297993736) (lf 99517413499013) (lf 99517413499013)) (lf 15638077577) (lf 2007269) (lf 9060614208)) (node (node (lf 26941055082509) (lf 5682263782215928414216) (lf 26941055082509) (lf 26941055082509)) (lf 1712335) (lf 3293455) (lf 963864884028997672)))) (node (node (node (node (lf 286731) (lf 1116994970222805032) (lf 286731) (lf 286731)) (node (lf 8707709976289488437388) (lf 7305649318299359805448) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1531270608053633044) (lf 3309861)) (node (node (lf 385035) (lf 1116991671687970868) (lf 385035) (lf 385035)) (node (lf 34638307581975) (lf 6493929535256949604372) (lf 34638307581975) (lf 34638307581975)) (lf 7181475939) (lf 3227993)) (node (node (lf 50031738724379) (lf 1035947767908483136) (lf 50031738724379) (lf 50031738724379)) (node (lf 8338874188302428700867) (lf 828753596807315494) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15906726091) (lf 9060220968)) (node (node (lf 1035927981061849222) (lf 1103509461987557396) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 44535388921925) (lf 2039929) (lf 128650377510923))) (node (node (node (lf 1089541) (lf 981902372551442472) (lf 1089541) (lf 1089541)) (node (lf 1433767) (lf 792708307113869320) (lf 1433767) (lf 1433767)) (lf 999917328870719638) (lf 3457325)) (node (node (lf 1812111379) (lf 954863182198341686) (lf 1812111379) (lf 1812111379)) (node (lf 35737953542185) (lf 7231862349700968775702) (lf 35737953542185) (lf 35737953542185)) (lf 13134550210374361710628) (lf 3457381)) (node (node (lf 6375596059) (lf 9150566961834990714964) (lf 6375596059) (lf 6375596059)) (node (lf 15369543813) (lf 1044946171204403274) (lf 15369543813) (lf 15369543813)) (lf 15772475567) (lf 98960341893131)) (node (node (lf 31338833158153) (lf 1103483075587145776) (lf 31338833158153) (lf 31338833158153)) (lf 8707854109071898132676) (lf 2023615) (lf 1116992771199516700))) (node (node (node (lf 13221666949) (lf 819749694476828716) (lf 13221666949) (lf 13221666949)) (node (lf 3959873587) (lf 7231790286609372577804) (lf 3959873587) (lf 3959873587)) (lf 1558295504352788506) (lf 3440955)) (node (node (lf 46732801122309) (lf 9150611981338590085174) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015911211163) (lf 6789149506826970382372) (lf 105015911211163) (lf 105015911211163)) (lf 16577798375) (lf 3359091)) (node (node (lf 15235113123) (lf 1117012562409291866) (lf 15235113123) (lf 15235113123)) (lf 15503843527) (lf 1666396739890462770) (lf 954865381221548043)) (node (node (lf 102815948431523) (lf 1103496271471706186) (lf 102815948431523) (lf 102815948431523)) (lf 13893198023) (lf 3211529) (lf 1117010363385823260))) (node (node (node (lf 221195) (lf 9150620983040286703660) (lf 221195) (lf 221195)) (node (lf 1387137825643986964) (lf 6494001588452941152268) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 12913148743045081579550) (lf 3342663)) (node (node (lf 84023517546408279781031942) (lf 954875276826345536) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819292335) (lf 828752497295687716) (lf 12819292335) (lf 12819292335)) (lf 66528037642341) (lf 9060024331)) (node (node (lf 810742502000967812) (lf 1103490769484300296) (lf 810742502000967812) (lf 810742502000967812)) (lf 127556637982856) (lf 8121147495) (lf 1026932871938015243)) (node (node (lf 1351106279510458380) (lf 6493920521460625080328) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 6107603027) (lf 3162391) (lf 819754091852234792)))) (node (node (node (node (lf 548899) (lf 119852807749672) (lf 548899) (lf 548899)) (node (lf 4228259887) (lf 6494001586253917896712) (lf 4228259887) (lf 4228259887)) (lf 9003002017000365523092) (lf 3260711)) (node (node (lf 81605370723245044590002182) (lf 9150548929844295155764) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135801968320663) (lf 6789149498030877360148) (lf 135801968320663) (lf 135801968320663)) (lf 15369789635) (lf 3440987)) (node (node (lf 120409073868947) (lf 125351842578496) (lf 120409073868947) (lf 120409073868947)) (node (lf 11953940561512599404548) (lf 7674737338654227218470) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 15772442795) (lf 125351036780555)) (node (node (lf 31338833174565) (lf 1103490771363348516) (lf 31338833174565) (lf 31338833174565)) (lf 1495239061920104516) (lf 136905708437736) (lf 100059182333980))) (node (node (node (lf 4630585349) (lf 1117012562409111592) (lf 4630585349) (lf 4630585349)) (node (lf 62125695672361) (lf 7674737322161552801800) (lf 62125695672361) (lf 62125695672361)) (lf 9076798001593970114710) (lf 3244337)) (node (node (lf 12013707411) (lf 1053942375476887606) (lf 12013707411) (lf 12013707411)) (node (lf 11511308769138242404392) (lf 8560036930209727168534) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 130307766132901) (lf 3408231)) (node (node (lf 1335331) (lf 1117009263874408532) (lf 1335331) (lf 1335331)) (lf 8412670172895966150788) (lf 1892527) (lf 981883680853491723)) (node (node (lf 57728186064937) (lf 1103496269726875696) (lf 57728186064937) (lf 57728186064937)) (lf 8707854109071898083468) (lf 991297) (lf 1053944574500093980))) (node (node (node (lf 319495) (lf 963864884029161516) (lf 319495) (lf 319495)) (node (lf 12148170915) (lf 666609716570521612) (lf 12148170915) (lf 12148170915)) (lf 120410684874907) (lf 3350935)) (node (node (lf 12147925139) (lf 9150639002936354357302) (lf 12147925139) (lf 12147925139)) (node (lf 846779546229620890) (lf 747687704002871332) (lf 846779546229620890) (lf 846779546229620890)) (lf 15504007335) (lf 3506547)) (node (node (lf 55528357437477) (lf 1117018059967430756) (lf 55528357437477) (lf 55528357437477)) (lf 15637995717) (lf 2023651) (lf 116553870213131)) (node (node (lf 837765199746654370) (lf 5682227753418909384712) (lf 837765199746654370) (lf 837765199746654370)) (lf 1695943) (lf 3326217) (lf 1117019159478976540))) (node (node (node (lf 42334217805837) (lf 819754095744565300) (lf 42334217805837) (lf 42334217805837)) (node (lf 99517816152213) (lf 8560036924712169029644) (lf 99517816152213) (lf 99517816152213)) (lf 14967070935) (lf 3490125)) (node (node (lf 963870385950048390) (lf 981901273039798336) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5033730115) (lf 6789167522324991524902) (lf 5033730115) (lf 5033730115)) (lf 13282196222757368004648) (lf 98959536390155)) (node (node (lf 8412526040113556504708) (lf 1103509461182251016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 58829979623499) (lf 7986798647) (lf 963886874261880843)) (node (node (lf 95119232770189) (lf 6051207670890045292552) (lf 95119232770189) (lf 95119232770189)) (lf 14295916739) (lf 3293463) (lf 981883680853491752)))) (node (node (node (node (lf 1335429) (lf 7516717096) (lf 1335429) (lf 1335429)) (node (lf 11879702699) (lf 7674593206973476683784) (lf 11879702699) (lf 11879702699)) (lf 52232775720983) (lf 3457321)) (node (node (lf 1140957193) (lf 9150611980239078457396) (lf 1140957193) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 792714904183635988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15772442819) (lf 3162463)) (node (node (lf 119859250946194) (lf 128650377510976) (lf 119859250946194) (lf 119859250946194)) (node (lf 15369543875) (lf 7453313364872084783152) (lf 15369543875) (lf 15369543875)) (lf 15906726093) (lf 810742494416699403)) (node (node (lf 26940786663433) (lf 1103483074916057126) (lf 26940786663433) (lf 26940786663433)) (lf 121510062301387) (lf 2007277) (lf 136347495235612))) (node (node (node (lf 4630683653) (lf 126451354222632) (lf 4630683653) (lf 4630683653)) (node (lf 91882494649641645491159056) (lf 5534689831825006821388) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 1549304248486510676) (lf 3424565)) (node (node (lf 14161207443) (lf 9150503894947532996662) (lf 14161207443) (lf 14161207443)) (node (lf 136351858475188) (lf 6272631660065350516762) (lf 136351858475188) (lf 136351858475188)) (lf 9003056068993060733092) (lf 3391851)) (node (node (lf 11208532131) (lf 1035945569556414550) (lf 11208532131) (lf 11208532131)) (lf 12027736546106338197510) (lf 62129454063665) (lf 98963563118603)) (node (node (lf 89464347826477860678565896) (lf 1103492971728814136) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 6376005711) (lf 3195139) (lf 128649974513692))) (node (node (node (lf 1368199) (lf 1116987273641459756) (lf 1368199) (lf 1368199)) (node (lf 12282388627) (lf 6125012663782550487052) (lf 12282388627) (lf 12282388627)) (lf 1810651) (lf 3227973)) (node (node (lf 14295408773) (lf 102262098100282) (lf 14295408773) (lf 14295408773)) (node (lf 12685058221) (lf 8560054952304818077732) (lf 12685058221) (lf 12685058221)) (lf 9076843046387410583718) (lf 3408249)) (node (node (lf 88255274378863047984037892) (lf 1103458883646619656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15637995657) (lf 1859763) (lf 126452897726528)) (node (node (lf 1417261) (lf 7231754255613330292744) (lf 1417261) (lf 1417261)) (lf 62127843418129) (lf 3162383) (lf 810742494416699432))) (node (node (node (lf 112711552835717) (lf 918833285130879028) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759972) (lf 6789194529629104635916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1827023) (lf 3342673)) (node (node (lf 1515671) (lf 116555749425216) (lf 1515671) (lf 1515671)) (node (lf 13624713411) (lf 7453277330577507614758) (lf 13624713411) (lf 13624713411)) (lf 16712016101) (lf 117656804573212)) (node (node (lf 88858040197222780681601030) (lf 1103490769752735756) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 129207314800843) (lf 16712130775) (lf 116555749425163)) (node (node (lf 103915728511117) (lf 7674521149379438624776) (lf 103915728511117) (lf 103915728511117)) (lf 14430134419) (lf 3244315) (lf 98963563118632))))) (node (node (node (node (node (lf 286725) (lf 1116992771199516712) (lf 286725) (lf 286725)) (node (lf 8707655931444491223180) (lf 6272631650169745866760) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 48933972254741) (lf 3490077)) (node (node (lf 112161729912964) (lf 1035926877187342388) (lf 112161729912964) (lf 112161729912964)) (node (lf 34638441930791) (lf 891789697939456012) (lf 34638441930791) (lf 34638441930791)) (lf 1810641) (lf 3539285)) (node (node (lf 1515657) (lf 117655261069376) (lf 1515657) (lf 1515657)) (node (lf 15235342531) (lf 7305739406784581795878) (lf 15235342531) (lf 15235342531)) (lf 199018785882154) (lf 94560953106443)) (node (node (lf 127005875298467) (lf 1103483073708097556) (lf 127005875298467) (lf 127005875298467)) (lf 1053962173263995074) (lf 16577781975) (lf 125351842578443))) (node (node (node (lf 1597587) (lf 1026937269984591912) (lf 1597587) (lf 1597587)) (node (lf 12819226795) (lf 7305703361494888349704) (lf 12819226795) (lf 12819226795)) (lf 122609976533143) (lf 3309867)) (node (node (lf 5436219409) (lf 1116991671688364084) (lf 5436219409) (lf 5436219409)) (node (lf 35737953558569) (lf 936830092259754004) (lf 35737953558569) (lf 35737953558569)) (lf 57731139018789) (lf 3375461)) (node (node (lf 156132597465100) (lf 9150621000632472748108) (lf 156132597465100) (lf 156132597465100)) (node (lf 13758931077) (lf 8560145035292481929272) (lf 13758931077) (lf 13758931077)) (lf 1067481769849749676) (lf 94565516541963)) (node (node (lf 31339370061861) (lf 1103509463195516966) (lf 31339370061861) (lf 31339370061861)) (lf 130305886871693) (lf 1810621) (lf 98963563118620))) (node (node (node (lf 11074117765) (lf 810742495222071340) (lf 11074117765) (lf 11074117765)) (node (lf 3691421747) (lf 6493920523659648335884) (lf 3691421747) (lf 3691421747)) (lf 1558297154224275530) (lf 3277113)) (node (node (lf 46731190509587) (lf 981884781841825846) (lf 46731190509587) (lf 46731190509587)) (node (lf 1414162721943142426) (lf 909811793030365210) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 13208400238713586335782) (lf 3285391)) (node (node (lf 12013854883) (lf 1035947768579670106) (lf 12013854883) (lf 12013854883)) (lf 14430036163) (lf 811091) (lf 100064618741814)) (node (node (lf 90068884532267569981440010) (lf 1103509465208782916) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14027448519) (lf 3318163) (lf 112157702848540))) (node (node (node (lf 1188972292462395396) (lf 1026915280557473836) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1387139475112869924) (lf 7674584201973245181964) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 14832804045) (lf 3227975)) (node (node (lf 10256777031044682629126) (lf 9150620990736868098106) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11732412989545260630046) (lf 7674638258362913259556) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 66528037642343) (lf 3219847)) (node (node (lf 125906229502117) (lf 1103478674856214536) (lf 125906229502117) (lf 125906229502117)) (lf 127557309087940) (lf 2007253) (lf 7516717067)) (node (node (lf 11068262641749675245580) (lf 6051198663690790535176) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 1712333) (lf 3326223) (lf 1026915279751708712)))) (node (node (node (node (lf 548875) (lf 112155286831144) (lf 548875) (lf 548875)) (node (lf 1433647) (lf 7453223270889304653832) (lf 1433647) (lf 1433647)) (lf 117112149942421) (lf 3162407)) (node (node (lf 385031) (lf 9150503893848021368884) (lf 385031) (lf 385031)) (node (lf 93696104730989123407855654) (lf 6125057704176870785044) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7181492323) (lf 3277145)) (node (node (lf 50031738740763) (lf 1053962166686400576) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 8191183122324250886182) (lf 1613893) (lf 1613893)) (lf 15906726059) (lf 4295294987)) (node (node (lf 1035927981531652230) (lf 1103483073842315286) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 44535388921869) (lf 8121032793) (lf 136348502524016))) (node (node (node (lf 872488965) (lf 117655261069352) (lf 872488965) (lf 872488965)) (node (lf 1564847) (lf 8560081958509419560968) (lf 1564847) (lf 1564847)) (lf 1108007568553951382) (lf 3506477)) (node (node (lf 1812127763) (lf 963870381587300406) (lf 1812127763) (lf 1812127763)) (node (lf 66524816023605) (lf 6494001593950499291158) (lf 66524816023605) (lf 66524816023605)) (lf 1603336999258325028) (lf 3506533)) (node (node (lf 4228112407) (lf 1026937270790029396) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 1044949469739286608) (lf 117111747289221) (lf 117111747289221)) (lf 1925327) (lf 918833285130780683)) (node (node (lf 57728185999397) (lf 1103489672657010736) (lf 57728185999397) (lf 57728185999397)) (lf 8117504253868195217548) (lf 1827007) (lf 102258876825628))) (node (node (node (lf 13221798021) (lf 819749697698054188) (lf 13221798021) (lf 13221798021)) (node (lf 3691405347) (lf 7305577262904345001996) (lf 3691405347) (lf 3691405347)) (lf 122610245066955) (lf 3506491)) (node (node (lf 10182836931262867980292) (lf 1035927977370370102) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 855787295844221098) (lf 7231871364596804927524) (lf 855787295844221098) (lf 855787295844221098)) (lf 15638257863) (lf 3391859)) (node (node (lf 8338730055520019054755) (lf 1035953266137808996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 15503909063) (lf 2023669) (lf 981886979388424203)) (node (node (lf 129204227498147) (lf 1103509465611436106) (lf 129204227498147) (lf 129204227498147)) (lf 14966972619) (lf 3227913) (lf 1035953265466703900))) (node (node (node (lf 352267) (lf 1116987273641852972) (lf 352267) (lf 352267)) (node (lf 1387139475112755220) (lf 6789149493632830849036) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1576312102422429726) (lf 3195211)) (node (node (lf 12282159251) (lf 112157702848576) (lf 12282159251) (lf 12282159251)) (node (lf 105015844192430) (lf 8560118002699601379364) (lf 105015844192430) (lf 105015844192430)) (lf 62129454227497) (lf 9060024348)) (node (node (lf 1026919682631049378) (lf 1103492968507588616) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 127557309087880) (lf 8121147479) (lf 1053954470104891403)) (node (node (lf 1351104630041640972) (lf 7453151213295266594824) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 6107619411) (lf 3211543) (lf 98960341893160)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125351036977192) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154468903) (lf 6789149491433807593480) (lf 3154468903) (lf 3154468903)) (lf 1098999269653250196) (lf 3309863)) (node (node (lf 1433735) (lf 981883682330198068) (lf 1433735) (lf 1433735)) (node (lf 9076653869361651925158) (lf 8560036929110215540756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15369789603) (lf 3473755)) (node (node (lf 12483518610) (lf 1117018059967332416) (lf 12483518610) (lf 12483518610)) (node (lf 11953940565910645915652) (lf 7674755353052736733222) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15772246187) (lf 9060614184)) (node (node (lf 22542605918217) (lf 1103496268921569316) (lf 22542605918217) (lf 22542605918217)) (lf 1495239061920104460) (lf 136905708437688) (lf 4295295004))) (node (node (node (lf 1409392645) (lf 1035953265466703912) (lf 1409392645) (lf 1409392645)) (node (lf 62126769446957) (lf 7674755336560062316552) (lf 62126769446957) (lf 62126769446957)) (lf 66526426882133) (lf 3309873)) (node (node (lf 14161191059) (lf 100063074844726) (lf 14161191059) (lf 14161191059)) (node (lf 12416639157) (lf 8560081966206000955414) (lf 12416639157) (lf 12416639157)) (lf 128108474179749) (lf 3457383)) (node (node (lf 2617548835) (lf 9150566962934502342742) (lf 2617548835) (lf 2617548835)) (lf 1630279) (lf 128658297176238) (lf 1026919677798285323)) (node (node (lf 57727649128457) (lf 1103509463866605616) (lf 57727649128457) (lf 57727649128457)) (lf 1695823) (lf 925761) (lf 1116994970222805020))) (node (node (node (lf 581639) (lf 1026915279751872556) (lf 581639) (lf 581639)) (node (lf 12148170899) (lf 8191020978444014092300) (lf 12148170899) (lf 12148170899)) (lf 999920078253867210) (lf 3547567)) (node (node (lf 14295408787) (lf 1116992771199991862) (lf 14295408787) (lf 14295408787)) (node (lf 855786745484361882) (lf 8560036937906308562980) (lf 855786745484361882) (lf 855786745484361882)) (lf 16577781959) (lf 3539315)) (node (node (lf 55528894308389) (lf 9150639029324633423974) (lf 55528894308389) (lf 55528894308389)) (lf 13356277897) (lf 2023635) (lf 119852807749643)) (node (node (lf 1053937981860438178) (lf 6051162634893771505672) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1827023) (lf 3195149) (lf 128650377510940))) (node (node (node (lf 80999653353768227677749252) (lf 9150404814656219037748) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103916265447589) (lf 6494019602851450667020) (lf 103916265447589) (lf 103916265447589)) (lf 1827035) (lf 3539277)) (node (node (lf 1237141) (lf 1026937269984591936) (lf 1237141) (lf 1237141)) (node (lf 5033746499) (lf 7674611237864660615206) (lf 5033746499) (lf 5033746499)) (lf 136904835916005) (lf 100059182235659)) (node (node (lf 1026919682631049348) (lf 1103463281961631756) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 99739700883462732043010058) (lf 7986667575) (lf 981901273039798283)) (node (node (lf 130303739125925) (lf 6124994647185017716744) (lf 130303739125925) (lf 130303739125925)) (lf 14295916691) (lf 3326231) (lf 1026919677798285352)))) (node (node (node (node (lf 1597573) (lf 136347495432232) (lf 1597573) (lf 1597573)) (node (lf 11879702695) (lf 747672310840082440) (lf 11879702695) (lf 11879702695)) (lf 48934106488855) (lf 3522857)) (node (node (lf 3288473613) (lf 1035926877858742324) (lf 3288473613) (lf 3288473613)) (node (lf 1515577) (lf 8560081965106489327636) (lf 1515577) (lf 1515577)) (lf 15772442787) (lf 3277151)) (node (node (lf 15944730714125) (lf 1117021358502264896) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289283) (lf 8560118009296671146032) (lf 117111747289283) (lf 117111747289283)) (lf 15906726061) (lf 94562295316491)) (node (node (lf 57727649128487) (lf 1103489671985922086) (lf 57727649128487) (lf 57727649128487)) (lf 130306155323595) (lf 2007261) (lf 1116987273641295900))) (node (node (node (lf 9463472261) (lf 1117019159478976552) (lf 9463472261) (lf 9463472261)) (node (lf 11879694508) (lf 5682263784414951669772) (lf 11879694508) (lf 11879694508)) (lf 189124053770326) (lf 3473717)) (node (node (lf 12013756563) (lf 9150539923744552026166) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 6789149501329412243482) (lf 1531963) (lf 1531963)) (lf 9003074083391570215076) (lf 3441003)) (node (node (lf 11476967587) (lf 9150621006130030886998) (lf 11476967587) (lf 11476967587)) (lf 12027736550504384708614) (lf 7583965233) (lf 1116991671687872523)) (node (node (lf 1400875) (lf 1103496270263746616) (lf 1400875) (lf 1400875)) (lf 5302214727) (lf 3227907) (lf 7516717084))) (node (node (node (lf 1630343) (lf 7896161321232462676012) (lf 1630343) (lf 1630343)) (node (lf 12550824099) (lf 6272586616372495335436) (lf 12550824099) (lf 12550824099)) (lf 14832853205) (lf 3260741)) (node (node (lf 14295670933) (lf 1116994970222854202) (lf 14295670933) (lf 14295670933)) (node (lf 103916332548268) (lf 6789194542823244169252) (lf 103916332548268) (lf 103916332548268)) (lf 1908841) (lf 3449251)) (node (node (lf 99517413499043) (lf 1103463281693196296) (lf 99517413499043) (lf 99517413499043)) (lf 15638077637) (lf 1728691) (lf 126450682822667)) (node (node (lf 26941055131685) (lf 7674476113383164837896) (lf 26941055131685) (lf 26941055131685)) (lf 1513254010252525584) (lf 3211535) (lf 819749693805658152))) (node (node (node (lf 11543879812) (lf 954862082686713908) (lf 11543879812) (lf 11543879812)) (node (lf 9002857885867424759956) (lf 7453277316283856453644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14967070935) (lf 3391829)) (node (node (lf 12416376969) (lf 1117009263874179136) (lf 12416376969) (lf 12416376969)) (node (lf 14161584323) (lf 792724799788285990) (lf 14161584323) (lf 14161584323)) (lf 136355080093924) (lf 119852807454731)) (node (node (lf 88859811084653856798556166) (lf 1103496267310956556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 129207314768067) (lf 16712130743) (lf 1117010364392734806)) (node (node (lf 103915460010125) (lf 6272586614173472079880) (lf 103915460010125) (lf 103915460010125)) (lf 14698569923) (lf 3293467) (lf 1116991671687872552))))) (node (node (node (node (node (lf 548869) (lf 102258876825640) (lf 548869) (lf 548869)) (node (lf 8707709976289488486540) (lf 6493992579054663139336) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1531272257522516036) (lf 3522845)) (node (node (lf 253969) (lf 1053941275965259828) (lf 253969) (lf 253969)) (node (lf 34638441930775) (lf 936825694213242892) (lf 34638441930775) (lf 34638441930775)) (lf 14899970256) (lf 3178841)) (node (node (lf 101165137297544) (lf 1117010363385823296) (lf 101165137297544) (lf 101165137297544)) (node (lf 14161633475) (lf 7453313359374526644262) (lf 14161633475) (lf 14161633475)) (lf 1630361895557480490) (lf 98965106622504)) (node (node (lf 819750800901554310) (lf 1103489670777962516) (lf 819750800901554310) (lf 819750800901554310)) (lf 1053962173398212802) (lf 16577781943) (lf 126452897808486))) (node (node (node (lf 1597603) (lf 116555749425192) (lf 1597603) (lf 1597603)) (node (lf 1433771) (lf 7453277314084833198088) (lf 1433771) (lf 1433771)) (lf 135804116066455) (lf 3375405)) (node (node (lf 1204243) (lf 837769593765707830) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 6125057705276382412822) (lf 66524816023607) (lf 66524816023607)) (lf 1603338648727339076) (lf 3391845)) (node (node (lf 2080595991) (lf 1117004865827897420) (lf 2080595991) (lf 2080595991)) (node (lf 15369674949) (lf 7453376419664914595896) (lf 15369674949) (lf 15369674949)) (lf 1925351) (lf 819754091852234763)) (node (node (lf 26940786647049) (lf 1103478677137915946) (lf 26940786647049) (lf 26940786647049)) (lf 114912724033677) (lf 134156258083004) (lf 1116991671687872540))) (node (node (node (lf 13221601413) (lf 810742498443296812) (lf 13221601413) (lf 13221601413)) (node (lf 3959857203) (lf 6789068428839538032652) (lf 3959857203) (lf 3959857203)) (lf 1558297154224275482) (lf 3359035)) (node (node (lf 46732801122323) (lf 9150566945342316298294) (lf 46732801122323) (lf 46732801122323)) (node (lf 105016045559963) (lf 936833390794637338) (lf 105016045559963) (lf 105016045559963)) (lf 108203214755541699262988326) (lf 3408241)) (node (node (lf 15235080355) (lf 9150621008329054142554) (lf 15235080355) (lf 15235080355)) (lf 15503777987) (lf 811059) (lf 102263641604154)) (node (node (lf 102816082665643) (lf 1103496271203270726) (lf 102816082665643) (lf 102816082665643)) (lf 14966989007) (lf 3383707) (lf 1117009263874179100))) (node (node (node (lf 1188972292932182022) (lf 9150611975841031946284) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1387139475112869908) (lf 8560027917512914272268) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1826911) (lf 3260743)) (node (node (lf 10256777044238822162438) (lf 9150639005135377612858) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12819325111) (lf 792723700276658212) (lf 12819325111) (lf 12819325111)) (lf 62129454243881) (lf 3416479)) (node (node (lf 125905692565637) (lf 1103483072902791176) (lf 125905692565637) (lf 125905692565637)) (lf 114362498449544) (lf 2007221) (lf 136348502523968)) (node (node (lf 1351106279510458404) (lf 6124985639985762959368) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1728595) (lf 3195157) (lf 94565516541992)))) (node (node (node (node (lf 286739) (lf 116553870213160) (lf 286739) (lf 286739)) (node (lf 3288719403) (lf 738665111585325064) (lf 3288719403) (lf 3288719403)) (lf 1098999269653364932) (lf 3211559)) (node (node (lf 647199) (lf 9150539922645040398388) (lf 647199) (lf 647199)) (node (lf 101717107859607) (lf 6493992585651732906004) (lf 101717107859607) (lf 101717107859607)) (lf 15504023779) (lf 3342681)) (node (node (lf 85232590831888008332066826) (lf 119854284357696) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042086981) (lf 8560118003799113007142) (lf 55531042086981) (lf 55531042086981)) (lf 130307900137643) (lf 112155286634507)) (node (node (lf 8486322024707295297670) (lf 1103473179177041956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 42336231399437) (lf 66527500640313) (lf 136347495825419))) (node (node (node (lf 1409359877) (lf 1117010363385823272) (lf 1409359877) (lf 1409359877)) (node (lf 1450033) (lf 828737104132898824) (lf 1450033) (lf 1450033)) (lf 1108003719927611542) (lf 3522861)) (node (node (lf 10134659219) (lf 981884780365217846) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119913) (lf 6789149499130388987926) (lf 66524279119913) (lf 66524279119913)) (lf 1603338648727093284) (lf 3539301)) (node (node (lf 6375596055) (lf 9150611997831264501844) (lf 6375596055) (lf 6375596055)) (lf 125907840311429) (lf 1925295) (lf 954862082686615563)) (node (node (lf 57727112224777) (lf 1103490772168654896) (lf 57727112224777) (lf 57727112224777)) (lf 8707800064226900869260) (lf 16510599358) (lf 918836583665713180))) (node (node (node (lf 73735) (lf 9150404810258172526636) (lf 73735) (lf 73735)) (node (lf 12282405043) (lf 7453151215494289850380) (lf 12282405043) (lf 12282405043)) (lf 122610245066907) (lf 3522875)) (node (node (lf 10182981046450943836164) (lf 9150620988537844842550) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 855787295844221082) (lf 7305658340891777351716) (lf 855787295844221082) (lf 855787295844221082)) (lf 15638257831) (lf 3424627)) (node (node (lf 1351717) (lf 9150621013826612281444) (lf 1351717) (lf 1351717)) (lf 8486466157489704943750) (lf 2007267) (lf 102262098051083)) (node (node (lf 129205167038635) (lf 1103509466014089296) (lf 129205167038635) (lf 129205167038635)) (lf 1695947) (lf 3260681) (lf 125351842578460))) (node (node (node (lf 614411) (lf 819754092523339828) (lf 614411) (lf 614411)) (node (lf 101716973740197) (lf 7674593209172499939340) (lf 101716973740197) (lf 101716973740197)) (lf 1576312102153994270) (lf 3375437)) (node (node (lf 14429905047) (lf 1117004865827602496) (lf 14429905047) (lf 14429905047)) (node (lf 35738356228145) (lf 7231979450987862016036) (lf 35738356228145) (lf 35738356228145)) (lf 66527500738601) (lf 2684583947)) (node (node (lf 1026915284114751620) (lf 1103496267042521096) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 127557309071496) (lf 8121147447) (lf 112157702848523)) (node (node (lf 1351106279510409228) (lf 666607517547266056) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 14430150867) (lf 3227927) (lf 918833285130780712)))) (node (node (node (node (lf 1106053) (lf 126450682822696) (lf 1106053) (lf 1106053)) (node (lf 4228243499) (lf 7305658325498614562824) (lf 4228243499) (lf 4228243499)) (lf 1761367) (lf 3326247)) (node (node (lf 1695919) (lf 9150566944242804670516) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925142) (lf 7305703368091958116372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15504007363) (lf 3490139)) (node (node (lf 14631002258) (lf 126451354222656) (lf 14631002258) (lf 14631002258)) (node (lf 11953940565911115702276) (lf 936839987864404006) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1062978719843958954) (lf 7516520459)) (node (node (lf 57727112241189) (lf 1103509463061299236) (lf 57727112241189) (lf 57727112241189)) (lf 1495237412451287052) (lf 1121531563521933496) (lf 112155286634524))) (node (node (node (lf 2483134469) (lf 125351842578472) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446953) (lf 909801897425715208) (lf 62126769446953) (lf 62126769446953)) (lf 1549304248486510676) (lf 3375413)) (node (node (lf 10403111059) (lf 1116992771199598646) (lf 10403111059) (lf 10403111059)) (node (lf 16711622839) (lf 8560117995003019984918) (lf 16711622839) (lf 16711622839)) (lf 9003074085041039229124) (lf 3309929)) (node (node (lf 2885984291) (lf 1026938370301657174) (lf 2885984291) (lf 2885984291)) (lf 56630687883331) (lf 7584161873) (lf 1053941275965161483)) (node (node (lf 57728185999369) (lf 1103489673193881656) (lf 57728185999369) (lf 57728185999369)) (lf 5436465227) (lf 3162371) (lf 117653516058652))) (node (node (node (lf 1122439) (lf 1035922479140831276) (lf 1122439) (lf 1122439)) (node (lf 12550856883) (lf 8559955859918876213260) (lf 12550856883) (lf 12550856883)) (lf 999920078253867162) (lf 3178821)) (node (node (lf 117110136283283) (lf 954865381221597242) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685107381) (lf 7453250307880231714852) (lf 12685107381) (lf 12685107381)) (lf 16577781927) (lf 3252619)) (node (node (lf 55528894341157) (lf 1117019159479058534) (lf 55528894341157) (lf 55528894341157)) (lf 15638077639) (lf 2023603) (lf 125353386082368)) (node (node (lf 1053944579064430763) (lf 6272523563778688778248) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1712209) (lf 3244301) (lf 1117021358502264860))) (node (node (node (lf 81000833945388945089052676) (lf 837768491032854580) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716973625493) (lf 7453250294686092181516) (lf 101716973625493) (lf 101716973625493)) (lf 14967038159) (lf 3211601)) (node (node (lf 10134659209) (lf 1035944469373550656) (lf 10134659209) (lf 10134659209)) (node (lf 6644359235) (lf 6789194543922755797030) (lf 6644359235) (lf 6644359235)) (lf 15638257893) (lf 102258473926667)) (node (node (lf 1368103) (lf 1103473177566429196) (lf 1368103) (lf 1368103)) (lf 129207314784459) (lf 2040055) (lf 1053958868151468043)) (node (node (lf 97318390243469) (lf 6493929528659879837704) (lf 97318390243469) (lf 97318390243469)) (lf 14698602707) (lf 3162395) (lf 1035926877187244072)))) (node (node (node (node (lf 1204359) (lf 112157702848552) (lf 1204359) (lf 1204359)) (node (lf 12819243183) (lf 8560036922513145774088) (lf 12819243183) (lf 12819243183)) (lf 52232641470535) (lf 3162411)) (node (node (lf 5435957261) (lf 9150620987438333214772) (lf 5435957261) (lf 5435957261)) (node (lf 35737953558581) (lf 7453313349478921994260) (lf 35737953558581) (lf 35737953558581)) (lf 8634112179769926238370) (lf 3318163)) (node (node (lf 156132597514260) (lf 136347495825472) (lf 156132597514260) (lf 156132597514260)) (node (lf 125908377182403) (lf 7674755358550294872112) (lf 125908377182403) (lf 125908377182403)) (lf 15906676941) (lf 918828887084204043)) (node (node (lf 31338833174537) (lf 1103490771497566246) (lf 31338833174537) (lf 31338833174537)) (lf 114912724082829) (lf 2007229) (lf 98960341893148))) (node (node (node (lf 11074084997) (lf 128650377510952) (lf 11074084997) (lf 11074084997)) (node (lf 1450158) (lf 6051198665889813790732) (lf 1450158) (lf 1450158)) (lf 189124053770324) (lf 3506485)) (node (node (lf 14161240211) (lf 8486466144289054965814) (lf 14161240211) (lf 14161240211)) (node (lf 34638576115755) (lf 7674593216869081333786) (lf 34638576115755) (lf 34638576115755)) (lf 9003074085041038983332) (lf 3457387)) (node (node (lf 12013838499) (lf 1117010363386036310) (lf 12013838499) (lf 12013838499)) (lf 12027736550504854511622) (lf 1657386792259289136) (lf 100064618348598)) (node (node (lf 58827831877675) (lf 134702523154488) (lf 58827831877675) (lf 58827831877675)) (lf 6375989323) (lf 3252619) (lf 136347495432220))) (node (node (node (lf 9740061023700435124228) (lf 954857686519414828) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12550824083) (lf 693631314334793740) (lf 12550824083) (lf 12550824083)) (lf 14832853197) (lf 3342661)) (node (node (lf 117110136283269) (lf 9150503897146556252218) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564735) (lf 7231916400593078714404) (lf 1564735) (lf 1564735)) (lf 62129454243941) (lf 3473785)) (node (node (lf 125905692565667) (lf 1103464381204840456) (lf 125905692565667) (lf 125905692565667)) (lf 14027366537) (lf 1108019663920054450) (lf 128649974513675)) (node (node (lf 26941055131661) (lf 630578720528236552) (lf 26941055131661) (lf 26941055131661)) (lf 1513271052884099088) (lf 3244303) (lf 94562295316520))) (node (node (node (lf 13691363460) (lf 963869282075672628) (lf 13691363460) (lf 13691363460)) (node (lf 9002839869819446395028) (lf 7674638245168773726220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14967038159) (lf 3424597)) (node (node (lf 1220745) (lf 981902372551442496) (lf 1220745) (lf 1220745)) (node (lf 15235326147) (lf 8560081975002093977638) (lf 15235326147) (lf 15235326147)) (lf 1925227) (lf 128649974218763)) (node (node (lf 88859811120682653817520134) (lf 1103509461450686476) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 981897982156300482) (lf 2023655) (lf 119854284357643)) (node (node (lf 130303739076749) (lf 7453178234893030866952) (lf 130303739076749) (lf 130303739076749)) (lf 14698569875) (lf 3375389) (lf 100059853537320))))))
set_option maxRecDepth 524288 in
private def p19498 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e9c30f817b038a0a0c176c2bd05d92f162e08636977b0bc419d43a9875201fa5d7c3c5069d08161e98098840308142d1820096af01140fe807c8dd301d436e85d68dcf173403346e58b9e018217fc2ff05fa157a0ffc1ff17e11b8e11682ec8dbb173402f46d7972e174403342b38b1e0aca0bac05302e916fe03785be80c7015403141c180da070236ac0a307b91b4e1df8bae8d9f01a45e246c98ac22d5a362c3b9179d1afe0348bd280bf013c02f4065809e0192030c04f00c105ee029817a80f301a403c41c380da070a087c06b021d04460358110867b015419e433b80aa0cea03ac06900e90ce602a8338868301541a0433f80aa0cfa0bfc05302fd05f6029817c8303014c0c040eb80a203aa072c05101c9039e02880e681d30144074437580de0dd203bc06900ed071603681c48d7315845f146a98dba1b3a351c6dd0d5116f636b85bc8d171b5c34545e98dae17a232ac6e30dcd16de37185b68c9f195432746418caa1902317c6550c5d187632a861c8c0f195430346978d461a5a341c6a30d0519ce35186728c0b1a8c30246b78d921afa35ac6c90d6919c636486708d571b2435545c18dd21702358c6e90d711a8637486b08ca7194c350468f8ca61a3a33dc6530cf5197e329865e8d3f1a7c35b460b8d3e182a34ec6c50d391a36362868c8c8b1b1432245bb8dca16ea32cc6e50cb1182637286088a971b542a546d18da6152a365c6d10a951706365854a802b170400a45bd8b7a00522ddc5bb002916de2db801485c70b04094821705c519b6029866c970f016c5de45798af22e1a5a6c561169912e62b184b884ff159c13f42818ace0a020c3c05b030d063e02d818e8317016c0c5418980b606220c6c05b0319164e2b085928823159420840f380b203ca25bc563096d12fe2b184be8977158c25d44bd8ac612f220ac5650829103e2b2840e88271594209427d8ace09f213dc56704f5165e2b085968b2b15842ca4b5d8ace2d725f8c1fd0b4d2fbe1168b3697db126c0144beb8a36169a5f4c1ed17cf18f4315c6c90c550ea61d48b4697cb148c1014be38af6164a5e4c52307550d3e02e834e81c7066c07146518d3e1942071c0a101c518565e486148bef1b8c2fb4be1804a0cca5efc13b02dd17861a6842e812717840494bdd878e02625edc22b01312f6633085c8972b1b343594067809e019a336c21517291996372866c8bdf013c5ec45df812617bc07245db8126176c2ef86e30dae17243328bd980c2001c19c4bd780b6087404c4bd58516038a5e9c02d00f116fe05083bd0b7d2f461db804f05ea0cea5e7c04f067517962f28092979b173433c45bf836a013c2df46e78bb6024a0bac17502f91b3637386cd0a9518ce2e686328be317c40334ba1809e00cc03040e3809e038c34f861502f6003c0028ba081c7013c2e885f301c5189634f86248cb71b5c32d4bcb827a081a335c6530cd52f2634f85fc83e701140f98bc7827a05aa2eec5dd01252f16027809b00ea01845e1c5cd0bad070616081c0971b016c5c64bc180da0702324c6e70c912efe33d86530bb118860fb8620977b08740c34bbb8c7a186e364861a971b08745c645e38bc6024a33ec6e70cf92ee61238266976f091c1614bb1848e09922f3c5e70dca172a30fc6e30c3d184636b86108b9b1b5c2e646478dd2191a2eac6e50ba918c631882389733152c5cc86a48c43011403e460d8dca18822e2c053176116e601e807c80c7183430a85b90b8a172433480629727177c04945bf8126176c2ef85b90b7e172433280639726018a5dac6d70cc92ece30a869f0cd12ec609c817c975f0bd421183408b8701442e140e380be000c0714bad80a2038a5d5c3c30131170e2e180928bdf17bc36b85de8b87170c2f046358b8a18d25c9c007067517ae37185ea8be3024c5c985c88b87170c2f880e2973b2e743064ba984520a625d3c6e30c1917e637285f88cc31b8c3304ba5812617e437285dc974717c436286129743038c02f8b9f8bd62e7637185c897371b942f34b998dd21b2a5cbc5c50c291aee37386ba82eb185404985c50bc505b60b6801b02e92e5609c817a8c63024c3188b938dc6176a5c8c04300f92e3e02d8229171b04ec0c34b8b803a009c0b54b898aca0c84232840e96f72dec3234145828a051c2af4b878ac213e42c94b8581de0a625c1c10b023d2e0636d86398dce18e25bfcb5b00512df611b886496f71ba431b4b7987d61022367c6cf0a9519fe36e867e8d231a4437485fe8b8f171c348844496ef1a5c351864c96eb1ba4348463b8dba18ea5b9c3ed088d2dc60a5822703a92dbe2b184b70b42103a5b6c3e9080d2dae09f813d05a52da616782d3027a2d9e11281d488630c042184b6587960c041c34b6385b20b4a5b0c66716bf1b142f84b5d85ae094413d4b5b827e05042af4b59879a0e1a5abc05d0b2615e42bd834e96ab21b416c88e896a70f5404c4b51816a10025a7c5530ab210b25a6c5790b2d1a6e371869a9697118c1d945998ac216625a4c5610aee1652218c3cb06fd10ae218855508552d1e24285a6968b0bec1cc83c306fd2d0e1fc83fb0aba154413d8b4182d2058401441d7844e075a353c6e70d4d2cfe2a88b3d8a462cee23185a696730dcc2254b3787c6026259ac0bf022d2cce1f983f500512cc615382b110052cbe0bc82a50371) (ReplayFast.packedGroup 6 0x7a403780690a32147c39b872d18ba1b04339853d07291c260f4853d0e7507a639d87090b621cf469f87370a3a14640f4871b0e6a18a40a984ed0d4632142bc875c9a7f34fc361862f1a8635043ae4d439a7e1b0434b86bd0d461c24035806f00d201b424684e703d61c6c29085230e6a1cb4253830d061e1cbc64083e707e2112c3994d418b6215e439e4d3f98961cd42908d3f0e3507a6034806d0a3a146438d873502a607a269fc06900da3174361862f03d534f616b82cc987b138c61e4d3b8d4e186269cc40501a130c6011801902e1176e2ed8001001a30c269bc2cf05aa0b645b84d358276062a699c4910a3212e2698c0a100c534be2ae82989a5b0bc419e4c3b879e089c28a853480c730ec0314d2b826a064c0bd4d2980920382650c30f1941349e23084108dd300b43744ba38122023c0bd8ba301d1349609e816e9a371264014437585e60e2c1ba46e981361ba2567cacf0336346a63bc2db18ed348e050805e9a4308740c44d1f808e01f2657c46508251c4622881168e0f2f043128cae8ddb1c4437680c90e0d11be211846f1a3b04bc21180e49a3706545704d19842208545104d1783c601e260ecc1d0ccd11be2fa865308dd345637085909a2704e40ba4d11998e12ba2e2c2150b89343e2bb859299fb160c67e4d0d8b22170436c40098cce2ed45af8b9300120392685c48f097128b65168a1e87df16041f74d0982ae12ba61dc013000a30ea683c6590b9534162be82b70b292a9e20e8aa698670bc46194c798e5205543ab4acf959e069c57c4a2b83220654515463398f2321211cc6330471340e1228155091232142b98b9887df017402c83ef085d340632c8310945b06445164cff85ae169a54eca9d13d6068c5484cfd80b60164173825705352b760cd819515b931de290816518ee09ea67dc48f09b517be2e786670bdd018e031817c99f315642ae814c99ef07640ea825719eb0b6416746dd87ba1b7433c4cf3874233c617d837e84770bbc0d9823a99df110c0884ced8612157a675c12d01d533a62438c9b166d339e1e7851106120e02666cc6b01ea3332672c6b70d291b862b5856d0b6216cc4828c13045a1d8c48b85310131128e31b86410b821b84251859099c7016c04c4cbd888e1a440904baf86d62ebc1b745438916129a2a0c5410a8632f2667c48f199d33862c4842899bf122c63dcc7b0a05337612a80d70501336e246850299b30c6c195802897c300645f04cd782a608c40f74cd5855205e45874cd3891633462548c7998f21aba667c4f7096d33361f784790b0210b2665c6d10d06101a664c4a9198f1aac31e4cc5848a099a2f0c5850bc131ae2308c6a9987122c2544cc186e6140a65fc4ed095132f620482670d0b19043424cbb88ce16ba264c4c90abd32e635584a6987b054c6424649877a30f2321c6490c851afe016806117861afa65bc57b0b2932d61118143031132ce10e8cac8297011c04041498292052c2af4cb18abe052c1694caf80da083c2f14cad82760622655c381070e117c63f4ca980de0efc32a4159832a04d40ac4ca7827a074a652cca5145a067c57f4ca5836606640d88a1e99470d140144c9b80b2326a650c48b0959327e1c6838b149532762d985b512b130c66188338993701742154c39877230e419f4a69841e08445344c9989b2063a64bc09b005a04740308c95978601d25f1c0a3076e177a2f3c03b17c508961128098819f101403085e7019d324e01780608bbf01442ef4c91809a00a2647c13703c22f02646c5870abd322e107813703ba070a644c0b701e5321e10e823c990b12242544c8388c2169a640c461081d31fe1fb845698fb0fc42074c7b894e1a8c35e4c798c82099263bc55b097931d622e83f1082131ce33e86a7094e15142034c7182ca0a02637c589052d31b6193841498d70fbc2084c69849e09fa5bdcb7b1771319e2c480ef052d31960e78b6298c7117c1bb845496df0c9c5b74c61892a124c0144c5f8aaa115262ec06f00da141262dc2d90b4d316611685348f1314b404c475d8f1216d43ae41238192048a62bc62f03d90b2616480bd022931560e782cc98a7091c1624c51844e313e09e81d4989701bc0368c4a989b01ac03481209897122c2834c4987d6112a338c6710c05002e0298669176a2e5c5c9800b02f905ae00c816a988f168c2d283aa972b2e542624c45808e01fa621c2c105c931061c1838705f62d2a61fc0a30136028453f4c3d85ea30ee19d8c3997b2017a369c05108461b4c5b080ea986f159c2b18170986b00cc05081b500bd30ce019833b18632f640304c2f807a01fa616c0b70229113e2278b3498570fdc22d847308a930a60588114984f027c01c839100f12fe628c8bf8984b045408c80bf08a9308e018805e97db12745f64c21804a02cc05a8c1f869e135626884d50abd0c1623c848686070c14181855e983b1a742374c1b8d521a4c2224c1987d61112367c02d0d9d305e127827a982b0f441a74c138b0211e42d74c1180c2303e5e18076981b146c28b4c0b892212da604c2210479301e02c8098980b026c0168060980700c40304c01843e2f725ffc2f106712ff605780f297f701645f74b53845a2d4a5fcc4910a2d2fde1c8807697eb13341a7401581ca2d7c00a4bf3884603aa5f8c64f0a952f8e20280ce97a70be41a74bcf8272)) (q (ReplayFast.packedGroup 6 0x210c155891e9ab706740da8a1499df1fac677887511160a943fe47eb9ab61faa6d3c3fd070108f610d823c9b4b0f441b64da389de1f9a1cec39d0b4d34466888264923716c448d46e983c61ba26d0c15702aa1fa26cfc6db0b2120ae1f4882a9b3b16cc2d888589b3713bc40d48ff87d60fa447f4d998b6216cc47d4d978b6a24726cac1550fc1364e4368157114936463b38d7f8b6a1e3233bcd7f03dd199633286769b0b2e642824d3d8aea361469e4d8f911616d44524d8d91fa16d4499485d87d621726c5c3eb07da24a268dc2e9044e0b321f0c3e1013133966728b38892f125c68d44a38ade128a209c31d0825362648882ab1065332e1a683648e0f083c38344a3848a0a8c2e08ccb09461b6413284a50b213606353867d1986360420446858d0a102a6b4cd690c6d1b462ba82450da1328653b8ca099a315dc687859509ba0a7466845c78b8e1a926c3c0930d3a11aa6c2c2451789360e12285750d511ae627c86b89b03030c0a78280996332c45b34d7f8c5e1aba6bec48d098b15cc0bc84c488ff11fc1a4842a9af733942814d7980ba08126bbc027080135d62058a770a850e4e1b983929ae729dc257453f846614fa6b8c4fb0d7135be1fc8c209adb0fe42af4d6b87860e0a6b4cb75088d352e12281511a95359e66c84b69acb0cac25d4d63879a0e026b0c34d06d9357e24784ba9abb0fac59c4c8d8ac6123c64647eb8fd60a9c15487ec8fd71fac158886e9aaf356c677cd57053e33ba6adc2ad055e0a8c3ff4d59859a097412f802897c701bc5f14d57900a0aac45b41e9859a07a42af4d5585f60e026a9c15104c9283628f8a0c859f095c17382ce9aa3095c17382cc990b331c642476b8ed624723f8c2b10fe12d9e1698b67059d34ee69d81b890bb0fb442e4d4f84ae0b5249ac3e9126935360ab81550fbd352e150826498e70c3c6394d49855a20526a3c5550b5d35161228bc50ebd350e12285730b813506122826488a7114c2af4d3f8b0a0d342144d3d848a0a7c0ab826499db0c1c6764d3982f201cc5364d37879e026268bc04500fd09ae35686af0c821a0c1358549081533be150881c99ab0ab41578818997f0abc40647ef85621fba64cc3ff0226115a62ec1551909315e1e1838098970b9c2c185ae98870c041e583808e1f1c3c2d74c39822e2d8a610c5810abd0b165bb82c497ef00740b8491b8b66246a5b8c0f508552b761fc8028957703bc215430986120e1a53bc6830d5929761fd8028944f15642a98428941b0c8c667478b816e045a3c2c6db0c7219f4133854908111e061f284868ea315cc3a8477f8efe0aac14f88028eff206c15088b48edf00a412f876d87f6157a3b5c2ab055a2102283c6a90d7a141a3afc29f19890cbe197875d82ce12f23acc7d9019224ca3a8c6a90d791d3e19184bc8e7b050c11181d88e6f15dc2d7473589be18ca36ec0a30db91cb601d8d388bdf028c2f7423b842608ea391c4e919a91c860518c388da704bc369471f842e310a338c3d31841038e10880e28cdf156c69b4037806e345a313c19f15b9144e0958cee82b300c40ac450f813e2fda10fc21f0131070610b81c086eb0edc1ba450d844208fa282c4df19090e5e1158c9883db094469e41e98a262dc20b9c06f00d201b41cb817303d2143453b41e982e60e5c28285190f0a07a4337806f00da14743928157071207b456b8395808a02120f6c50d072d05ce1cb85050a321e140f4866f00d201bc036851d0e4a055c0f6862d0ce60e543138b7500d6143c0b98a5d0e3e119c22884490efd05ce1cb850f0a0a14643c281e900d201bc036851d0e4a055c0f686270c8e1c5c3a78b750b4601ac338846708921dfc2288abb16d601140b9467180de01a4337806d0e4a07b4390862c872f07a428283970e461c943388603189a1c0a391c78b0cde01bc03485210f0a312c36087218ce60e5438fc3d70e251c5e035806d18a51c4e2d08486872f14143c581e90a0a0e5a37fc3d50d63089c04c46758cea28340cd8ae28ceb06440ca8a26872f19bc233839700d601bc39286710d2a112423a877e8ce301a4036862b03da054438b43978b4201ac03780690a421e1462586c10ce61a5c1cb8449061a0c3c3bf8c7d0ef514160f486710b6a1414233806b00de1d7c28e85190d62189c5ba844908ea1d52338c1e90cde168403780690ce20e541eb84868ce319c428c851d0cea18bc2da86b180d201b438e86b10eb119c628286ff0cde1684035806f00d2121c1eb83950ce20482387c55705991ac60ab81ec8a0b01bc03686b10a091c1609d81868d6319bc2d0806f00d21b04339839507ae1a5c361860700d6121c23384750242112437e46a389f6343a337c06f00da19bc28c85210a3e1db43b7871f0a0a01a403686c30c5e07ac119870e8cdf19bc034806d0ed6148c28d87210f0a1e0435181eb04661c4a351c06f00da189c35885048cdf01a4036866f0d461dbc28d878b0e4a312c0ab8c570d851a8e291876e8cdf19bc382851d0a461db4625848b0d7a1a8c384870e8cdf01b4034815703da189c3588c4b0b6a19ba382c71f0a361c8c625848b0d7a1a8c38487048e37095c14a470982aa32fa337c75f0a361d420f4c73b03d219bc39685230e3519be0f4873b0e7a1cd403780690e120e5433786b118961cdc28e871b8e3608d4395473d8e76) (q (ReplayFast.packedGroup 6 0x163c21e4e75814a14ec1ef4e73879a0c1a689c06d1a25382e1cc8e0a9ce30ee46f68a509cdf03e451d4e6d88a22d92735cb53149139a6043812d147603e4733c06713a12f565ea8a3a9ccb0d7c5254b7b8b5a292207ec0fd148d132e5bd8bb68993132c2644e6391fa1efc064888a884f109c2af4c6f9b6631ba730c589085939761f68d7a9cb7396c550838f14a1396e1c8838b149d25b64b48ca512d9394e2b18567027605c2716c41d01d136ee02683328d7f026c35f4db180860382652c0470ac615946524d5b80960382652c2fb1c592b5605183df179a018254ec39f188528c62ef8009143f004419c4a09832e2bb458781951461065e50f81a3032e282250fcacb035e28520dbca1f15aa06dc5014a1f835606b450f4a95994a356c6d849f1953a36ec4f8819b152936ee729819d13cd28b65168e5d1b76396c5168e5d1b76281a72fc7ed1a9a205272eca2d035206bc0cb8a129cb706745014cc1891a330272cc351096d395e1b98a7d80e629f2634c2b518d1049603980c9024910261f48435081139562308c6c9af70dcc6bd84449ca7068c0da8a909b77068c0da81af159128166dd8be703cd27565028e5313aa07744ec4e5383be07845034a21947e12945254a0593ae28140f18a209ca3009c01282609b070fb41b98d830d7a140a12fc025039e097c5fc8b63079e044c1bf475d8a420cc43ae4e4f839e0b64726c07f0411392e5ae845d00922c92724c5b11209391e4d68353135d391618785429c8716d44454e3b8b6222226dec2af114716c440d47b791460ab46de46fb814602844d9417f826a06540bf45518aa238ec3db85b30df539062a382649c7f19843434e3d97b237a271dc59d182638e65f783049c6f12245cccb99094d33a62ce8ce9013138d647e85b111f538ce09a8e31842205f2717c68d087138b61d083329bcb0e9c622492992e60d4c4b44893825a370a3e5c0a317411bee2b085670f9515462a886fa8f97224c2b08565125203243e54ce988ee33a25ddc93309be24c22a8c54d0aa2016402e842e8ee303e41b647318076379237dc5650ace1dc437d80c90e611ede2b2856711e221fc06487b6964b073c0e8816e956f2c3c55b828b164906e65dd81b8889b0554150824519a50c1e183844d070d31ee245837318f538ae02180849bab37540144e2987aa37626e0c3f71b8128b67148a2d142138a6714819b032a2ba2714cad5034e2bfa4fcc04f00a201544fc4e2788b6045a2e3c3eb09160c3c25383730b8d114e22982d285a314740e782d1059a156c05e87110a2d38961138b369c4708640c04bb383022ecc6964e218136017a70dc53507aa16ba146c57302f20a3241ec465082920d641a8e1b1072210c26f883c9c3f20e43fe81570fd138760a88153113520d670e8e1f106e139441a4e1f89c213ac41d4e1d89d213bc278894c9c37386c4a984e7129d386e27184ed12ad384e0188e129c3306d40334075805a01d2056c0ad01c905260a481d29c2f0b2c6124e15879a33c2709c1a700bd384620e84389c1f0bd41de833a9c1b02ec0794e0b87863552161c24b0585197e32f85d89c13148425b42238286088c0c34e07843a08fa702c3cb06020d3a0bac00d002605d2701c45b08ea115a700c22b031937fe0648cc48473028411c805e8b2f15ec2cb4d8b85ae0a025c2c2b5049e2e146c54dfd879a0dfa6fdc37d08a9362e15a8d8a96ef2ddc2234d31842234c26fcc145031537de144819f0cd937d6097841b1b8537ce1e08bfe9be30ee46f7c41d17fd03462f68b9b01a137b602b8bdc9bd7088c04c4de9877a0bd419c4c11871e30426f3c0b70e21033e01780ce97e704bc5f94de585e210141884de387860e7c03f801d06fd142e285838099770b7c65d4de182aa1cd26efc3270a42333a6e7c5150701371e12385c08487090c2e0428d84960b841464c5585b2315267bc227029233da63ec4d91b692f3e0b8816f05b6093c15a827c8bdf0ee42f7471f82521c7a071c28901c50cbe291832e806f027401b46358a42373a22ec2d71b8d0ebe22e8c7c875b08545e7400980a2002211dc3af0b420eb2109c2130bc618d411d48d1845a1cda459c8d1116537760648bb89bb70b6c2d34d1b844e346c16880bd022d23462da88d09bb3088404c4dd781e20a626eacdb30ed9135e26b855e9ba70fac2054dd18b0e136a6e7c49502be12e26e6c0fb085535b62c48d6c9b9722341558820997f32fc43d4dc99b12225a5c2c13b17092b5e44082af1025079e0df81e694c7298c57181df15ad36e624884b91b72013425b450f8072143a6e3c25104f905ae011816a9b8b0f3c1bf4dc3815203926e0c30706fd2b7602c80bb15ba03ca44fc83d0556227a6c5c0ef170a31bc1148188926b362c49a892a9447161c6d9855e8c4f288c5048627159536fe44988a3905e0aac483476b8ed6228a3f8c7f110fe36f61578810837305440dc4dbb82a22ec243cc879037e228a3b6c5890ed936e62488517178e12e26dbc25304aa00a26d9c2591b6d288e6d98a229b6f096c0144db5845606223f8c2ad0fe136ce0d38191142936c65188b1d03362c3a447c88f11f92e162c48b8494472bdc3138a228bb701542ed488f90520aac4474ca5994a06dc0d981a1142536be05980b50abd36b628e85a69ab7356c57b81a3144536ae05c842e9b53) (ReplayFast.packedGroup 6 0x106c5294005800a0f4452a805314760ed409783c514a20acc053808b0796293c03785c2800b039c5af85cf001e27440028a410176291412c8ba11c320bba0a3c35314ad03f61a884f28183014c0118975077629541cb821704b639b418380c08177008c10e80ba800b003c4e880e716be173c2f98b970116001407e8a44800b066c34f800502f5039e0298a3b004a25d40a38127147a02f405f8c1f00a628ec053841701cd051e0298a3b014e2eb207ec22103a900065af80010dc902ee26c81888173008c0a340b78506062a049c5fd0ca218942fd861102720a2c0e0817b04620b8a029c08b014e00944ba80b7017202ec51e806b012607c4110822d044e08ac5228a491486290412c82c100a6132407e8a4d0eda29542138a4f0a260efc5d240fd81260884522822b148203f41168a49044e290c236860f8cda17e614280fb148d03f60cd819901fa2742236c0930456290402980b7147a08b4524822714860b0409c8221148a09640f8809700d6022c05380250c1e184430685f91726071408883bd09fe11b2264c093045629041138a43027208845228259045a292404b80b7147a02ec05c808b12ea130426a84c9149a295c0ce87e30c2a05f2236c441070e293a177c2ef14ad07c605b8a3d003e04ac0948e6b14a9024e0ea81f1148208541da8053016e28f4035808b07aa0f3c52a8a4f0256110c049869d08d91f8e094808b014e009409c82c11a26171408883bd0c1e1104527860d070e13fc0e2442781d21f8c213476d884a03a226bc3b501310a4e28885a90abd085600f82b301320f2452841f181da0852045c1f10a4e022c10682198046062210bc02500460e5c26c851104b61db407442158046061a075c21901d507c6045820d014e008c0f883d307aa0f3c5268a55149e08540c78283042e28ec2118bf304332d846f442178046022c1068215031e25d405b80bb05260a445248cf7042d085629881f1841a075600f8098811b134c26b408b803e290410c82111492291410f8a41079e293c1e98a4d05ea0f5452a821514860844522821914920234045820d014e008c29681d503b207c415e82cb147e28f409a85130bf616f401881f88fc70f3c2888caa8c8b27445108a450fc6295c1a9864514951f8e15987e31806019c51f81a3196629023f1c3bb056617242e9869b0cf61f8c1ee4a2193a20eec1598a2114960d4c52b8e19179a39d2510ca2113a119161598ba10ba619ec322830107962fd420b8a2187760acc5d085c90ba61a6c33d86d50fc70e24218844108d1085e10b8a428d3f066c691464585660f5c5278e5b0c630edc1ee459784422cda2c7c06d03ba18c2004c009067113ce5d08a4a85df0d4c52542b3814607e212cc0a103f3003c4e841b39a5a292a0d6c419183a37ca0c6c3511495051e141818681d30f4c1a7400f820a003c52b8147149a06b45298259031a2924523858f01d203e451d841d050e20142cb880081d3003c52b8a53148e051c5268e7714a20d7c5258259031a292402b8283036628fc737812d083a38b407485f5148a19ac10e8df317ba29520d9c283028e29340078a57035a294c12c818d149200fc09d80f9179e28ec250812d1c5a17cc34f82b3098236d20d6c147149a09640078a57020a291c0d681b3147e291401f813b19662e346438e7b179e07e4528835f199d051e12c83d3028e31f2159c58f09e50966520850d148a294c12c8a4d07a639e452181390422003c52b819d00ae03e40828a3b148e0a240bd80990c2608b43228a4905de0aca12cc00f14ae067452982111cee130c528835f149603e40828a3b148e10741448bb2801f0d6c526800f040b1434522400f9d06003c737418d831a295c1ad8a4d04b2381c522418d94a603e451d8105148e08a402b84dd040a163c04c8a4d076a107473b8a5117ba0d7c3f18a550856199c0978b5f1c5a0a0c382818d1442357c5a68938840b015c11482049cf30f4c02b86b09ce328ec732c2911491384e5ce805e8977105c21184ba943f04bc51d80f9143e27426f6c42514a932465ec806697b7016414183b501f227446488bda83032e740c04d2b87822e8a648c08901220ed404c82270442290c52281390336319e36b817a85ff0bfc6484ba38b5a295250fca45014a069c018805f0b9219841ea83cf14aa293c6f486698832294a25dc0f31475051e09d814306b6295c0a38355097628845eb8a43147e291410081dd03521f92074c1a50cd2290450f86670cd62d7c2e980e701d2000c043812d025e017c5248a5513a208a412c8ded14ae39ec5284a1f8cd2290450f89d10142384c2e485eb01ce03a4008808f0671287e50f82591cee295a50fca510fc60f0452a822b1ce11f8e5ff8e648cd3084414481351a562e8c309861716be19ac50f80e6801f0964520836114a6292c73c821103320a241b18a511be2199c3348b5f172e039c007817a84b308bc02b83350456133c65a8189031a32b45218259147e0804529810501f207745238a3b034a10743f1842b16a6319a741ce6f1d0310745294e7f8146017a73dce7714a539e60828a469cef015c73d82f5149e39dc1e78e7909862f6e5ed8a409cf30ee473c833e9cfb0a0c0734e7b877239dc19c8e79883a39ba73bc3b9176a19e473b8dd91cea29126ecc0571bb139de333868d07aa295420c8105148e)))) (q (q (ReplayFast.packedGroup 6 0x2e9c33585c9067a001c34f4003840a02dc5208211001e27440cd8259147603042608063078229547408b7b03360a2c7118613174e2d7c2e48ceb00061a7a060c09714a2081405b8a410422003c4e8819b04b2001426185bf149e30ec0bb8a42812f0cd410280b71482084400789d10336096407183b9012e290c113809900b228ec06086eb01d5030609681751491025e05b8a41001e2744102819b066a038c0608a49045a04e404b8175825e2e8a09cc0b7148201b41dc800f13a20814108819b04b203ae02785f0818302dc520813900da0ee400789d1040a08440cd8259009e17c400789d1040a02dc52082110336096463380b9825a28ec05b85f9148102de11580b714a2016c59b40b780b6081412c800f13a2013c05b8a57036a14ec04c83b503820f4c52680c107aa0f3c0c78a55149e0a0c05c806f01d628ec1478291148e084c52440eb884603ac6f4800302e9070652b81c1069629320e0c4c1001e27441028259079e293c5e8866b0ba6386205bc4cf016e2934102800f13a232b451f81a70312030467141b3843608fa0adc195026a00c473f815b0c1617420c3c2211af105fe0bf817b8062384a0bbc6d70b8905d633585d31cfd051e0a28188828737b451d4111879e376207ec3b91779038e52682b3079e0f545278a55001e19a44e88c911bd1030611783cf149e0f5452a82f500de04cc02a82b3076a00040bb813b028628fc521820f03ba287c2c785e317261c1c29d8625176a322c19c833b0a0212ec210841f08462e5451d82bf1cc902e609781311ce102de1e98ce2814f066c12c86e6812739d40a3408b947604b45ea4053892212f2002ca5700a6143452283c9001e2744045819b000a2902045c2590792022c05b8a430b92187c0538a410456024a05bc00f1ccd029e5d385c50cda130407d8a3b05162924116853509fe0eb2045c00f13a20f241138e25180e017451d8a4d14a610740338bd91bd2293c61d85150982382c0d940538a1a291412c8a570792291c1b1835706ba27445268a53149606c4033808b0b92187c3308ba7012629040538a431c4a301c0298a3b011e37ba053c3c91bee025e6038a3a8127016c2678deb195a14d45218a3f09fe322a045c259045a089c1158a491486290414281990cda2e9c2e483631ccd014e02b805913a2038c51d40058456338a000c975004a00045268005147a02f405f8053076a0f041de8a55149e1144149838680a7024c52a805304b202dc1108a4480a7014c51d809314aa05ec0458a4901262e8a045c05314760304520808b014e0a2c05c80970b8502e605c806d044e290a05cc053017228ea060c22b0182000452680531476029c011821909820cfc3338b5f1cfa061a060c001149a014c7408a3a816f007c1598099078e2942049c093148a014c51d812f00022934211808b014e088410a85df012f001451e8025004601b40378a43012e293a049c259000a28f40128023012601b40378a43149e089c04bc3cf0a2a076408983868127014c51d808b025e00045268423014e177a005c00b02ea0d02002c005003e088410a809900a628ec093806b00022934028808b076a0f3c1ea85e5149e29543358092800b014c51d812700d6000452680510116291412c80b70bca19ac00283cf07aa293c52a809385ea108c19c4005948a09640298a3b024e022c0358051016e179432985dd0c1a001452080970516292414180930b5a29540608a43000a290409c8001149a014c51d8423024e022c01284710882110c527838709fe0bb40e240c1800229340298a3b148a025c0028a41051629242d68a5508460964093808b00d6014405b85e50ca6009423884410886293c28a8386816f014c51d80051482025c14580c0812f2914049825901fa007c26b409384b2001452080531476049c0008a4d0116029c0128097045a089c5248a4305160b0404980fd02220ef42208a4f0a5e0e1a002c023000a02dc12c8d21148902de00281c1004602dc07e41c18002293400f83b914a208ac59b4005800229340118005045207040c382831a5603f20e0c4c1000229340298a3b014e007c01182b304b202645288a45078e0f0c5c38a55149e0a0c36940fd80a628ec03581270173029c04585c2800b292400f822b09ae014c000822b042a130451d812700d62934028808b0bc61794328866b01720cec17a8a4f0e3e0b9452182bd0a2a1cf2000c0050506014c51d8023000203f452440018002007c1a580ba8183030452440fd85162904073c22b030d03061da801f017708b404c400180a628ec053802501760d3c20b80c114a20d644e88001011e02240728b9f01f9000601280bb018229441ac89d106a2292c019805306ae295c1a784171476029c00f80e714aa04bc072800116be02842e78099148a019410e81a31481039e0608a51017600140298a3b003e039c5228c0114922f5c1458a4081cf0304528835913a2014c51d801f04b200040968e6a8183014c51d80e714aa03040bdc12d16f5030601280bb069e014c00789d10566105c51d808b014e03940008be316be293c2e780c11742019c5208a4b0346051a073c2b300a628ec09783bb03f2000601280bb069e105c0298a3b0116029c07280010bbd02ee0298a3b0116029c1da83d107960f1452a8a4f14a204bc03782b30bbe014c51d83d114aa) (ReplayFast.packedGroup 6 0x15946d7840d08e118be24a813b0971079e31781e6801b01cc00040099462003400446e5922a16d44a946e385b20b32369c821124e13b449046b1846208dc4364079876e0e341ee8bbf00f11a766b68dd4854f1a74153890705522042153c2a7054a20ba34ec80111860ac4456403f8ca200fc340805709b208ac59b83648d0304ec2678db48cef0fb44794315880a00ec18a43ff8abe0ff61ff83fc8bc317841fc8a5c87fb0ff4014465391aa247c17088e889a7134c32987a905521efa329c2a505621eaa269c7930f360a9c3ca43c78b6616c447642978a46038a01fc13b1b6a0f1c26980570ca6161c01f831b1b66041414b8531017519b63d386698f360aac3df465f9b5222922fdcdcb11dd134e02b803f078e134c2c38e5302762f7c0b88bcf05b609cc15a85fa8ca704ec01f805701ee039c5e780ed19b1194609d8db48c8b210c3f482351039190e4898d9b123d02d605a80d3191a05c22bdc3f7196e15ec23980fb085918ce2068b508c4b12346bd46158b5e2fbc24345959a52356c25e457d8afa165226bc05f09ae00bc0004613822e0b52308c3cf1b9d183e20d80ac8c172b6453281df15c9126e24d849d01a90a261448ab88083010419945fd9c5216ba2fdc55f04fa02d417f41e58462054c0f243b18762347c1d542ed87da042c17645f38be61efa2fcc58308ea16ba2f9c5b50fb105360e6849d029917c65dc863f0c0a2e0a2f2c8810f3e042c43b428d8a26190c14645e389ee342a2eec32300a517462c084790435163e170858e8453162411445c38c6a359a2dfc3571cb1163e08583eb05872ddc161442f8b4a0c162c78304845310bc060c0c10452108a2a5cdb30a95163e23c8c9b18262fec21583c5070d152e2c48ba918dd145671c85ae8a270b8416145018ab6051a279c247031d119615687ee81b7339c22a40d581aa036c01442d185b20b42146c2a50519001e16d80068827119420944d7805a3882264c4191be5130e28c8c0a8977118420a44ab85d2346a253c51707a61ac2238c04916fd02b609380ac80eb077c03a446d806206bc73f444388a22d62213c2270a2a313a211c5551a5d10862308486883f118c28f83e506460eaa1a0c48909c210d41a043c784561c121a0c34116d90efe1b78bd306d903ce68280f2876b11846828e0d17fa104218cc319081d0eb62918c5a872f22842da8886870f02ec609434b8aca320a1a0ccb90d010cfe3b58cd50ff20ac444342a38546222445282a710e50a8e15188b5055a2352151c29f0546247a19ec15102a6226219dc465081d0cb67288302860f139c6be42ef990a09b20a3c297053208a40a342ed86e6339428142e582160b0a0eac48903a9014e28c805285c7092c36642c180720c4432f8076857f055c35386391c8212a20fccb1f15e2064458a41a1834207e2159c4890ae2152a149c2471a210a462678e00851f138431942599cc233840788ca2845f15fc2d7421b8dc616ba044c6630b960ce40448060843306bc25280651a0e0c52067c0ab019d085e0e7825f187108566308165012d084e05881168413010c03f420587fe0ff45a041b78a2e08241e78cf2834328240d081b683f328240db819f032628420e0c155038209b20f8c023003205ba0f2c6770951077628e81cf05b208220ecc1690005075618784a683a30cb465741c5891e13dc6b241c1998e12aa0c7c15519a506361a68cfa82eb0b6c638414380b608ac69b4139879a0262002c0051506299c0ee8a7881c70f945a540c18aaa157414b40b983ca2f9c13240b78ace376a053c3211079025e29084bc8127154c2aa8b6e811714640e88cd91815018e28e81cf0a2d003e1bb8c0c800f058c06f8280800b001458c81e115d100160f181df15b5000e1288d8a8003000c52683d3000629340318001147604b4524805d000d00060028003149a017410280b71482003c4e8819b000203cc141808b0b922e9c33686b11485022e00789d1040a02dc520819b04b2019a002c003149a0d340458a4900c6000c526805d000a28ec003c12f16a62952002c417000a29440038003149a02dc520820504b2003c4e8842514aa19140538a4f0cf20f740498c9e8117018c0018a4d025a04c40a140638116290c0038003149a017410280b71482084400789d104b2013c0318b9300de293c1e586b08117001c10280b71482084400789d104b2013c0368b9300c7003c4e88205016e029c520400b806639fa002c0070006293402e8205016e2904108800f13a2096402783c5000a02641138a4300da002c5c985cd186a0632005c003149a01741e28099045a29241138a43001e274410280b71482066c05c866d173a39a2003c00b14aa081405b8a410422096400789d10336001c0458b7a8017081405b8a410422096400789d10336001c0458a490006293402e83bb077e2944527822d1755001e0018a4d00ba003c4e88205016e29040cd825900022f6c079842514aa0eec1df8a51149e00145d58e1917f6089c2e48a4914862e9c30740038002002c0478003000e105c5ed80f2801702dc520809714a203041028211001e27440cd825900c5001e001805900160ef40038a4e8017025c5288205016e2904108800f13a2066c12c800b0183130c0024007812e29445d5809714a2081405b8a41001e27440cd8005044e130c52185c50c2e)) (q (ReplayFast.packedGroup 6 0x170a12ec25d03962ae610982d29567164421a8e48812f094c3b180968b8714843be85c311f6203c27b830711ed001e0b28327000d2ab62d88ccd12092a6e0248d2489ab05546a0443389aa10ca523c4f7148d1c6647d871911d908e60cd8238952f2e3c11181ec9523353472f815310892a3e2d985b1116918ce1f28c81188e39cc210400785b6337410a80970ab6001a01cc09b007101d604d80748593155c164418d89ee0632049c4fb01250bf617e8632843300c410c4039807230420d6c3c1035905fe0ca817e951714747274a79833634c2533c5191b7127c62d985b112260afc6ce44138b6227c2121c48b07d2090c6c042c98aba0b2470141d180960cca06bc55d0826094c06b81d10ed523c617480988cef19dc4784a658e7e349a52ecd6b06c92936480840911e90ffe2bf83fe8ee3037463541f7949629341a4877108fd02060fb808089c3244c2708916925b24b42778826838b05a40e24a579662206c15488b494ab0b5c46d4a539b56157a528c3731835128e21a83e90945293e2bf86a0949b0f8c1a68a4b98b2304a1a6c34d182611e45fd842a94931bac5b14a478c6a039c0c648a7848a229a11cc21104712916194804908290c6639f8411063203523bcc2d9004a00643bc81c7013122fe0b180d900051fbe24683730fdd15ae2b588be87ef0fdc63f8455185a310c21545858a8a12b20c6c58503191fbe12587ee917f15b42b788be81b7116c06d4a4381ba000a164c475059216ba520c5630a3e2cea51fc5b3103528f61fd875681b7156423a80da947716cc46d49d18b622742518cbf906ff14b41bf421d996a08720fec5210ac60c8c59d81fd052d288e04c847b0c29288645084e489d31e54403810b10250a6e2c18e1b04560a6a272c5b309ca13c42748916884703dc21144e589ca206a50fc5210b8513962728816843b062410e8202943b1cfc06a8d26807f0d5401f8cfa9433122c72e47f588b6169a0b7cd490fe9037e013801d02dd01061fc804081af037c06b4a1184062004103483f8a4e20fa504c58b0c8725d427585b30c85281e058811a93e316cc44449d18b661ef23f1c7e31771035e06b80288d43116c35049758b6216cc48948f3830a3742450c5330a620262443c3eb0d0a2ee2295c0dd18e902de23180b68a5314a42958098858b092c0df82c4900301140b847f98f160a6a3f7c1bf0a0d0b161b983ed02160b1422547e3821635a23c9c533013118762bb8614847f08fc10141f1822e084c0f8800288e3122403981e4881b054c61e82310d5e18742384017802e103237fc0170dfd0ffe00b83fe87fb005c1fe4615802e185234ec0170d39178600b85e08937005c24d45fd802e17f206ac01701a9152e00b854a894f005c25345c3802e170a3c4c0170f110e1e00b83868117005c0454205802e081210ac017042904e600b8138892f005c24b4259802e09623c6c01717550bfe00b82fe8b2f005c2cb40bb802e02ea3c3c01719d11e0e00b8a228efb005c630476f802e1dba3bcc0171ab11db600b8e288ed7005c6db43e1802e0f823b3c0171b651d8e00b8cd8844b005c112421f802e087a3adc01716a51d5e00b8b408e8f005c5a14099802e02623a2c017166d00a600b80288e7f005c59946bb8d761aca39ec2e71825145600b857708f2145239cc2b9169102de29180b68e6b11d4631445988ea380c6d384588e5312242b88d848e3f309422c471998e6367a146c10b0519079e66181e70d5d1c561b9830f19bd008e0118d768e1715c42448bf0829702140a5804500a51c260ab873486ef117c1bb800f1c2e1162380c01707fa37ec014451188b611d42ac851108a91bb600b8bec8d43005c23a8614898b117c5f5433b802e36c40148b33063b0c7419d43ef877230ca19cc19112c508de02d828083df2a444f58195151d039633a809595a22bec0d38a18810f01cc0f7405d89c6340a02dc55d1a4d01660ca8aac80af2e9c2e4869e803f0ee419c40178e52005c15b871e802f131400b85790e15005e38484c50e7e1ca408080170e7a39541f7801f05761a8438a87830e7205542448021848a334200fc7290572007c3ab877c802f005c26285b50ef1007e39484c505721e3411b8718802f13142d984030e7a1ca426287451b220ae402c80170dda08dc38080c90e71005e2018017003e1ca415c80e1012a08fc02d8057004201740bc89f113ce13ec0d381711519017602e84c480b3005c00f80e1012a08fc262805b00b22a440bc805d8b6a1c5202cc05d00b6016402b86ed02f22ab45098afd015200bc21e86870d1a17ac2e780e5010e018202ec017003e038402e805b00b21d6c3a386ec8eb7017402c8a9b1516107454b4757812a017402d80590e3208fc3a3c179155a2be420e8afc8e8b13146bf84c50af21cfe2da87868e7b13142da87448e532d2438fc4c50e1735fc384c5b309891a862da84c48333066450344c58d421d9c2628b488d4316c43b14341964a09443714287861e0d02142c287050a2aca144c289162113163b1871f0eb61c2c27385b10ece1c2c26286a30ead131638f875b0912128414e85b10ece0ae43948c790e121a9435786a10c8213145d8873f19fa1d1a38fc5b10af21d9a38dc43516d91c160d38a1c8dd70fc459a41498a2e089c0a446e7996a1c6a2c9c4fb0b2511c62718b2e881b) (q (ReplayFast.packedGroup 6 0x37e06f85a506f611d4171848718ae1c7a171c0db0b460b8c3b8437b8f121daa121c24309c10b1616287e885ff025c13f827d018a1e2472a85a505fe11d4102845508ae121c08a802518ad0bfe04287010e690b8e1bd8792812f0bfc22d8475012e1e0427e8c7508b611d43508555020a1c7c7018e05022a2f841b5409788ea025c062827588b60b8a04bc45b0ace14643fa82751a66025c02947ef89c61fba162c83310821e6c417880510160b14410486390c6239a2c7c83310521e6c402858f1015218e4a4828d12a921463ce87e88e53244448a881d10b622dc48c890711ba247c1f6872885ff214447f84fd0436194c3728863103a216c45b8919120e237417f872982a61ca2431c85111fe13f410d83bf8b6a194a10dcd270aaa086c23d810509060efa428c08511fe0a742708d270aaa086c23d879289c31ad427047898a5e1e223cec84f10d621443ce828d10c523fe47f827514821dac47f82750a3227944f3894b123e210c4ab88e911aa0a343ec49e794820e5469a82410b6a207442d87bf116e24644778931846624ae0bc807314d5238649588bd126220a414688e093cb34d413a8a41072a159c64189478b6236742d98a8f0d6a206c3de88ed122e01cc0bc8a70924b04145a3836691ff0a0406288fe924316d440e48ff91fe1dae042876a91ff16940298d3306ba031418d84870dfe28c2471c179021601cc52d44338afe11e4219470b91ba16d4474465392ae24fc474893312a6235417283e90e150b963ec88e90ca62354172894a91b736941df477d8b461df425e47ef91ca1f4c49e8947119e2494162886a8947128c493472984961ca23dcc92112a2238c3e888cb1286219c16289388f2714bc04c47718a2e14bc653476b8e361c062da87008ec328c417d8bf88e8f12ac3c4470b84961c2a39ac85b116e246447788dd05fe244448e85730fdd1c6e42d87bf116e23bc48388dd12220b1448e47058b6a2462380c959124e235449f886d0fb2252c16288e883a714bc0e946df8b6a23ba36cca8b008607721bfc51d1c9a145c00e837e829315742ab81490592385410d4677969e145a1d5c67707551ad62d885b311f610d448246338b6616c454788ed121e23ec48b824b07d60c3c71b46198b6228ea2fcc2c90d4209fc288c5551852380a23ec47d0b02086a270c9750b6613842d888da89c315ac2d888b5121e245c270890504960fb42448d0c86ef11d4288873506ee351a2dcc47508b612e4380451b8a362cea2dbc21316cd131e0258043094d0c2e2aa85530615016e06e805a8973116c64c44a787ca146c5a5405b80b609f2251c30f126511667028a5c88570fe442044158ace30846b78a3c8813124428c84a681a302a40688dc287ff27940c889e683c307845158a0f03362b9a0f0cafd0e0a2b4a0d8cacb14da0784579419f836206ac0cf8ac8805b00bc016800087f320841b98832837718640dd43f78b061a820e2c321049a2e240538b3f03890cde22d82a305c711d438f83cf07021164012811485470b9c2fc424d864218ca042c085151d04962a2840a810b246c092808503b3118c18241258b66093404281d9024a160423c86150b42169415183370ab20fec1fc87470eae12e4148818d05c50cde2c08567085a1e2c10d825119610a8e042824d024a1dc451085b111f623b4487871512250936042812508b611cc1fb8c2b08e6310c2158b7101f61172092c5b303b209342c585b11b3a0a8c47d88ed11121ef46ff863f0c0a04920ecc5b3010a2884126833703b2291c171876a83b32884042824d066e16c42c58889054623ec2c086a10f7a37fc31b8a4703b10cde2d8891311f623b42c0830f0d4231ec48742e3949603ec23f42a995ba10aa0ecc8fb1112243c0ec8916849b3334042423782f229ca0ecc48d07d6350a042c5b3010907161f28463090e2e4407f8475082a08ea071c48f07fd031628f8a0d0646107c1f280e31c0a16e41b3409786ba121a042c0850552228a042c56f046e128c36c8a210b6223ec4828ab30db61b7c35a85b111f61ef433e8409018a030c38d803b07d210d42b780971b3a076450684f7038a021447680731511076640d87610f7a1d942508917091a05e436682e3098e093446d83370b6e0b5c0ec80030cae290469a8313010a01cc538476b82ca0b6c63b827b06360cac3b546d988c2037463644a38ade28842c584a30b620a8c44488fb0f7a2acc5c08dfe8b870b242af44a3846e1fac230856f064e31b464085550b62170c30a848d08f61e4c48b4237846e090e2d88a56846f08dc2d88912846f08dc251856f1442122c2d888fb120a2acc1f484350db61b641718a55048519de7028366882b2d941b342ff91fe19da11bc4a30b62244c06e856f08c2104420a82370b620c341f38a2115ca092c06e84610ace029c2928cff11b508de230841107ea15742aa84150ace0b6c11b815d05fd128e2c58cef15a2128c44187b911ea2b64064863f0d062932251cad10b622884444848b048a334c0aa880f0946204256cc8830f7237fc47a4ad18b1633bc2d884610ade28845688d27082a0f9c1868ad912262b962458b9895b309144444ad181862b44489848b0a860c342e14ad18d5e190466288888b87030c230840f07ce22241228bc51989025e0b285c302ea156c12a80968b87030c06c80d30812) (ReplayFast.packedGroup 6 0x1fd2081c0e300b6001412882d70ace0584632851d022613140b281630205059636c800282c3016c00282d70ace13140718241000a03641ca8a970a4e20d427e8237000a038c29384fd02c2036454b824102d211740b280ff152905a62b580e3106a0a7413a41658b62090a0b0c52b00b5040e002825105ae159c59286ed059a145c2d5845281c7040c06c816502d2001402d82d704a22da408987570ace0584071820508ea116c22a8379187623c4166410381b200140b481610b72016a069c6b101a6247a06cc00504aa000a069c6b103a5016e00280d305ae159c59e805a81a7040c0e3800504a20b5c06c80d31571040e00282d700b6159c59e81c709fa001412882d701b22ae4111824103a202140ba813d16ba040c516837a83a300140808e4a81b3001402d82d70ace2cf4002800300b60b5c2b380d9038f001402d82d71481036613f813d0a3605d202dc00500b60b5c29884ab0131034e54d800504a20b5c2bf85671486034c06c84970abe2d4401385270b6d05d612882d703e22d9a02dc17500b6001412882d71572097445f80d30052071c0e884fd042a1d141b283430131085617c874501fe0db20e8c31b042905d6129800504a2016c0ba84fd0006057422e826f03a21164139827b004a0d0c478811719e909ee0828bae84e722fc1b283e311e207b43bc81c700520c2c70d41d184a205d416b8be103a20be461c800308ba0b5c2b381f5020a2d1c1b6426f84a205d400188bf18ca0d0408b82e9004a2f843a280e906c9094e002805b0006057445f8a6480b7001412882d70482016c55c8e2b0446094c1bd827b04de09dc139427b8f7e23bc48c891f116e24c442d42738b6a0a941d8886c84df001402d825582022d72129c25105ae2ae411182fc80b70904002825105ae000c69a839504a609545b48085022e00941c2827304de021448c805b123d09ce120842b0fd21e6c410864514f9094e129800500060e5469a845d053a090416b883504e608de11b827a84ff094416b81f105a509ee12087e90f3620843228073150509ce2b58273106a09d62d885b312ea1ad438c427388c2349c2aa84ab14450956002856705ae1464641825300060e5469a824104aa0dec11b826f1232139c48f426f8b6a21b43ec892711aa255c118892a846f09bc3df88ef123222dc42d8073046d09be2da886d11aa255c118817915fd0956001839509ca16cc2d888ed120a1ef447d885900e610d45444253800a117400184fd096a12cc1ca824104a20b5c2b385a704a62da40428e2706f600941c2825510da1f644ac891f124e252c1188e5684ab02141bd85b51232016e48e88b700b623bc48e83731221094e49284310811092e20a8280810301140404243906e090c40f41d183a236ec14041e786e6016a0e9c23310b5037e2d88a3e81af06f41b88bf8800b174400240978a4e0212002c8a10009016e66d86bb060d001e1f5882a800b001c06b8005016e09d40428097126a016c06f821b091a074c46188a90f5622ec17688c683a71234385824b03ce1aa427381d284371c144ab41e782f212345ca41d38c960b9202dc08506f5001e002800709fa016a08dc27111a9016e00282db01ba086c02d40d78ace001416d851d0fea079c0e98567000a0b6c28d80d704a620d412a811b012e24d4329826f04e316d445b426f84961b7c1878b9909121c1212ac2e311f9094e0f3870a8487209c41682871075079e12186190ace001416d851b01ae079c2b586328487074c41a41e792ea074e2b3800505b6146c0b2849106fe07340b2805303a609543b141d382ca0b6c0ba810104f5046e4a188390fa2253c465828d1229035e00285670a3a0b6c6414097812e230c2b888ce812f15cc2ba893c800b025c16481d30236021439483bf012e001406e80d683a7025c2ab80050a5e118c51140058236025c1648005010a1ee438d82c510a2037c11887ef02a6079c13f4005812e0b2408d82530aba074c12084fd106a090c3948851000a349c1df400584e638ac002424384de046c04b82c9048509be08d8097106a13f4120825303a6157469382731c5600146ce41499c0a0d9208dc097023605241388a408293147c2ad874e8237025c164876b02920e5404b827104de0954164811b0ace15742ab8df90a32320c4a384708293159c04b814905921daa0a4c55b0a320524029418b8a32062c148862e84f30c9c02940df810a234c48e88630fad025e04b80df0a221a8206fc2a71a6a025c06e827901be13f422b846305fd115e5038e2b04861ca422b8850854f037c04b80dd04f22ff415342ff87ca03fc46d8486854f20d427e824104861ca43298851046a1b9458e8ab515d22c8c153841b02a6163a13cc0c5012e037c13c876b0bf230a41028e0285c723843e3427981be025c2b3851905c61fd413c85f885c7025c06f82e31a6a281c71582ff08e30dec22b879d10b5115e1bd824108ae134c38582a511de22dc48c88e312210a962da82a511a9115e1d888ef0f7e22dc69c8918876308c42da8a7b124e01cc3ec437b9242210a17fc09701be0b8c69a82fd81ba38ac4a342e38922159c13d80531a66169417e855f06ba16a4243427f91ca1ed446f847111b9037e0808097812e09f413f82ff0b4a037c17184750f010b8e06f85a50b460f942438b57076211ec09c852f1881))))) (q (q (q (ReplayFast.packedGroup 6 0x12f212ac5590eba1cfa129c3d304a5090e2c4825a84470a8c12140c1844603020dfcad7055a09520d2c461143a1cfc18f840e8183030423c8c1315760f4c05d40c1914209ac68280d30cda030412080c503ea01cc1fb80830f120cfc12181d714ea21e40df81a484f71bac1098d2684d701ec682816e835716d4441416f9072226c1558914820705bc15882af110503060d5884880f7066406e81990382363c0e081991b52040c0e081990cd209ec03d888f019236a41fb8d890182118c0fa830f04d503061f585830332128445083050f12185427e833f08ce171c6ba81f5061a0f94060407b838206641fb829d1b12160c2508461199a22843c486150f6e13f403d833f08ce0fb40fa848b1af509ee0e08199094205b46d080d3048209e6450883509fa2ba2135c26b02aa248213ac2d9059d09ae13584ae84e71e6c27187d283571fa4155885a834b202c15588dc833f03244144199853a15f20aec19902ba1f9a0ccc15302ae1fea0c9c193033e06645014193834a064c0d58a1284df042c5db425b84b6375a12ccced070909362da8884849732840c6423f99f2103a0c1c25705ce31520b1c4a11521052612582ad05621fda060c149179101ee03d8523064208fc06080d504b209340c18cad02c5096664084bb08462eba06ac4610631030619080a7171208fc06a849b175e073407b80e9181a03043c6836480f701ec192829684ab0ac43f942298a960d14114424781321e1c23b834904b2289c2ae869c812f009c5fb400384aa1fac2c58003094228245478413048a15bc042824713a216c42d9846306ee243c137825107da025c48b848905662e64320830d198a030c41e426f8b6616c447d81b7060a1ad2123c4a10b1603742d980db0b160aec2d880850a4e34d4547881b122e13f43914205848e229a06dc14512ea036c0e0c58b01ba088a0c6c30f0815036e06d83c681bf01cc66b40db8b1603740e08205031a037c2c182e70aca095c06d826f1a4e157c109866e84df1184173858304ae0fd4309825d844e288a0c6c0df0b0614bc0c642058382037c2d885b314421b8438c873d0d6907062d981c1040a097448d848b1442118430c824719a6055413785430d4a1abc3208bb901861b846e383e7082109be666830d0976320406183e7177218dc6e3856d102107062d9820504ba037c51081c1048e09bc66981550f2a09cc2a186af0c8237744074273861e203a137c8f90f760cdc18780c9110e24320e0c8d90f5a235c245830f0192070440342058b6609741cb848b01be1e7c43b8583040a21f466680db10fe0bb44404205872e288472286a516ea0cdc102425d8b66097206dc56507e2036c2e1425d914616c444481550c32091c1478527122d037e2c580df00061faa06fc5b301be13bc04281450b160974131815505762bb429384fc84bb162c06e8e3a84ab162c0014253985e31141b342518b662ab2127c2a109a907de0cd81f6847f0fcc18e40b58e720372049c0930b2502ce05980b4843b010c19d403f86c200fa0fbc3b91a6107d611f85fa83a3073c168870e831b11845114185837e2b6a0b4c16909d6368a0b4c7e509e221920aec155108d05160fa81d103ea05a40ae8223028a1ad40ae8a2103ed05160fa814501de0cac0c681850bc1051e078814682c7058c10e4079813e01e2125c817055e221211fc465197d07d60a2823f066e07d4230858302ba090c2d8891b0b661b8430c8615155a23b44448917121e091c23383ed091a2942121c58304ae0b9c14d8e1b01da089c309423f84f207d211bc58305b20b9c3738d50840b21ec2f28d5d110107d60ae8a2103ea0814111c5b1042b16cc6de8888840b1ad40fbc5b113a216cc47d81b7111107d63c48145149611e41e98aba83e32b3c06c8a0a83db156428041dd9b5e16520e9c5450a0507461938168836f03242a087850b2105d606486851bfd05a627b8d5e828b021402983230289059616c81cf036d05160428053028a071c0b2817502d211f435a4169810a014c6998353028a12442b18761039a1d8c0e883fb02d107460ba81650d69072e2d2820a82eb02140a2815d0b1605d20e3ca8b008e07720bac1db1a66014c250835d06c20aec677829115d62c2c594815b145d05a62c08a52828b05743f5808502ba34cc2c582bb0522051406f416584f202120b1ccb5030608fa0b0c7f919e905762c580dc828b34cc02983610482189a069c0d30c89037645080dd00060ad45c2842f182d03760ae8651000605741fb8c6901ba160c2b38db5004605120aec15d0006160c12782b501ea0a620aec003056a093c13e8583052a0bac2d285831445040e2da84ed1039016e28f874e800b16d43ef400380b61604002825105ae159c23c8003117e1a84089810305a5044e59a878b0859040e23c8581039e072c08183d30606292c268876e82070aa421440038006016c2c086a08007001402d825105ae159c08182d3157209fc59a878b0006092c2198491096207da081c00500b6304c12882d705961d1c4788b6908fe03ec5ae40e3959a2aac1458aee81b32b3c50b81911449016e02d80e301b2116c23a800505ae09442b387f503ea0b340ae8163097200a41fe845506f223c2071c10300b6001407180d908be11d408982e907c2121a089cc5103d9038e0718103000a016c16b85670a4a) (ReplayFast.packedGroup 6 0x77c5e38af281b3076c03880d9047a06c203bc01106aa2c145858077083a03ba03bcb0900ee00441b08b0f01ee14ec0888af681ef2c2458283b91616027c1ef86790d16163421e4077806e2a4c01a8b09160e0e3404f80770bb219ec318401196122c0c01b8a931616143c2eb85e9013e10142f38011050903d601b8a93006a301415a8389086206e42208075157903be07c8aae81b328545658af7028e1ba2060c8931a3a0ab205bc069006e2a4c054812f0bbe083404c4075806e2a4c08e80ab0b92172c2fb85d5021e00dc549811d025604a45868b01079a089410f8074816311045a240af815211ba056c3c301320834056813101762c02056cb0b00d202b404e859715ed02b620c83c100aa2e4c6c38bb5088213245a28b0280a339d40c38af68097345c06d40438f962f3406c403784fa02b4582804b16062c2c01b80b1157a03fc50a803300862c241ab80650b9217ac30782c0808703fc50a803701622af40568b0500962c0c4cd82d10f9500de0258b031336010c586848309022c2415480ff142a00dc5368b91041202dc0ff86ff1b6208fc10e404380862af4585841b0c1e17d45af868f0b9e10e42018299180a29b45c880af0411010e028804b160603bc586812f01fe28540218b0907760b2a021cc290096084c1d780ff142a0af40568b0513360f1404c820d0086038416b83a9168e29b4602809b0b9232a458383010182142a021c20d008601245368acb180a172430f8c8f051503be3888213160e11040258b03090603fc58480ef142902be05b8db0815b02b4025833507ca0a9a056c20914da02b4584833501ea2abc0578483016502be1048a6d015a2c24585804b160610745ff86670cd61a342e9843d180a28541b18a21161d02b6585804b16060ee4154809f05960f7450a867901ee2ed46f88aae80972c2c1108b0504d62c246f28a6d00962c1c0568a15051a106416040ad84d60d7c584404b84d62c241af8a1505f60e647058de514da0884582804b161630142e485cf0bd61a34143840306660d74699829b015e02c45578abd083a02b214dc75701c10a1e5858e1104f909ae1108b0504d619e42e68287160e0a8c14d8a6c85470e84104426b84422c1413582a316160ee41eb804b01fe285405182c907ba29b41c48c050666173c1b6868d096a036c152843c85470ee417d8b07050e19e414c80a305920abc1ee428796162ed41528de884d7100c58280ff142a0a8c585422184d608841a88b0884430b4c53682f9180a174c33d803707120e3458383cb0862310c1438353161e39d457b822101310a1e1dd8b0d08e614a41a74037980a174c33d85cb0baa026c1ee83b7160e00dc1438af685a7379458480ff142a028c16486790b9a300c0338acb0c420d4c54a42c99bca2c2410480a305910b462e485eb015a105c33842cd933607fa165c2a90f962f3436a42c987120e8413fc27f07b901d6579807515ed0b162188428855b0ab458642c189062c3215acc050136303a158c90309c62402032ca1500ca301454a81a10c4229b2157c38d14d90ab63ad8b0085570f5404c42a987120e441048a6c854f03fc1b342a385460a9620e827c854738bc2f7429b980a0a6607f8a14852f1f2c1c582f31a02172a14ace3f08750a3671e8c048517089c579428984420f3c603428787761db4586428587220b02140cbc3184d09fe1db8b0684fb03d4557426b86aa285212dc353161d09566928af2806f1afc01b81db03be2b2c2138af281cf18bc07342479316169a121cd3b187908de2da87ec845316d449f42158eb2229206bcddd0c6e2dd43238c4901ae314a0fec3eb01923512092c4ad0d0604920fac8030ff620c4413879907da05d20e7cb171642066c51c41c78f56032445e405980b207820dfc4190992199c346843c837311446fe41b3956e0a14144416582da265c029ce1f00a638746d0884880a720e470e8866801f148424881cf00a6059400781c68333139c11981790372352a0c9c44f189505361198151140901ee03d8913102a08cc42a40a788c215941908b8907ca07140538beb094e15742638c4705ba07fc39f814302990646016806082df00fc67741638bae196c5da82f101fa0c4c26084a109f905260b18e5f1106054442a41478326189a081cc650ab6018a078cc5f0d4103be06c866506e903661db838b0da9008e0118b5a81830e6c1ce405980b20304077819101b210744fa40ef941610744f940c1959e069c0cd8aa680b3030420e8aa900b227da076c8530b6a2182060c0d915c102ce58283c1161901ee03d823116f901ee3f28235106d00fe01f819901b900fe060807b1a0a040c2908563053a00fc0a4842f01de03c40a380b304b612f40b38229048d02ce290832b064612d462281b2807f14842c384f7199e178c2478635065600fc50f80ed0166041a0a4cd05042a030414e814902de08dc1fb81890b6219b43c481f5037e0cfc24682ed0e1507b612d8255190106ce0d98e4c82df3414060807b02061484231841f0646160c30a83f703fa1e2423d83090979051e2a981ec8207040c0b740f18c6a148407884bf096e059c0a340f186560c6c0788762836706cc10542158fe236fa0dfc1bf1b9105260a4889f1231062610a865e828f158c2ac84930b121d9c0a3802881e303c4121854b0311096e290849502be)) (q (ReplayFast.packedGroup 6 0x293c1fb8014807700d401d89da8137026c64a84d6802b005423a845b01421cdc2d78c130aaa11547018c890f12050c0518835015213f40d940a9810a046a051c73701ba0aea050c45b045a16ac511401588ea116c07883cf002a1e2429a401598760f3c23a845b002a14bc11685550aae380c05086e3022a00943c0838081430f3c1c380150aaa380c23a88d10a5e03741168c3b018a0e046aa802501421c3c08a40a1803a00945c5877c811f118c1d640898aea07f2040c2771a5101de12b8160807b00fc01e40658216035a031c7a70fae1f443d5844d0f350186302862c80bf21cc0bc87fa80ab118c28a40518bba0512027c49100c6057c0b3825f06fa00a2025cdc1058901163bf87fa807b2d2406e8cee806f00dc2d8803712ea00dc6ce8037007a05b40ae8045057622843c4822309fa246c0eb81850c3101160b7803d02ba05b45768043914213f201ec643006f09040b680d300a609e200ac475045a16ba008c03707120114581801506a22c24008803d160d00de0218a15006e2a4c0178015008a2c0c1a88b09014601842e9867b002209fa022cb0b006e2a4c0218a15005e00540088b07080a0a5c5848357008a172c0324045806e2a4c5858405008628540088b0705e60054017829716120d5c5878219159619641888389071e345c5364043802a0d545858043161200540088b07006e2a4c581803b05e60e2c20283110cba1a341ad8b0f144210fa021c359002b010c00a8b0500222c1c01b8a93008a2c2407c8a15005e028c03b4045808600540088b07160a0bd401b8a9301f228540178b0b051a29b46f480891bca199c32c8b030d1a1cc42028389009610ea021cb0516161064586801500222c1c1de84831612023c0088b07006e2a4c01780a30086018458185d30cf60f741c4803d871a02ba00acb05155e00545578011160e2c146f48037152602a43338b5f0181005620e8b0a802300445368045007a00545868b0b006e2a4c03f83a1160610140278439083603ba027c03715261a1c2f58df501dd011600a8b0d002229b45858371142a014402a80a116122bdc1cf80ad01022c1420c80371526379406d8b03080a0a542644015806e2a4c0088a6d1616013c1c4839f07422c245818015142a1f2c2e586590e622c14083842500bd0056027801114da0e84581839f16120e2458580371526005458287310cae19846f880ee802b013c0088a6d07420e9400a835b006e2a4c5658b0b1606101441e8b0f097e16642528a21125d0056027801114da00541d182cc802b00dc549801114da013c1d08b03073e2c2441e8389002a2af4055807d006e2a4c5858405007600f40228a1515961f2c2e5865917360c5c39681571b29013e0088a6d010600dc54980b1160600ec00a8abd015601ac0088a6d03b602cc00e803d008a358c50a8acb09fe013c09c820d03922bcc09b81c30c4617342de87cb00c20bc458480ad160902ce008807f14d902c600880af988a29b2047c0f9142901d617482d4802b00445368015161a114438881190032009405e807d08861d6c62a4015802229b41b88015161201542338c2f0746121a02aca150146014200ac01114da0dc44cd83c3073e00545868c2f00fe020c50a8051003a02841c08af70a3a07ec5a3401588a2378a008cb0b006e2a4c00a8a150136301402a8abd023a033c03a801101622c0a02ac01506e202cc586848306e200540598b0d142a2c2c02a8b0501362c246f380ae80ab0dc400a80b3161a285401b8055157a379c0834055860200dc549811d01e9005600a8359002a0f2c585803715262c24008811d157a03e404c8aaf00aa2c342978e6c80ab027c1dd841b016d005658580cd06be2c0c0778b0505e200dc549840500aa00d403480a9083a036458680f717fe34b40478dc301a2005437f85ed0bea092457986590d1e04dc18a828f087503de2028e2f0ccd03666fa8b61099103365828b0b006e2a4c5848011013e047455e80f9015f2abc20e83b9006e2a4c4cd80af161a114409c8711090204641068025001237f45ac812d17d60b1c58040af877204bc05740b3942a026c02840ad961600dc549839f153a10c463a835106ae0d645818b0f0986285420280a115ee02045658197094a209202fc30111423052028cb0b160e00dc5498a15005e017c03085c90b9e198434680ad00a22c0c20284c908722c1420b8e05099a0dba056c3cf160d014602f8b09142a0eec01b8a93005e01842e9867b07ba0e246788441142a2c2c5848037152600bc03085c90ba619ec34d83bb00a22c1420c846880a3014412d405f87ca2c2c01b8a93142a00bc056805f0b92173c33085eb0d361a346fa8aaf01662c0c20284c908722c1420b8c430a523812059cb0b168a11042338351160a02cc20c846b02622fec58040ad942a03341ae8a9503420d440408b05015a29b2066cb0b006e2a4c0178b030976101403085c90b9e198434684c9087e2c146218357161e130c278892c80ef38f40304011961201dc0668af700222c3c54a853b0f3100460668af700ee285400880d9009a12d436781db03be0952066c077142a00dc54980cd01522abc5848035056a0e341448b0681b300dc54980d9019a02a407740d981b21b3c50a40cd806e2a4c01a801100ee285460285cb1736033413186cf03b603640268c0915ee) (q (ReplayFast.packedGroup 6 0x51c2c0895911aa24fc4a58d83124d018e0b78dff0fa209cc031410392a6235449f891f1a7a21b205cc0b9016a15dc0818074817315dc05a815f02c202e47218a410aee160400a89350afe086c2c180b502ce231c42785f305b2071c0b5c16f0be222a20b3c48d0ad2091436586b719b60dc420f40b98b0615dc05a88b3072e02e442041618aee365c2bb80150b0224d42bf821b016a160c2b4816110ea225c44681e70ff90586246801504e2091436686cb0d661adc18383f919b5057e2bb80b51c8615dc2c182710aee15fc10d80bd124105766cc85771b19051e244848d12a1051605a816e82730aec084412990ea05e43fe4121920616d449d40bf9c6a34146cc88fd0d4638d405f857911ed02fe47a803d115623ec05a887d101e02b61228de0815721c40bc8890811727c4209406b8ac6123c2c382570abe149c1738533189e01aa02dc143091e04dc36d8639007e022c02d814f04da030c72a408b8156123c02d84f70286098c2c380bf04ae32345c5816b080202b4090856314ce022c229412184ae064c5b440ad8286098c055848f00b605ac50684f70b6602fc12b8c8d07ce04dc36d867d1442168c6678395061a1d8c05685bf0a4e028c0908407025223aa05fc03f026e1b6c31c814f17621862055c527014613dc290848f1c120c34055805b0272377c2d98143007e04dc36d8639029e2ec42b1867d0f06287c1f380bf080e09d446b4143816a104a09cc167065e051209bc1390c3216cc2d88a21007e02d42c18d15002a104c4878137199a366405989d08273288401f8d150e7a04de3c480a281d7158c0ee406180c203aa098c0610b7504be030865482430f3c5c58380821f0c3c0aa803d021e151c2a484ad14ee063201ec29d0079041e0a88106804302d4090812f112a252c2bc86a3128a2504244883102aa341401088c4825f16cc4874121824216c42da891082470b640e84121816a04842da8880824316d440986a3169215e448482b7121605542448021115d047e2a88984817315fc2bb821b0b0602d405c41038afe15dc10d8583016a011446a80b985763804084406f844e0262036c19f0ff9016e02d814480d3138c62e406180c216cc034400f801e085a035c25705aa113c117406980c216c43b2406180c21c3405a80610e5601ac3a0806f0e3a01a40368d4b02a22fa2035cd05025d0186030806f0b6a1c92030c10300c208d40224061817201ac034806d03d60184090410380d201b411881eb017218b43028c4c817304bc05c8d050de902e603786f10df202d437986ef053e0914034806d0462054405c406f825e15dc05a80150ac201ac037806902e6040c2308c5b0c2a119c08f869908921bf4399874d0e2e19343028120823f02d40b98103025e15842308c5b00d6181c3278137023e1c5c2898d050e4d047e035806902421bda081c12f002a01ac037806d023e180430185ff0c761adc5ba86470246312422581310a8a0fb438b87730e96015408185090eed048e09780b5002a1bf43aa87330eea03243af8d050e85047e05a811f00d601a437c872b02461d4a08fc11f0b6a1c0a08fc139016a01ac0348123023d04e62da877a826f1cac38b8748826302d4397412f8ed216d43c7411f8b6a1cea089c11f0d222dca081c581085e14b40e885ad0226012c081412d9796082a094cb2b15120e345964115804e147424e8114824b14740b88141022b073408d4029822a00a208dcdc50a2d046609d8800822b045c5b5411187a2305427c86c880bf017c44e410f82aa0c3c134863d0c7e1aac092410982f20a8400841078466021a07bc30f1ae6063207ac21f0bf9028e2c580dd0d6a104c0e2858b010a03d400a80f7018616c42d98085007e246c476890f0146274207bc4bb061a021401f8a210b16071472a80f501b6053c149897481eb2284111803a81e313ac10d40ef8b6a1e52072c1e103e2016421b86870cc237a407240e783de0ffc0d3819b1519036629c804481af16d440a40d18b6a13a2067c5b5116102961cb8a211985027661f80a5013a2772066c489049e05542718cc88183138c1188153048502be1228708808b206c05780b5008902f61508198816f0a4407340b1864e07b201dc6190e1500be017803a815b12644794093807e355a03ac4131149011605b880310360114056882c808b1fec0588809002a20c405b88031036011408480bd104e118430e847b00ea02dc4018575002a20c41f68d0f048a18dc32085c1012613d441b848b107d024e00a883107da20ec1598093106d02f605b88030aea1fec3cc881b03fa1a8c41b84890af220ea022c01510620fb405b80450ff602c440487991006206c05e882703ea37fc31b863f16ea1814223844b0246119c1c7861d08c6207a05ec3ed08c2187413d846708f6111c349863b00eb1d7c0618d270aba026437f807481631e6400a8831016e200c40d810b05c2144c325863b016a1fec0228ddd0162209c416846107da0b0c233861c816f206c2d98d05108502ce06483eb02161f8c65d84ca81631e6426580c3019231ac41340af8b66210a056cb4905721fec6b888370d7220ec24485730af633343cc883103fa209a055c31b199d02a6173825703d2113c16740a386e6042c5dc863d0c6e1adc5ba81d31671013e7008010801f013c00740a182aa08c415f81ba802b) (ReplayFast.packedGroup 6 0x38c2018c50d0df6011429d85670b3614342cf856302da2844099801b040e30c426080670b922e9c71880308087159c005859b0a1a167c2b1805702da284409982070056011407f84c101e200cc4b789630a7638c44b98617099a19ac08c402b801603fc0788033007a02e4015804712c6259c021897300da014c186833506cd01b6494896b010225c2023c5670b3614342cf856302da284400d820718621bec0da819b134600c64d284c1006226743e585c90cc203f4266899e806315942b38353194a267c4d08bd101c219ac01889808057159c005859b0a1a167c2b180f1017205b4508801b040e30c407f84c1006615944d9896513321bec02189b5005626b47238ca513622f44070866b130600c62e98c928057130428684cd07de26ba005c0330a1a158c2b3803102da04f40f981db186e013400589b312ca25e402389ac8017002c018813d186e01342b1856702da076c0f980f1006600ac0cd89a312ee2674023c3910d7d00ae0198567006207cc005813d186e0134015856302da076c07f80f10ac225bc4b1895b12d2010c036400b8ace00c40f98033027a30dc02680490056158c0b681db01fe03c42b08045008e002c4b7895b12d214ec036cc27072225cc0b18053899a25aa005c5610aca159c005897d1312026c031806c8017130429d800b138a26740fb84cd1385002e260800b0b92172c33085d501fa309c4bf84cd12f5011e28689b312ca25e44d68281001500c607f84c101e200cc28685630a9e15342cf85650b3602e402b89b312ca26444cc8031026a014c26d8103136a076c105846d02b60d1c2e484a5174e26b40be804701220ccc1c486dc80a7143402b899101e226644b2803100661bec4d985610172011407f84c10aca137402981db184605fc0ad85c90b96198430481590b6209142668829135e1c8407e86c50aea0fa417b8b9880af03c405c804501fe1304019850d0b3e166c084805712de258c29d8e3312e6185c02984cd0cd6082c08cc96b1c1e03f44b6405781fe03c405c804502121304019850d0b3e166c37d8057134614ec4d28053099a082c4cf8c230b9219845e880fd134232944ce405781fe03c405c8045021200c426080571c65042626080f1006625844c7899503ee14ec4c984cd132d02e605c810912c2066c4c74109834e0ce205cc50d12ca26440ca899880a703fc26085630ac20424078850d0ace011405c89910b62014a05cc4c1017225844c781f7099a264a05cc5630ac215942b380b8821303c4019850d12de268c4d989950df6066c08c410381fe130407880330a1a28b40228103021214ec4b789a3132a1bec08cc17b1c6504262b085630ace14342b280b9132103fe07880330a1a158c2b084fd106a25cc4da89cf134a066c29e804481e314342b1859f0ac215942cd856701e213f441a8cb501fe265c10180b881ff14342b1859f0b36159c09d815c81e303c426c81090aca133c07f410981e204242678972821303c408484cf1391042608480f1098200cc286859f0b36133c4e7836902c2082c4cb8ca50062051c4e68bd917a10426078850d099e26d2078c0330a1a16742b1859b0ace04244d9812d02c204644d683b301e225e2096c12d0a1a04244b28991035e0112096c50d021200cc29b89b2821313742608033021204b429d84d9138e0da40af8161809a394a0afc1b50a1a1bec2b1859f0ac2166c2b38995006219244e58ca512fa082c0f1816900a504b608481b500890426019896f0a7616742b1859b0ace01140d489611ca6046402683b312b625a4078c3911442042206cc4df01e100ce1e4803301b208940964147834e348a096c50d0b3e166c10185630ac2159c01b40d98a9a120c2d74033825a057c01940438a1a068c0ce89648067010c2b18561106a010c06c816109b20404260850d12ba260c4c389810066051c14185610ace0aea0b0c4dd06d5010e06c859d0b3e166c021835702be0404123415f80860d5c2a884170ac6159c4508097175d010e021836a82bb28440b640438ac2158c0214081810203ec4af40818ac6159c6188565083a1544040895c81b3047c06c89b7025b013428685630b3e15942cd856702da025c61b8333074e04b206cc50d0ac615842b38097023e26ac4b3803301b2270427e8357098226e4340801103361a7c53c85c9077a2e9c4dd85c513520f943084147833608440c0869e81b314344d581b501b1047e2b3856102dd040e2b280ff80c6040a07cc0f906b603fc4c689b9137e107408f412989b620d2084c5630ac21b4a081c5630ac2159c0b240b980c6014a054cc4b0b0602a2051c7a9019221ba044cbb10075018e3c48063026e1b6c31c8a21007e162c05a8d99082627440db8ddd01461cf401d4063800625d405a80850a4e062c2c582bb0b6216cc2098a8f008a042448b404f8f12160c04280b9002a15dc2c089350afe057405a804f1c86021410d81470112350c31b8085016a018a044c08504e1013e2bb8583010a15fc10d80b9028e00542c0893502ba15a42a680b50252118c02781030a46316c2f980c9011200840b5805d1a8a2072044c8cb1272250c0448914820700542bb85810b06021449a80b90afe086c0a38103009f021405a804e825315dc2c180850afe02d40af804f84360aec0b78129009d057e2c180850aee00542bf821b0172)))) (q (q (ReplayFast.packedGroup 6 0x1a9c07c80db029e12a42a38639016a09940524019800603e406d814f144204dc36d86a7095e0c346408062802f0ebc08a40138a460232004c0b5000604dc36d8a21007e1284045400780c624ca002c15704d900060098b49000211e46e6400180022d240038d051a1e0d7414880090652108408086ff1a4e33e406a4001800202d40038d051a1e15e4700824106c213ec009830d00122d2414e8015004203ec002885d01da01643ed87dd0f2205d43f04005816a38041208b49053a001402c805d024216d4460840d126d004e00383531a1d001e6878b49053a000405a8d0509f615e40028d0f00260d5c27d8001002a02d42bb8579002e03a4013801d01aa341405c83430032009407980e101320ba446884671c0a01f411d82411c0214bc037800900420784073802f000e16d40a480bf080a038c0514007800e006c19e89d50c16298c1db8ad48037211c064885e802f343c1ab8579169200542bb847918260f4c0ec8a4b00961c4c07d82250ced004e68285790002343c27d8019001200541b383e516920a7401080b5002600160228005046e035c2da87ff015e205a009c36707ae38041208d0f09ba2d2414e80b503c207c400980170a7e1b1c31c801b02a20afc6a080ce803714fc36386a70356054c282824c802f2d2414e80b5002e017c44e88990182222200bc0b5067a090468784dd0b16005c46488b9119a22d424480690462079466886a515be0e3c2a48b75037e111200bc0b5067a343c26e8d4b0c7a186c00b807b12262cbc4a640179a9618dc5ba863d0c561aac1228d0f09ba2d2414e858b1a1230f466881bf1246245c2a280df0142335c01c84448027004c4238869109a033443240138b6a211442b8855015a212a004c001016a1a8c0b640078f8a1f3c3e48a190fa900060008483090a1872000c001016a001c351809700120f4c2bb80bb0b5d002623c8110800300641b38007009a343c25a80b5012e15dc0b8806707ce04ec09e813f028230c40ed80150af2008c1998031013611842108ccd002e0ed4036846708f603d408b80010036004c4fd8a33146a286c5008a29083a0ef468c8127013a0022009cc3f003e29bc53f819b0025007e00f8ac3192e2a8200fc013003e066c57a8abf16262ac41078127077a10742ed401f9532325c56040138042004c022401b94722c5c5908a87158e2a940e7802d047204740774001816a001c687801906ce12d40268171027e04f404b8023066605042bb801708c201b4210847b01ea33341da80150062026c09d81331862076c00d8015022e007c61f80150042288c10680010d9e00d200fc9df13de007c51b400193f2010c4ef80290001010e61f802d006a01e4562811d154500d65388a8114be2964542819b024e0ee40304023800e013405a8d0f096a05c400a857700aa011c011401b80320d9c003804d1a1e12d405a809702e204ec09e813f028204cc618830d03b6005401085770b160ccc018809b080611842108ccd002e0ed4036846708f627e407a801b022e10fc344868d0c1a173c01a8c3f032100d6000802913b2274c4eb8a6902162f02014c11d006a01e44ff40018002278c4f689eb13d2278404f812702160edc383401b803233341da89f90035007e01a807880371184201858b087e1a24343868d0c1a173c003806d1a1e005405a8b49006215e42bb817100ce0f9c09e81331862025c00c84dd053a053c0ed80211a0a288c08b8029041a006c0218057003e1f0c3cb87a109e61f0202bc7a305261f32021c0450f9e1e94102818f0fa9007e1ec83db0c4a04bc0c881c3021a27f200dc7b10f5e18943d94019820a2d22003c50d0aee001c10080f104b9001e00385a10b4a080c231848504a601ba009c5b5101a205c3128818800f145400a85770c3a11ec04c86ff08ce343c5a48071016a162c68280fd052213ec2bc80190b46006c0828cf31bca31141a980a7020203ec00381e103e20164021843d00261a1c3308de9003e07e2021c9f903e2016407280e703c210f402186870cc237a404a40438cea02ac6f480cb018e0bd40988662800f008402280ef01a232f41f680071045006e2bc8b49003615e41f281050755006e617807f003a03a42418366803302445f28209188a01fc25d801b0032007402182610802015a07ec2d9095503c62d081ca80bb204405a887f01fa03c42bc805c81fb1a8c07840f9808e018a078c90704a2018a02ec90102aa00f4090805d120e0a3c12288ad026e1b6c353806880bb02a4090890101e202fc07c80c31a4e0f9c02e40f992020ac40aa803d05de0482078c12107d6017602e8d05115902a600a80208017002c05440b980160cb2011c00b0045026e00582588123002c6d6408f8016146a046c00b16750206005808c80db002c0ff406780162d6a02bc00b0abd014e00585a6808f1e240e2400f84ae003a021c01b003a127a019c11b027a0692018c097024900a616c80288057002c0474011861e16140c6400b802204140054011823e002c00880f91381004628689ab005626f429d859d090e0aac1158011033a0112015c00b0ac6153c2a6856106c60d644e0812904561d12005c0f10066143407f84c1001600ac0188965134e266437d8176806300ac00580ff098203c4019850d0ac6167c2cd856700ae05b4508813300861bec01889a30dae) (q (ReplayFast.packedGroup 5 0x118c006400f941a016a006c0b500e2008414180b5009e1684122800f0006003402880170062012405f837307d6010402d848f0a6203ac03f816f05762a7a020c48d0ea2336a007c067004201b41f584a1016a0c3c2da800f0092005c6e98d7509161a0c26e80d90da2010402e40518b6a002e05a85a5005e00b4003818900ea017c01085f107d600ec005801d02ea0c34028830f000501462d0800d002e333c02d848d00b1002e004800a8073013c00780b5001a000c2da802d000e06240128051004202cc01d80690245003e05a800d000600c42308049017e043c00c400d88c20194045808d0b4202d4248804f01d6006c02480310072003c0a5800d0045003e05a800f0a4e02dc013805b02720062046c08b00ca02d42d0808d007616d40078527003a02dc02d81390089023604585a1016a1244230804f01d6052c2da802f005a01540068024811702d40384065816a01c405a816f0042118404580650b6a006a032c02108c20194036408b805a0194003408991421e2402d8cc1002d018e031805c810b16d40114081879e01fe22083828043116c01040098306002203ec03d09e501ee01e814c80f300f46a9407785b20d2a038c07500df16d401440598ae607f200ac059199a02d400a8c13060a01b4010846307d6019c18780690b6a012412580f7002e149c06c405980b21ab43418ccd016a0054609830500da008423183eb00ce0c3c0c680690b6a012202ccccd002a0c14010846300ce0164036871503aa005c293805a80db02fc2da800680b3304c66684a109ba129402080d900d20162020c30508c611e41a68ccb1a7e01046b04069802a00841f580b500ea062402f802d110e05d401d82e70039019e01785b50061000e00186e480c7000c11440618006071a02fc0030429016e001821a80b3000c5dd40578006364a02ac0030eb1014600184a2809b000c069404b800617ca024c0031cc5010e0018b54807f000c49f40398006237201ac003123d00ce00188ba8063000c477402f8006249a016c0030fb100a6001888a804f000c45b4025800621b2011c00310b5007e00188e8803b000c46a401b80061efa00cc0031039005e0018c9d12390026173801504ae160c67a80fd00ee2cd40408e1a8007000c00480b100c5002603180b5002e05b40044017816a005c28c849100a22e2c0318047064e11841d78a450065005e00b8003800625d200bc08500c600240a78ccd00b6021409b86db0c7207042c582230112050a004c04701b5000e004803f0005002600480f900c600640018a21026e1b6c35380db029e12bc186801b002e1cfc02484ba8037000c51081370db6) (ReplayFast.packedGroup 4 0x362da80188013002401d8067009a051405a800d004a01d40228151048200dc0168073010e18a431d8d4b04da0074061805505ce312c69384bb089e020c1988d4f178e2982006c0b50b6a00a42da80230b6a01340068151003100362da8019001a016c0548145016a090401b8527002e02041b98ae3163601ac15d400d815202f42da800d0c7a01e42a480271896119c3128789002d0036315810700350026018803b002e00340108009199a02d403882d900ce018c054834b07da1484001848b006616d46c180268067007401a85751a8900860068ccd016a01c416c80170186002403380a906960dcc29080030916018c1f680330b6a008400e403381520fb416c834b0a42000c24580c3016a01c40138021848a15d428381bd1a4e1574524400d8152005c00685210006019c1b9848b016a140c03686bd0d820fac18787150cfe19cc1c9818d0a6e017a006c009016a01c416c801700a600cc00680210c7e1b041b980b500e2140c2a3814504cd008605a807100120b64029800d002e00cc03683eb06e6013c3418697183231240408467025616bc1168b791ba60c340d68021016a333c04982bb0a6a0f4c593400d816a017c0068060806700bc00680328063076c05a851d007601c416c80310072014a018c51d00ed00860c68002801b))) (q (ReplayFast.packedGroup 3 0x4e00480b50025006605a804f0012006c02480a908c6002c031861508ce044c085803b002700ac0628036801f122c246800f0005003605a80130152062402580b30085002e0ec8009801a0024666803500160c12004c00d007e003405a8189015200bc0048075005a042c2f880c300be349c23085550c2a119c5b986950d6e0222006c00d0f12002400b8021000602d42da8029003a0062010c067015202d400480170042016c2bf816f00e216d400d80b31bbe02fa010c00901520dcc66d86c30c9e123405a85b500e2006c13782ed05be304c031401d89da01f2006c789010a005c004801d00f6003200ec0b500dd) (q (ReplayFast.packedGroup 2 0xc023800880070064002800303b600640038009009e0032001c019005a001c01e800500aa000c00b80090152002c1f585f1007e003c00f80331142088a002c0dd00e9000e00c8025007a001c13180550036000c02b80050c7a18fc3558683002200bc00a808f00260b7200dc0090016031200cc5b50031) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19498 : (runProg 6 (evenMask 217) (s19498,get4 s19498 0) p19498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h64 h69 h76 h80 h84 h100 h112 h119 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u79 := (R u112 (R u80 (R u76 Z791 76) 80) 112)
  have u78 := (R u112 (R u80 (R u76 Z797 76) 80) 112)
  have u72 := (R u112 (R u80 (R u76 Z802 76) 80) 112)
  have u96 := (R u112 (R u80 (R u76 Z803 76) 80) 112)
  have u36 := (R u100 Z1818 100)
  have u108 := (R u112 (R u100 (R u76 Z2286 76) 100) 112)
  have u48 := (R u112 Z2454 112)
  have u55 := (R u119 Z2825 119)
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
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s19498 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5093 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1123,Z6774,Z1123,Z1123⟩,Z2131,Z3454⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z5344 u96 96),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1339,(R Z6988 u108 108),Z1339,Z1339⟩,(R u112 (R u80 Z2484 80) 112),Z3712⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z5619 u96 96),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R u65 Z1698 65),Z7588,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2738,(R (R Z4110 u78 78) u120 120)⟩,⟨⟨Z942,Z6118,Z942,Z942⟩,(R Z1920 u69 69),(R u127 (R u121 Z3056 121) 127),Z4679⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5146 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z6818,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,Z2206,Z3519⟩,⟨⟨(R u7 Z340 7),(R Z5412 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1396,Z7158,Z1396,Z1396⟩,Z2560,Z3757⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z5741,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u100 Z1749 100),(R Z7723 u108 108),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u126 Z2816 126),Z4231⟩,⟨⟨Z979,Z6426,Z979,Z979⟩,Z1957,(R u126 Z3207 126),(R Z4941 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5188 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120),Z6888,(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120)⟩,Z2295,Z3570⟩,⟨⟨Z436,(R Z5478 u120 120),Z436,Z436⟩,⟨Z1461,Z7348,Z1461,Z1461⟩,Z2613,Z3808⟩,⟨⟨(R u65 Z847 65),(R Z5825 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1791,(R u57 Z2940 57),(R Z4319 u96 96)⟩,⟨⟨Z1044,Z6562,Z1044,Z1044⟩,(R u7 Z1995 7),Z3323,(R Z5006 u78 78)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z5282 u120 120),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1282,Z6948,Z1282,Z1282⟩,(R u126 (R u112 Z2386 112) 126),Z3642⟩,⟨⟨(R Z491 u78 78),Z5549,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1554,Z7515,Z1554,Z1554⟩,Z2668,Z3864⟩,⟨⟨Z899,Z5974,Z899,Z899⟩,(R u100 Z1860 100),(R u126 (R u121 Z2992 121) 126),(R (R Z4457 u96 96) u120 120)⟩,⟨⟨Z1082,Z6731,Z1082,Z1082⟩,(R u112 Z2058 112),Z3386,(R Z5063 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5112 u84 84) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1127,Z6796,Z1127,Z1127⟩,(R (R Z2159 u46 46) u58 58),Z3489⟩,⟨⟨(R u7 Z306 7),(R (R Z5349 u96 96) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1349,(R Z7032 u108 108),Z1349,Z1349⟩,(R u57 Z2509 57),Z3726⟩,⟨⟨Z599,(R Z5626 u96 96),Z599,Z599⟩,⟨(R u65 Z1704 65),Z7592,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2745 u55 55) u61 61),(R Z4127 u84 84)⟩,⟨⟨(R Z966 u84 84),Z6150,(R Z966 u84 84),(R Z966 u84 84)⟩,Z1924,(R u121 Z3060 121),(R Z4699 u120 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5155 u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z1172 71),Z6834,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2236 u108 108),Z3530⟩,⟨⟨(R u1 Z389 1),Z5429,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1403,Z7204,Z1403,Z1403⟩,(R (R Z2582 u54 54) u58 58),Z3778⟩,⟨⟨(R u7 Z719 7),Z5759,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1753 100),(R Z7759 u108 108),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u119 Z2863 119),(R Z4262 u96 96)⟩,⟨⟨Z983,Z6454,Z983,Z983⟩,Z1966,(R u127 (R u119 Z3254 119) 127),(R (R Z4953 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5206,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1244 57),Z6892,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R Z2319 u46 46) u61 61),Z3591⟩,⟨⟨Z459,(R Z5496 u120 120),Z459,Z459⟩,⟨Z1485,Z7490,Z1485,Z1485⟩,(R u119 Z2640 119),Z3830⟩,⟨⟨(R u65 Z854 65),Z5833,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u100 Z1796 100),(R u57 Z2947 57),(R Z4371 u96 96)⟩,⟨⟨Z1053,Z6646,Z1053,Z1053⟩,(R u119 (R u71 Z2013 71) 119),Z3351,(R (R Z5026 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5304 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1312 u58 58),Z6959,(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R (R Z2422 u48 48) u63 63),Z3649⟩,⟨⟨(R Z518 u12 12),(R Z5584 u120 120),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u127 Z1594 127),Z7520,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2675,Z3881⟩,⟨⟨Z910,Z5998,Z910,Z910⟩,(R u100 Z1867 100),Z3018,(R Z4463 u96 96)⟩,⟨⟨(R Z1099 u54 54),Z6736,(R Z1099 u54 54),(R Z1099 u54 54)⟩,(R u57 Z2086 57),Z3415,(R Z5071 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5118 u84 84) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1135 7),Z6804,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2185 u108 108),Z3501⟩,⟨⟨(R u7 Z316 7),Z5385,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1384,Z7096,Z1384,Z1384⟩,(R u121 Z2538 121),Z3733⟩,⟨⟨Z625,(R Z5630 u96 96),Z625,Z625⟩,⟨(R Z1734 u36 36),Z7603,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u119 Z2757 119),(R Z4150 u84 84)⟩,⟨⟨Z971,Z6358,Z971,Z971⟩,Z1937,(R Z3095 u58 58),(R (R Z4904 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5169 u84 84) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1193,Z6846,Z1193,Z1193⟩,(R Z2240 u108 108),Z3545⟩,⟨⟨(R u65 Z418 65),(R Z5437 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1412,Z7222,Z1412,Z1412⟩,Z2590,Z3784⟩,⟨⟨(R u7 Z725 7),Z5781,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1758,(R u127 (R u119 Z2868 119) 127),Z4278⟩,⟨⟨Z987,Z6510,Z987,Z987⟩,Z1974,(R u64 (R u62 Z3275 62) 64),(R Z4974 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5233,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1268 121),Z6896,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2336,Z3611⟩,⟨⟨(R Z464 u12 12),(R Z5503 u120 120),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1497 u125 125),Z7495,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u119 Z2651 119),Z3839⟩,⟨⟨Z875,Z5858,Z875,Z875⟩,(R u100 Z1845 100),(R u121 Z2952 121),(R Z4427 u96 96)⟩,⟨⟨Z1067,Z6713,Z1067,Z1067⟩,(R u71 Z2021 71),Z3357,(R Z5045 u78 78)⟩⟩,⟨⟨⟨Z247,Z5318,Z247,Z247⟩,⟨Z1319,(R Z6967 u108 108),Z1319,Z1319⟩,(R Z2427 u63 63),Z3675⟩,⟨⟨Z535,(R Z5608 u96 96),Z535,Z535⟩,⟨(R u1 Z1663 1),Z7552,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2684,(R Z4055 u78 78)⟩,⟨⟨(R Z914 u84 84),(R Z6014 u108 108),(R Z914 u84 84),(R Z914 u84 84)⟩,Z1871,(R u57 Z3032 57),Z4554⟩,⟨⟨Z1103,Z6746,Z1103,Z1103⟩,(R u121 Z2115 121),Z3427,(R Z5079 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5123 u84 84) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1146 7),Z6812,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2194,Z3509⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79),(R Z5405 u120 120),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79)⟩,⟨Z1391,Z7123,Z1391,Z1391⟩,(R u121 Z2548 121),Z3741⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),(R Z5645 u96 96),(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨(R u100 Z1740 100),Z7641,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u126 Z2803 126),(R Z4182 u84 84)⟩,⟨⟨Z975,Z6406,Z975,Z975⟩,Z1951,(R (R Z3123 u108 108) u128 128),(R (R (R Z4918 u78 78) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5181 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1205,(R Z6874 u108 108),Z1205,Z1205⟩,(R (R (R Z2264 u12 12) u36 36) u48 48),Z3564⟩,⟨⟨(R u65 Z427 65),(R Z5461 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u76 Z1436 76),Z7263,(R u76 Z1436 76),(R u76 Z1436 76)⟩,Z2608,Z3801⟩,⟨⟨(R u1 Z823 1),Z5805,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1787 u36 36),(R u64 Z2896 64),(R Z4302 u120 120)⟩,⟨⟨Z992,Z6542,Z992,Z992⟩,(R u7 Z1984 7),Z3318,(R (R Z4985 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5244 u96 96) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1276 121),(R Z6913 u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2345 u125 125),Z3633⟩,⟨⟨(R u76 Z480 76),(R Z5517 u96 96),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u126 Z1535 126),Z7507,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u119 Z2658 119),Z3858⟩,⟨⟨Z885,(R Z5869 u120 120),Z885,Z885⟩,(R u100 Z1851 100),(R u121 Z2961 121),(R Z4447 u96 96)⟩,⟨⟨(R Z1075 u69 69),Z6720,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2033,Z3380,(R (R Z5054 u78 78) u120 120)⟩⟩,⟨⟨⟨Z270,Z5338,Z270,Z270⟩,⟨Z1331,Z6980,Z1331,Z1331⟩,(R u127 (R u112 Z2433 112) 127),Z3691⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5613 u96 96),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u65 Z1689 65),Z7581,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u100 Z2700 100),(R (R Z4071 u78 78) u96 96)⟩,⟨⟨Z926,Z6058,Z926,Z926⟩,Z1908,(R u121 Z3046 121),(R Z4578 u120 120)⟩,⟨⟨Z1115,Z6757,Z1115,Z1115⟩,(R u121 Z2123 121),Z3443,(R Z5084 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5099 u84 84) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1124,Z6793,Z1124,Z1124⟩,Z2136,Z3455⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R Z5346 u96 96),(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨Z1341,Z6990,Z1341,Z1341⟩,(R u112 (R u80 Z2489 80) 112),Z3713⟩,⟨⟨(R u76 Z586 76),(R Z5620 u96 96),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1700 65),Z7589,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R Z4111 u78 78) u120 120)⟩,⟨⟨Z954,Z6126,Z954,Z954⟩,(R Z1921 u69 69),(R u127 (R u121 Z3057 121) 127),(R Z4682 u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5148 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1167 71),Z6829,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2207,Z3521⟩,⟨⟨(R u7 Z341 7),Z5413,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1398,(R Z7159 u108 108),Z1398,Z1398⟩,Z2563,Z3763⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5744 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u100 Z1750 100),(R Z7728 u108 108),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u126 Z2818 126),Z4239⟩,⟨⟨Z980,Z6430,Z980,Z980⟩,Z1959,(R u126 Z3208 126),(R Z4947 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5190 u84 84) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1235,Z6889,Z1235,Z1235⟩,Z2310,Z3574⟩,⟨⟨Z440,Z5479,Z440,Z440⟩,⟨(R (R Z1470 u30 30) u61 61),Z7383,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2623,Z3809⟩,⟨⟨(R u65 Z849 65),Z5826,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u100 Z1792 100),(R u57 Z2941 57),Z4339⟩,⟨⟨Z1046,Z6602,Z1046,Z1046⟩,(R u71 Z2007 71),Z3324,(R Z5008 u78 78)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5290,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1288,Z6953,Z1288,Z1288⟩,(R u126 (R u112 Z2388 112) 126),Z3644⟩,⟨⟨(R Z514 u12 12),Z5575,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1574,Z7516,Z1574,Z1574⟩,Z2670,Z3866⟩,⟨⟨Z907,Z5978,Z907,Z907⟩,(R u100 Z1863 100),(R u126 (R u121 Z2996 121) 126),(R (R Z4458 u96 96) u120 120)⟩,⟨⟨Z1088,Z6732,Z1088,Z1088⟩,(R u112 (R u100 Z2061 100) 112),Z3388,(R Z5064 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5113 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1128,Z6799,Z1128,Z1128⟩,(R (R Z2161 u46 46) u58 58),Z3495⟩,⟨⟨(R u7 Z309 7),(R Z5350 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1358,Z7042,Z1358,Z1358⟩,(R u57 Z2512 57),Z3727⟩,⟨⟨Z609,(R Z5627 u96 96),Z609,Z609⟩,⟨Z1706,(R Z7593 u108 108),Z1706,Z1706⟩,(R u119 Z2748 119),(R (R Z4138 u84 84) u96 96)⟩,⟨⟨(R Z967 u84 84),Z6162,(R Z967 u84 84),(R Z967 u84 84)⟩,Z1925,Z3071,(R Z4711 u120 120)⟩⟩,⟨⟨⟨Z35,(R Z5157 u84 84),Z35,Z35⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z6835 u108 108),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,(R Z2237 u108 108),Z3531⟩,⟨⟨(R u1 Z392 1),(R Z5433 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1405,Z7207,Z1405,Z1405⟩,(R Z2584 u58 58),Z3780⟩,⟨⟨(R u7 Z720 7),Z5766,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1754 100),(R Z7838 u108 108),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u119 Z2864 119),(R Z4263 u96 96)⟩,⟨⟨Z984,Z6494,Z984,Z984⟩,Z1971,(R u127 (R u119 Z3255 119) 127),(R Z4964 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5209 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1248 57),Z6893,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2320 u46 46) u61 61),Z3593⟩,⟨⟨Z460,Z5497,Z460,Z460⟩,⟨Z1487,Z7491,Z1487,Z1487⟩,(R u119 Z2644 119),Z3833⟩,⟨⟨(R u65 Z856 65),(R Z5835 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u100 Z1797 100),(R (R (R u57 Z2948 57) u58 58) u61 61),Z4383⟩,⟨⟨Z1054,Z6654,Z1054,Z1054⟩,(R u71 Z2016 71),Z3352,(R Z5027 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5305,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6960,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R Z2423 u48 48),Z3651⟩,⟨⟨Z519,(R Z5598 u96 96),Z519,Z519⟩,⟨(R u127 Z1597 127),(R Z7527 u108 108),(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2677,(R Z3903 u84 84)⟩,⟨⟨(R Z911 u84 84),Z6002,(R Z911 u84 84),(R Z911 u84 84)⟩,(R (R u100 Z1868 100) u108 108),(R u57 Z3020 57),Z4531⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z6737,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u57 Z2089 57),Z3422,(R Z5073 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5119 u84 84) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1137 7),Z6807,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2187,Z3503⟩,⟨⟨(R u7 Z317 7),Z5388,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1387,Z7097,Z1387,Z1387⟩,(R u121 Z2541 121),Z3737⟩,⟨⟨Z644,(R (R Z5640 u96 96) u120 120),Z644,Z644⟩,⟨(R Z1735 u36 36),Z7613,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u119 Z2758 119),(R Z4167 u84 84)⟩,⟨⟨Z972,Z6374,Z972,Z972⟩,(R (R Z1945 u46 46) u54 54),(R (R Z3118 u108 108) u128 128),(R (R Z4906 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5170 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1195,Z6864,Z1195,Z1195⟩,Z2241,Z3547⟩,⟨⟨(R u65 Z421 65),(R Z5439 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1419 u12 12),Z7225,(R Z1419 u12 12),(R Z1419 u12 12)⟩,Z2599,Z3786⟩,⟨⟨Z811,(R Z5786 u120 120),Z811,Z811⟩,Z1763,(R u127 (R u119 Z2869 119) 127),Z4283⟩,⟨⟨Z988,Z6514,Z988,Z988⟩,Z1976,(R u64 (R u62 Z3277 62) 64),(R Z4975 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5238 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1270 121),(R Z6897 u108 108),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2339,Z3613⟩,⟨⟨(R u76 Z469 76),Z5504,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1498 u125 125),(R Z7497 u108 108),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u119 Z2652 119),Z3840⟩,⟨⟨Z877,(R Z5860 u120 120),Z877,Z877⟩,(R u100 Z1847 100),(R u121 Z2955 121),(R Z4431 u96 96)⟩,⟨⟨(R Z1070 u69 69),Z6715,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u119 (R u71 Z2022 71) 119),Z3359,(R Z5049 u78 78)⟩⟩,⟨⟨⟨Z267,(R Z5324 u120 120),Z267,Z267⟩,⟨Z1322,Z6969,Z1322,Z1322⟩,(R u112 Z2428 112),Z3677⟩,⟨⟨(R Z545 u79 79),(R Z5609 u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u1 Z1666 1),Z7568,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2690 u36 36),(R Z4059 u78 78)⟩,⟨⟨Z915,Z6022,Z915,Z915⟩,Z1879,(R u57 Z3033 57),Z4555⟩,⟨⟨Z1108,Z6750,Z1108,Z1108⟩,(R u121 Z2117 121),Z3428,(R Z5080 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5124 u84 84) u96 96) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1158 71),Z6813,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2196,Z3512⟩,⟨⟨(R u7 Z335 7),Z5406,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1393,(R Z7124 u108 108),Z1393,Z1393⟩,(R u121 Z2550 121),Z3750⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R (R Z5647 u96 96) u120 120),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R u100 Z1741 100),Z7691,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u126 Z2806 126),Z4191⟩,⟨⟨Z976,Z6410,Z976,Z976⟩,Z1952,(R u126 Z3204 126),(R (R Z4919 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5184 u84 84) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1207,Z6884,Z1207,Z1207⟩,(R (R Z2266 u12 12) u36 36),Z3566⟩,⟨⟨(R u65 Z428 65),Z5462,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1442 u84 84) u96 96),Z7308,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,Z2610,Z3803⟩,⟨⟨(R u65 Z840 65),(R Z5808 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1788 u36 36),Z2897,(R Z4303 u120 120)⟩,⟨⟨Z996,Z6546,Z996,Z996⟩,(R u7 Z1986 7),Z3319,(R (R Z4987 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5245 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1277 121),Z6919,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 (R u112 Z2377 112) 126),Z3635⟩,⟨⟨(R u76 Z481 76),(R (R Z5518 u96 96) u120 120),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 Z1544 126),Z7510,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2663,Z3859⟩,⟨⟨Z887,Z5954,Z887,Z887⟩,(R u100 Z1854 100),(R u121 Z2962 121),(R Z4450 u96 96)⟩,⟨⟨Z1076,Z6723,Z1076,Z1076⟩,Z2046,Z3382,(R Z5057 u84 84)⟩⟩,⟨⟨⟨Z292,(R Z5341 u96 96),Z292,Z292⟩,⟨Z1336,Z6982,Z1336,Z1336⟩,(R u127 (R u112 Z2435 112) 127),Z3696⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R Z5614 u96 96) u120 120),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u65 Z1692 65),Z7582,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u100 Z2706 100),(R Z4086 u78 78)⟩,⟨⟨Z938,Z6074,Z938,Z938⟩,Z1911,(R u121 Z3047 121),(R Z4579 u120 120)⟩,⟨⟨Z1116,Z6759,Z1116,Z1116⟩,(R u121 Z2125 121),Z3445,(R (R Z5085 u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5100 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1125,Z6794,Z1125,Z1125⟩,Z2151,Z3456⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z5347 u96 96),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1346,(R Z7018 u108 108),Z1346,Z1346⟩,(R u112 (R u80 Z2495 80) 112),Z3715⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R Z5622 u96 96) u120 120),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u65 Z1701 65),Z7590,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z4123 u84 84)⟩,⟨⟨Z958,Z6130,Z958,Z958⟩,(R Z1922 u69 69),(R u121 Z3058 121),(R Z4683 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5151 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1169 71),Z6832,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2233,Z3524⟩,⟨⟨(R u7 Z344 7),(R Z5415 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1399,(R Z7163 u108 108),Z1399,Z1399⟩,Z2576,Z3775⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5745,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u100 Z1751 100),Z7739,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R Z2821 u120 120),(R Z4243 u120 120)⟩,⟨⟨Z981,Z6442,Z981,Z981⟩,Z1960,(R u126 Z3209 126),(R (R Z4949 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5195 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 Z1239 57),Z6890,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2316 u46 46) u61 61),Z3585⟩,⟨⟨Z447,(R Z5485 u120 120),Z447,Z447⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7384 u108 108),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2635 u55 55),Z3823⟩,⟨⟨(R u65 Z851 65),(R Z5829 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u100 Z1793 100),(R u57 Z2945 57),(R Z4358 u120 120)⟩,⟨⟨Z1049,Z6622,Z1049,Z1049⟩,(R u71 Z2010 71),Z3326,(R (R Z5009 u78 78) u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z5300 u120 120),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6954,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u126 Z2391 126),Z3645⟩,⟨⟨(R Z515 u12 12),Z5579,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1579 u63 63),Z7517,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2671,Z3868⟩,⟨⟨Z908,Z5986,Z908,Z908⟩,(R (R u100 Z1865 100) u108 108),(R u126 (R u121 Z2997 121) 126),(R (R Z4459 u96 96) u120 120)⟩,⟨⟨(R Z1097 u30 30),Z6734,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u112 (R u100 Z2067 100) 112),Z3390,(R Z5067 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5116 u84 84) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1129,Z6800,Z1129,Z1129⟩,Z2171,Z3498⟩,⟨⟨(R u7 Z312 7),Z5371,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1363,Z7082,Z1363,Z1363⟩,(R u57 Z2518 57),Z3729⟩,⟨⟨Z615,(R Z5628 u96 96),Z615,Z615⟩,⟨Z1712,Z7594,Z1712,Z1712⟩,(R u119 Z2749 119),(R (R Z4139 u84 84) u96 96)⟩,⟨⟨(R Z968 u84 84),Z6194,(R Z968 u84 84),(R Z968 u84 84)⟩,Z1928,(R u64 Z3088 64),(R Z4722 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5162 u84 84) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z6837,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,(R Z2238 u108 108),Z3533⟩,⟨⟨(R u1 Z398 1),(R Z5434 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1407,Z7216,Z1407,Z1407⟩,(R (R Z2585 u54 54) u58 58),Z3782⟩,⟨⟨(R u7 Z722 7),(R Z5776 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,(R Z7844 u108 108),Z1756,Z1756⟩,(R u127 (R u119 Z2865 119) 127),Z4271⟩,⟨⟨Z985,Z6502,Z985,Z985⟩,Z1972,(R u127 (R u119 Z3257 119) 127),(R (R Z4966 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5219 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1250 57),Z6894,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2332,Z3595⟩,⟨⟨(R Z461 u12 12),(R Z5500 u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1495 u125 125),Z7493,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u119 Z2645 119),Z3835⟩,⟨⟨Z859,(R Z5854 u120 120),Z859,Z859⟩,(R u100 Z1799 100),(R u121 Z2949 121),Z4391⟩,⟨⟨Z1056,Z6666,Z1056,Z1056⟩,(R u71 Z2018 71),Z3353,(R Z5042 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5310 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6961,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R (R Z2425 u48 48) u63 63),Z3663⟩,⟨⟨(R u76 Z522 76),(R (R Z5605 u96 96) u120 120),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1600 u79 79) u96 96),Z7529,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,Z2679,(R (R Z4050 u78 78) u84 84)⟩,⟨⟨(R Z912 u84 84),Z6006,(R Z912 u84 84),(R Z912 u84 84)⟩,(R (R u100 Z1869 100) u108 108),(R u57 Z3021 57),Z4539⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z6742,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u57 Z2095 57),Z3424,(R (R Z5075 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5121 u84 84) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1141 7),Z6808,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2188 u108 108),Z3505⟩,⟨⟨(R u71 Z328 71),(R Z5394 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1389,Z7105,Z1389,Z1389⟩,(R u121 Z2542 121),Z3738⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),(R Z5641 u96 96),(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨(R Z1736 u36 36),Z7618,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u119 Z2761 119),(R (R Z4178 u84 84) u120 120)⟩,⟨⟨Z973,Z6382,Z973,Z973⟩,(R (R Z1948 u46 46) u54 54),(R (R Z3120 u108 108) u128 128),(R (R (R Z4908 u78 78) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5178 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1197,Z6869,Z1197,Z1197⟩,Z2245,Z3550⟩,⟨⟨(R u65 Z422 65),(R (R Z5440 u96 96) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u76 Z1423 76),Z7246,(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2602,Z3789⟩,⟨⟨(R u1 Z814 1),Z5794,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1765,(R (R u119 Z2874 119) u120 120),Z4291⟩,⟨⟨Z989,Z6526,Z989,Z989⟩,Z1977,(R u64 (R u62 Z3279 62) 64),(R Z4977 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5241 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1271 121),Z6898,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2342 u125 125),Z3620⟩,⟨⟨(R u76 Z470 76),(R Z5506 u120 120),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1499 u125 125),Z7499,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u119 Z2656 119),Z3841⟩,⟨⟨Z879,Z5864,Z879,Z879⟩,(R u100 Z1848 100),(R u121 Z2956 121),(R Z4439 u96 96)⟩,⟨⟨(R Z1072 u69 69),Z6717,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u119 (R u71 Z2023 71) 119),Z3373,(R (R Z5051 u78 78) u120 120)⟩⟩,⟨⟨⟨Z268,Z5325,Z268,Z268⟩,⟨Z1325,Z6971,Z1325,Z1325⟩,(R u127 (R u112 Z2430 112) 127),Z3679⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z5611 u96 96),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u1 Z1672 1),Z7573,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2694,(R Z4063 u78 78)⟩,⟨⟨(R Z916 u84 84),Z6030,(R Z916 u84 84),(R Z916 u84 84)⟩,Z1893,(R u57 Z3034 57),Z4559⟩,⟨⟨Z1109,Z6751,Z1109,Z1109⟩,(R u121 Z2119 121),Z3430,(R Z5082 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5125 u84 84) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1161 71),(R Z6814 u108 108),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2198,Z3515⟩,⟨⟨(R u7 Z337 7),(R Z5409 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1394,Z7126,Z1394,Z1394⟩,(R u121 Z2551 121),Z3754⟩,⟨⟨Z657,(R Z5648 u96 96),Z657,Z657⟩,⟨Z1743,Z7695,Z1743,Z1743⟩,(R u126 Z2807 126),(R Z4203 u96 96)⟩,⟨⟨Z977,Z6418,Z977,Z977⟩,Z1953,(R u126 Z3205 126),(R Z4935 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5185 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),Z6885,(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,(R (R (R Z2267 u12 12) u36 36) u48 48),Z3568⟩,⟨⟨(R u65 Z430 65),Z5471,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,Z7322,Z1447,Z1447⟩,Z2611,Z3805⟩,⟨⟨(R u65 Z843 65),Z5809,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1789 u36 36),(R u64 Z2898 64),Z4307⟩,⟨⟨Z1023,Z6550,Z1023,Z1023⟩,(R u7 Z1990 7),Z3321,(R (R (R Z4988 u78 78) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5268,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1279 121),Z6920,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u126 Z2380 126),Z3637⟩,⟨⟨(R u76 Z482 76),(R Z5519 u96 96),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1547 u78 78) u96 96),Z7512,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,Z2666,Z3861⟩,⟨⟨Z895,Z5958,Z895,Z895⟩,(R u100 Z1856 100),(R u121 Z2963 121),(R Z4451 u96 96)⟩,⟨⟨Z1077,Z6726,Z1077,Z1077⟩,(R (R Z2052 u36 36) u48 48),Z3384,(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R Z5342 u96 96),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨Z1337,Z6986,Z1337,Z1337⟩,(R u127 Z2439 127),Z3708⟩,⟨⟨(R u76 Z580 76),(R Z5615 u96 96),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1694 65),(R Z7584 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2714 u84 84) u120 120),(R Z4091 u78 78)⟩,⟨⟨Z940,Z6082,Z940,Z940⟩,Z1914,(R u121 Z3048 121),Z4614⟩,⟨⟨Z1119,Z6767,Z1119,Z1119⟩,(R u121 Z2126 121),Z3447,(R Z5086 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5102 u84 84) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1126,Z6795,Z1126,Z1126⟩,(R (R Z2157 u46 46) u58 58),Z3458⟩,⟨⟨(R u7 Z304 7),(R Z5348 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1347,(R Z7027 u108 108),Z1347,Z1347⟩,(R (R u112 (R Z2501 u108 108) 112) u128 128),Z3725⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5623 u96 96),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u65 Z1703 65),Z7591,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2744 u54 54) u61 61),(R Z4126 u84 84)⟩,⟨⟨(R Z964 u84 84),Z6138,(R Z964 u84 84),(R Z964 u84 84)⟩,(R Z1923 u69 69),(R u121 Z3059 121),(R Z4698 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5154 u84 84) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z6833,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,Z2235,Z3527⟩,⟨⟨Z387,(R Z5428 u120 120),Z387,Z387⟩,⟨Z1401,Z7202,Z1401,Z1401⟩,(R (R Z2581 u54 54) u58 58),Z3776⟩,⟨⟨(R u7 Z716 7),(R Z5750 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1752 100),Z7748,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u127 (R u119 Z2862 119) 127),Z4255⟩,⟨⟨Z982,Z6450,Z982,Z982⟩,Z1963,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z4950 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5205 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1242 57),Z6891,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2318 u46 46) u61 61),Z3589⟩,⟨⟨Z450,Z5486,Z450,Z450⟩,⟨Z1476,(R Z7388 u108 108),Z1476,Z1476⟩,Z2637,Z3827⟩,⟨⟨(R u65 Z853 65),Z5830,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u100 Z1794 100),(R u57 Z2946 57),(R Z4370 u96 96)⟩,⟨⟨Z1051,Z6634,Z1051,Z1051⟩,(R u71 Z2012 71),Z3341,(R Z5019 u78 78)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z5301,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6957,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2401,Z3647⟩,⟨⟨(R Z517 u12 12),Z5582,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u127 Z1592 127),(R Z7518 u108 108),(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2673,Z3875⟩,⟨⟨Z909,Z5990,Z909,Z909⟩,(R (R u100 Z1866 100) u108 108),(R u126 (R u121 Z2998 121) 126),(R Z4462 u96 96)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z6735,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2083,Z3413,(R (R Z5070 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5117 u84 84) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1132 7),(R Z6802 u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2183 u108 108),Z3500⟩,⟨⟨(R u7 Z315 7),Z5380,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1375,Z7084,Z1375,Z1375⟩,(R u121 Z2535 121),Z3732⟩,⟨⟨Z621,(R (R Z5629 u96 96) u120 120),Z621,Z621⟩,⟨Z1729,Z7595,Z1729,Z1729⟩,Z2755,(R Z4147 u84 84)⟩,⟨⟨Z969,Z6350,Z969,Z969⟩,Z1931,Z3091,(R Z4723 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5163 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1182,(R Z6844 u108 108),Z1182,Z1182⟩,(R Z2239 u108 108),Z3534⟩,⟨⟨(R u65 Z415 65),(R Z5435 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1409,Z7217,Z1409,Z1409⟩,(R (R Z2586 u54 54) u58 58),Z3783⟩,⟨⟨(R u7 Z723 7),Z5777,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1757,(R u127 (R u119 Z2866 119) 127),Z4275⟩,⟨⟨Z986,Z6506,Z986,Z986⟩,Z1973,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z4968 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5220,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1265 121),Z6895,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2334,Z3596⟩,⟨⟨(R Z462 u12 12),Z5501,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1496 u125 125),Z7494,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u119 Z2646 119),Z3837⟩,⟨⟨Z864,Z5855,Z864,Z864⟩,Z1817,(R u121 Z2951 121),(R Z4411 u120 120)⟩,⟨⟨Z1058,Z6682,Z1058,Z1058⟩,(R u119 (R u71 Z2019 71) 119),Z3355,(R (R Z5044 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5314 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1316,Z6966,Z1316,Z1316⟩,(R (R Z2426 u48 48) u63 63),Z3671⟩,⟨⟨(R u76 Z529 76),(R Z5606 u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1611,Z7531,Z1611,Z1611⟩,Z2681,(R (R Z4051 u78 78) u84 84)⟩,⟨⟨(R Z913 u84 84),Z6010,(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R u100 Z1870 100) u108 108),(R u57 Z3022 57),(R Z4543 u120 120)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z6744 u108 108),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u121 Z2112 121),Z3425,(R Z5077 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5122 u84 84) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1143 7),Z6811,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2189,Z3506⟩,⟨⟨(R u71 Z332 71),Z5395,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1390,Z7121,Z1390,Z1390⟩,(R u121 Z2547 121),Z3739⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),(R (R Z5644 u96 96) u120 120),(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨(R Z1738 u36 36),(R Z7623 u108 108),(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R Z2770 u125 125),(R (R Z4179 u84 84) u120 120)⟩,⟨⟨Z974,Z6394,Z974,Z974⟩,(R (R Z1949 u46 46) u54 54),(R Z3121 u108 108),(R (R Z4910 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5180 u84 84) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1200,(R Z6870 u108 108),Z1200,Z1200⟩,(R (R Z2263 u36 36) u48 48),Z3563⟩,⟨⟨(R u65 Z424 65),(R Z5441 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u76 Z1430 76),Z7255,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2607,Z3799⟩,⟨⟨(R u1 Z817 1),(R Z5804 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1779,(R u64 Z2895 64),Z4299⟩,⟨⟨Z990,Z6538,Z990,Z990⟩,(R u7 Z1981 7),Z3317,(R (R Z4982 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5242 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1274 121),Z6899,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2344 u125 125),Z3632⟩,⟨⟨Z476,(R Z5511 u96 96),Z476,Z476⟩,⟨(R u126 Z1533 126),Z7506,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u119 Z2657 119),Z3854⟩,⟨⟨Z882,(R Z5866 u120 120),Z882,Z882⟩,(R u100 Z1850 100),(R u121 Z2957 121),(R Z4446 u96 96)⟩,⟨⟨(R Z1073 u69 69),Z6719,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2030,Z3375,(R Z5052 u78 78)⟩⟩,⟨⟨⟨Z269,(R Z5327 u96 96),Z269,Z269⟩,⟨Z1328,Z6976,Z1328,Z1328⟩,(R u112 Z2432 112),Z3690⟩,⟨⟨(R u76 Z574 76),(R Z5612 u96 96),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u1 Z1675 1),Z7578,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u100 Z2695 100),(R Z4067 u78 78)⟩,⟨⟨Z917,Z6050,Z917,Z917⟩,Z1905,(R u127 (R u121 Z3045 121) 127),Z4575⟩,⟨⟨Z1114,Z6753,Z1114,Z1114⟩,(R u121 Z2121 121),Z3441,(R Z5083 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5145 u84 84) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1163 71),Z6816,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2200,Z3517⟩,⟨⟨(R u7 Z338 7),Z5410,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1395,Z7131,Z1395,Z1395⟩,Z2556,Z3756⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z5650 u96 96) u120 120),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1746,Z7718,Z1746,Z1746⟩,(R u126 Z2815 126),Z4211⟩,⟨⟨Z978,Z6422,Z978,Z978⟩,Z1954,(R u126 Z3206 126),(R (R Z4939 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5187 u84 84) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120),Z6887,(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120)⟩,(R (R (R Z2268 u12 12) u36 36) u48 48),Z3569⟩,⟨⟨(R u65 Z431 65),Z5476,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1458,Z7327,Z1458,Z1458⟩,Z2612,Z3806⟩,⟨⟨(R u65 Z845 65),(R Z5814 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1790 u36 36),(R (R Z2901 u54 54) u55 55),(R Z4318 u96 96)⟩,⟨⟨Z1032,(R Z6554 u108 108),Z1032,Z1032⟩,(R u7 Z1992 7),Z3322,(R (R Z4989 u78 78) u96 96)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5274 u120 120),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u121 Z1280 121),(R Z6928 u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u126 Z2382 126),Z3641⟩,⟨⟨Z486,Z5540,Z486,Z486⟩,⟨Z1553,Z7514,Z1553,Z1553⟩,Z2667,Z3862⟩,⟨⟨Z897,Z5962,Z897,Z897⟩,(R u100 Z1857 100),(R (R u121 Z2964 121) u125 125),(R Z4455 u96 96)⟩,⟨⟨Z1079,(R Z6727 u108 108),Z1079,Z1079⟩,(R (R Z2055 u36 36) u48 48),Z3385,(R (R Z5060 u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R Z5343 u96 96),(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨Z1338,Z6987,Z1338,Z1338⟩,(R u127 Z2444 127),Z3710⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5617 u96 96),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u65 Z1695 65),Z7586,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2719,(R Z4107 u78 78)⟩,⟨⟨Z941,Z6094,Z941,Z941⟩,(R Z1919 u69 69),(R u127 (R u121 Z3055 121) 127),(R Z4639 u120 120)⟩,⟨⟨Z1121,Z6773,Z1121,Z1121⟩,(R u121 Z2128 121),Z3451,(R (R Z5089 u84 84) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19498 ok19498)
