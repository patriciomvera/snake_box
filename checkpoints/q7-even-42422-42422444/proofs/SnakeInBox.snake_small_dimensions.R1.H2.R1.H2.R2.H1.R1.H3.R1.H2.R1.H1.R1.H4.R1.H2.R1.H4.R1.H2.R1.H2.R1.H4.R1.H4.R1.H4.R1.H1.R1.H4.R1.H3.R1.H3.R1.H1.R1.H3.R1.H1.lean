import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s37468 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244363) (lf 7674521151578461880332) (lf 155653)) (node (lf 15637815463) (lf 963856089681149980) (lf 8560226089090658467876) (lf 15637815463)) (node (lf 8412670172896167502018) (lf 9150539933640156676168) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 1103490771363348516) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980976582794) (lf 3187075) (lf 6789095454835348815892) (lf 7527046286980976582794)) (node (lf 7583834161) (lf 1026915281496997932) (lf 8191237175415384080440) (lf 7583834161)) (node (lf 44535388872717) (lf 1035944470044786772) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726093) (lf 1130517868027969592) (lf 15906726093) (lf 15906726093))) (node (node (lf 1319061) (lf 900825487650652224) (lf 6272631657866327261206) (lf 1319061)) (node (lf 9076653869361651826838) (lf 1053941277307781172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295802005) (lf 1117019159479058534) (lf 14295802005) (lf 14295802005)) (node (lf 8523800663) (lf 693636807732150280) (lf 8523800663) (lf 8523800663))) (node (node (lf 15100813471) (lf 119856096591962) (lf 7305766421785276301338) (lf 15100813471)) (node (lf 69823350956087) (lf 900822188511789114) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832803997) (lf 1130496974890811412) (lf 14832803997) (lf 14832803997)) (node (lf 3326221) (lf 1071950177184858120) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204363) (lf 3408215) (lf 8191075021639542636556) (lf 1204363)) (node (lf 3959775267) (lf 1053928082228723740) (lf 8191210143922015158310) (lf 3959775267)) (node (lf 963880284776317062) (lf 8634103157169387765832) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 135805726941383) (lf 1130512369261789222) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1543675923) (lf 1116978478555529244) (lf 8560009907512451268628) (lf 1543675923)) (node (lf 12148170915) (lf 8264961099116549947444) (lf 8781695115361749106744) (lf 12148170915)) (node (lf 130306155323533) (lf 9150593984532266614870) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040935654) (lf 1130534361105285182) (lf 16040935654) (lf 16040935654))) (node (node (lf 8043492070650799079562) (lf 1008916276754251848) (lf 7231952421693516349462) (lf 8043492070650799079562)) (node (lf 136902151184567) (lf 8486367065097252634678) (lf 136902151184567) (lf 136902151184567)) (node (lf 14430036119) (lf 137999446966280) (lf 14430036119) (lf 14430036119)) (node (lf 16712016057) (lf 792718200033984520) (lf 16712016057) (lf 16712016057))) (node (node (lf 2886000675) (lf 1117018061242564708) (lf 8560027928508030550048) (lf 2886000675)) (node (lf 35737953509409) (lf 8634085135074296856634) (lf 35737953509409) (lf 35737953509409)) (node (lf 1008928926708973726) (lf 1103478675795738646) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3375389) (lf 1071957873766367240) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3424613) (lf 7305676342096147333132) (lf 4630683653)) (node (lf 1351106279510458380) (lf 819749698637578284) (lf 7010555475006696325162) (lf 1351106279510458380)) (node (lf 12101532530700077023300) (lf 9150548943038434689100) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 66527500755017) (lf 1130511270018580522) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 29139004465157) (lf 1035926879670681652) (lf 7305703368091958116372) (lf 29139004465157)) (node (lf 99517816152213) (lf 864790092018352180) (lf 8781560015069509140550) (lf 99517816152213)) (node (lf 1513271053890756684) (lf 1008926171754922074) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 974931) (lf 1130534363252768862) (lf 974931) (lf 974931))) (node (node (lf 103914386186381) (lf 1026932874555457612) (lf 8191291199919214952470) (lf 103914386186381)) (node (lf 1414164371814629418) (lf 9150539923744552026166) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16711852233) (lf 134704133701640) (lf 16711852233) (lf 16711852233)) (node (lf 14093884494345342271550) (lf 891800691847462920) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 55528894275589) (lf 136348502573176) (lf 7231952427191074488352) (lf 55528894275589)) (node (lf 1597507) (lf 900825486107148352) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 1103478676064174106) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 1044943972181000200) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1155211) (lf 3285391) (lf 7674728317161321299980) (lf 1155211)) (node (lf 8707709976289488486564) (lf 8265105209906579554348) (lf 7674674293757002055728) (lf 8707709976289488486564)) (node (lf 1486237360156401730) (lf 8265105231896812109908) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 1925227) (lf 1130512369932877872) (lf 1925227) (lf 1925227))) (node (node (lf 47832446984211) (lf 100064618741814) (lf 8191246162823429537812) (lf 47832446984211)) (node (lf 105015777091763) (lf 9150566944242804670516) (lf 105015777091763) (lf 105015777091763)) (node (lf 5839151123) (lf 1117015860944175200) (lf 5839151123) (lf 5839151123)) (node (lf 2056403) (lf 999876089398525960) (lf 2056403) (lf 2056403))) (node (node (lf 10671579287) (lf 1008923973335646294) (lf 7305658335394219212826) (lf 10671579287)) (node (lf 12953559227) (lf 1026920779055136822) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066907) (lf 1103475376589717516) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260675) (lf 882796790993436680) (lf 3260675) (lf 3260675))) (node (node (lf 125906229436549) (lf 819740901605031964) (lf 8781695102167609573408) (lf 125906229436549)) (node (lf 46734143692867) (lf 9150611986836148224064) (lf 46734143692867) (lf 46734143692867)) (node (lf 1876069) (lf 1103489671583268896) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 6272559594774731063308) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548883) (lf 3457357) (lf 6125012663782550487052) (lf 548883)) (node (lf 15637880997) (lf 8486511165991677591580) (lf 8781415882289246978086) (lf 15637880997)) (node (lf 8412670172895966150788) (lf 963880278936961096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808136231) (lf 1103512761596231716) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302673) (lf 3383707) (lf 7674539170375017906196) (lf 1302673)) (node (lf 11879686289) (lf 1035922480751755308) (lf 7674737348549831868472) (lf 11879686289)) (node (lf 114912724082885) (lf 9150639019429028773972) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906480301) (lf 1130531062167699512) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269787) (lf 1008911878707740736) (lf 8781388851895389683734) (lf 1269787)) (node (lf 66524279136309) (lf 8043618185729653817398) (lf 66524279136309) (lf 66524279136309)) (node (lf 47834326425623) (lf 128651317084266) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 792716001010696200) (lf 7986667575) (lf 7986667575))) (node (node (lf 15100813469) (lf 1053965467436007520) (lf 8560172040397571784730) (lf 15100813469)) (node (lf 106115691405495) (lf 954865384040333370) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690034775) (lf 1103489670777962516) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277077) (lf 891809487940616200) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3440987) (lf 6789140486433576091660) (lf 1597587)) (node (lf 1053944578930204834) (lf 85770363600924) (lf 7453376409769309945894) (lf 1053944578930204834)) (node (lf 1035945575395639430) (lf 8634112164368642523208) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266394310) (lf 1130517866820010022) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5570224147) (lf 954857688331354156) (lf 7305649324896429572116) (lf 5570224147)) (node (lf 12282388627) (lf 9150404814656219037748) (lf 7453376426261984362564) (lf 12282388627)) (node (lf 8117504253868195217548) (lf 1026938371241181270) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040935654) (lf 1103512763743715396) (lf 16040935654) (lf 16040935654))) (node (node (lf 1286173) (lf 1035937874518523976) (lf 8191183113528157863958) (lf 1286173)) (node (lf 12953526453) (lf 864791192469504054) (lf 12953526453) (lf 12953526453)) (node (lf 15101255893) (lf 137999849668616) (lf 15101255893) (lf 15101255893)) (node (lf 2056379) (lf 891797393312530440) (lf 2056379) (lf 2056379))) (node (node (lf 12013838499) (lf 126452897808486) (lf 7231871362397781671968) (lf 12013838499)) (node (lf 106115691421857) (lf 8634103149472806371386) (lf 106115691421857) (lf 106115691421857)) (node (lf 1843297) (lf 1103489670912180246) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 936853181466918920) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221601413) (lf 3359079) (lf 7674638245168773726220) (lf 13221601413)) (node (lf 97318390292621) (lf 8633941012189639344172) (lf 7674674290458467172394) (lf 97318390292621)) (node (lf 14027399367) (lf 1008918474234003532) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642313) (lf 1103496269324222506) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10182836931262867980292) (lf 98965375664180) (lf 7010591491709087449108) (lf 10182836931262867980292)) (node (lf 9002839869819446395028) (lf 8486403092794760036404) (lf 8781650087062056714310) (lf 9002839869819446395028)) (node (lf 123709085556881) (lf 119855224062042) (lf 123709085556881) (lf 123709085556881)) (node (lf 679987) (lf 693631310173929480) (lf 679987) (lf 679987))) (node (node (lf 103914386137229) (lf 1117004867103031372) (lf 6789122479731647971354) (lf 103914386137229)) (node (lf 105016045559979) (lf 963870384271835190) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843401) (lf 138004279394312) (lf 1843401) (lf 1843401)) (node (lf 1040449) (lf 1071944679626637320) (lf 1040449) (lf 1040449))) (node (node (lf 10773348927599370608644) (lf 7084324429206577840156) (lf 8781478929385495396384) (lf 10773348927599370608644)) (node (lf 13356277955) (lf 954868681635692608) (lf 13356277955) (lf 13356277955)) (node (lf 6913024035) (lf 1103490770692259866) (lf 6913024035) (lf 6913024035)) (node (lf 3506485) (lf 1044946171204288520) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1155085) (lf 3359091) (lf 8560181039900245147660) (lf 1155085)) (node (lf 8707709976289488437388) (lf 963864886713696300) (lf 7674728336952530599984) (lf 8707709976289488437388)) (node (lf 120410282221763) (lf 981901274516242516) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545429098538) (lf 1130525564072607792) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 152837888065559) (lf 100064618856502) (lf 8560226080294565445652) (lf 152837888065559)) (node (lf 101717107859607) (lf 9150593965840568942644) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698602707) (lf 1035953266137808996) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 720657306387382280) (lf 1728691) (lf 1728691))) (node (node (lf 14966579351) (lf 1035945571099918422) (lf 6789167515727921758234) (lf 14966579351)) (node (lf 12953559221) (lf 1053942375879884854) (lf 12953559221) (lf 12953559221)) (node (lf 9224371956933029675162) (lf 1103483073171226636) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3482023) (lf 999890383049900040) (lf 3482023) (lf 3482023))) (node (node (lf 56628540137507) (lf 8043645193033766928412) (lf 8191102056431446442020) (lf 56628540137507)) (node (lf 55531042086981) (lf 1053947873438023744) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727339044) (lf 1130534359092019232) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3547567) (lf 7231790286609372577804) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 7305604284502109274124) (lf 1138821)) (node (lf 127555161342116) (lf 8486529180390187106332) (lf 7010591501604692099110) (lf 127555161342116)) (node (lf 56630687899719) (lf 981894678385999944) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608643271) (lf 1130500274633703462) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10805715085) (lf 900805696441352220) (lf 6051252713483388846100) (lf 10805715085)) (node (lf 1466419) (lf 1116987273641852972) (lf 7674755362948341383224) (lf 1466419)) (node (lf 130305886871749) (lf 8265123247394833252438) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574827) (lf 1130511271360757822) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1270046982634954770) (lf 1116998269764829248) (lf 7674593214670058078230) (lf 1270046982634954770)) (node (lf 11511308769138242404404) (lf 9150422830154240180278) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 12618104422856248672278) (lf 137998104625160) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781975) (lf 891795194289242120) (lf 16577781975) (lf 16577781975))) (node (node (lf 12953329809) (lf 1117015862219309152) (lf 8560226083593100328986) (lf 12953329809)) (node (lf 105565935583414) (lf 9150548933142830039098) (lf 105565935583414) (lf 105565935583414)) (node (lf 1576312652513886294) (lf 1130531059751780372) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3277079) (lf 1071953475719790600) (lf 3277079) (lf 3277079)))) (node (node (node (lf 872488965) (lf 3244383) (lf 6789149493632830849036) (lf 872488965)) (node (lf 1053944578863022218) (lf 9150395803058917769260) (lf 7674755353052736733222) (lf 1053944578863022218)) (node (lf 40136939708425) (lf 1053952271484534856) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 1103512761730449446) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161191059) (lf 1026915282369413164) (lf 6789149498030877360148) (lf 14161191059)) (node (lf 1482805) (lf 837768494254080052) (lf 7674755369545411149892) (lf 1482805)) (node (lf 8707854109071898083468) (lf 1053959968065929302) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584210993) (lf 1103512763877933126) (lf 7584210993) (lf 7584210993))) (node (node (lf 18143888187405) (lf 1117002668079775816) (lf 8191210135125922136086) (lf 18143888187405)) (node (lf 16711622837) (lf 8265042165009354391606) (lf 16711622837) (lf 16711622837)) (node (lf 16711950551) (lf 134702522892296) (lf 16711950551) (lf 16711950551)) (node (lf 2007277) (lf 1044919782924828680) (lf 2007277) (lf 2007277))) (node (node (lf 12013887651) (lf 126452897923174) (lf 8560036935707285307424) (lf 12013887651)) (node (lf 106115557171377) (lf 1053944574903140410) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321425) (lf 1130525562327777302) (lf 15101321425) (lf 15101321425)) (node (lf 3162407) (lf 909834881834975240) (lf 3162407) (lf 3162407)))) (node (node (node (lf 882795696851353733) (lf 3178857) (lf 7305739392490930634764) (lf 882795696851353733)) (node (lf 130303739125901) (lf 8265042159511796252716) (lf 8781505956480817807402) (lf 130303739125901)) (node (lf 128107132035269) (lf 1026932872743518284) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608659657) (lf 1130531061228175402) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 12147925139) (lf 954863185621057590) (lf 8781478922788425629716) (lf 12147925139)) (node (lf 31339772796967) (lf 954862084565925940) (lf 8560289163674697580624) (lf 31339772796967)) (node (lf 114912656949392) (lf 1026943867859796064) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007267) (lf 765688905285599240) (lf 2007267) (lf 2007267))) (node (node (lf 8117414157133615939732) (lf 1026937272333533268) (lf 7674566195271317061658) (lf 8117414157133615939732)) (node (lf 105015911276699) (lf 8412724203990356328502) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 1130484879725854732) (lf 1794139) (lf 1794139)) (node (lf 925793) (lf 882795691481792520) (lf 925793) (lf 925793))) (node (node (lf 125906229436579) (lf 8633850931400998748188) (lf 7674728328156437577760) (lf 125906229436579)) (node (lf 13624729795) (lf 9150548936441364922432) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 1130531060154433562) (lf 15369789635) (lf 15369789635)) (node (lf 3211577) (lf 1071971067906097160) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1207006484530044932) (lf 3506547) (lf 6124994653782087483412) (lf 1207006484530044932)) (node (lf 909361) (lf 8486511174787770613804) (lf 7453340390867895566392) (lf 909361)) (node (lf 981896882577490058) (lf 8634085149367948017748) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131407411765419) (lf 1130534360165761072) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 118209782210711) (lf 981886982677020730) (lf 7305604289999667413014) (lf 118209782210711)) (node (lf 105015642742935) (lf 1026919678603984948) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 9150639028225121796196) (lf 1744981) (lf 1744981)) (node (lf 2007253) (lf 828743699054886920) (lf 2007253) (lf 2007253))) (node (node (lf 53330676293661) (lf 1117010364661170262) (lf 8781415875692177211418) (lf 53330676293661)) (node (lf 12685058205) (lf 100064014762038) (lf 12685058205) (lf 12685058205)) (node (lf 15101305051) (lf 1103490769752735756) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 828755793682972680) (lf 3227913) (lf 3227913))) (node (node (lf 15503515811) (lf 7896107269240841109532) (lf 7305739405685070168100) (lf 15503515811)) (node (lf 125907571876035) (lf 105561572900928) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108474425541) (lf 1130496975964553252) (lf 128108474425541) (lf 128108474425541)) (node (lf 3227975) (lf 8191020978444014092300) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 7010483400919983849484) (lf 1138823)) (node (lf 1400875) (lf 8634112140179386712092) (lf 7674674288259443916838) (lf 1400875)) (node (lf 1468229559387750471) (lf 1008916275210747976) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 135805324288199) (lf 1130507971215212582) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14027071633) (lf 1008892087498440732) (lf 7231844334202947633172) (lf 14027071633)) (node (lf 3959873587) (lf 7527091336166825705524) (lf 8560226100085774745656) (lf 3959873587)) (node (lf 121510062301381) (lf 981902374967394390) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523751535) (lf 1130517868430622782) (lf 8523751535) (lf 8523751535))) (node (node (lf 120407060603027) (lf 918844284206678088) (lf 7231916392896497319958) (lf 120407060603027)) (node (lf 12416639157) (lf 7822284278442500816950) (lf 12416639157) (lf 12416639157)) (node (lf 14967038151) (lf 137998775795720) (lf 14967038151) (lf 14967038151)) (node (lf 2039929) (lf 1044917583901540360) (lf 2039929) (lf 2039929))) (node (node (lf 1335331) (lf 1035953267949748324) (lf 7010501426313609642016) (lf 1335331)) (node (lf 1581121) (lf 981886980865081402) (lf 1581121) (lf 1581121)) (node (lf 123710025195735) (lf 1103472078725873686) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195163) (lf 909828284765110280) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 8191102043237306908684) (lf 1409392645)) (node (lf 24741897609229) (lf 8412535047308448284716) (lf 8560226090190170095654) (lf 24741897609229)) (node (lf 57729796874309) (lf 109959619412040) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755045) (lf 1103483075184492586) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013756563) (lf 1116987274916986924) (lf 8560036929110215540756) (lf 12013756563)) (node (lf 1387139475112869908) (lf 8043645206227906461748) (lf 8560289157077627813956) (lf 1387139475112869908)) (node (lf 62128917192781) (lf 1117010363788755030) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 1103509466014089296) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 103914654638235) (lf 963882479503720524) (lf 7674737329858134196246) (lf 103914654638235)) (node (lf 16711688377) (lf 918834387998048310) (lf 16711688377) (lf 16711688377)) (node (lf 2040023) (lf 134703462531080) (lf 2040023) (lf 2040023)) (node (lf 1941693) (lf 765699900402040840) (lf 1941693) (lf 1941693))) (node (node (lf 29140078338083) (lf 136348502524016) (lf 7305703374689027883040) (lf 29140078338083)) (node (lf 869299194305118368) (lf 102263038017594) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15101304993) (lf 1103473178505953306) (lf 15101304993) (lf 15101304993)) (node (lf 3440941) (lf 1071964470836232200) (lf 3440941) (lf 3440941)))) (node (node (node (lf 17716813828) (lf 3359083) (lf 8560117989505461846028) (lf 17716813828)) (node (lf 130304007577741) (lf 8265096202707324796972) (lf 8560181056392919564330) (lf 130304007577741)) (node (lf 1663051) (lf 9150639015030982262860) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 1103486374122078256) (lf 16712016101) (lf 16712016101))) (node (node (lf 12147925125) (lf 1008906381418037302) (lf 7674728321559367811092) (lf 12147925125)) (node (lf 30239992635415) (lf 963869283820683316) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839167571) (lf 1035951068054077536) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 882782497342062600) (lf 2023651) (lf 2023651))) (node (node (lf 10805829787) (lf 116557561593940) (lf 8560027925209495666714) (lf 10805829787)) (node (lf 9224227824150620029082) (lf 1008906380545622070) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1558295504352788506) (lf 1103472078054785036) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3187075) (lf 765703198936973320) (lf 3187075) (lf 3187075))) (node (node (lf 15369412773) (lf 8486313007608072929308) (lf 8560181050895361425440) (lf 15369412773)) (node (lf 15235375299) (lf 9150593972437638709312) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 1130494776672829472) (lf 15504007331) (lf 15504007331)) (node (lf 3326265) (lf 5682263784414951669772) (lf 3326265) (lf 3326265)))) (node (node (node (lf 112711552966797) (lf 3408249) (lf 7674521155976508391444) (lf 112711552966797)) (node (lf 516135) (lf 1008900882987483180) (lf 8781505964177399201848) (lf 516135)) (node (lf 1679437) (lf 8486529211176512684116) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 1130512370469748792) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1237141) (lf 1053944576715079738) (lf 7231844335302459260950) (lf 1237141)) (node (lf 7010591510958326464662) (lf 1035926877858742324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1531270608053633044) (lf 1117018060370149476) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147495) (lf 936830091722391560) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805829789) (lf 1035947770123173978) (lf 7674674281662374150170) (lf 10805829789)) (node (lf 35738356244535) (lf 864793390553235514) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 1130488178797658132) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 909820588183601160) (lf 3178765) (lf 3178765))) (node (node (lf 11879637157) (lf 918820094346887196) (lf 7305793448880598712356) (lf 11879637157)) (node (lf 125908377215173) (lf 918844282663174216) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041039229092) (lf 1130504672546062372) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457353) (lf 6124994649384040972300) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 286725) (lf 3260747) (lf 8191029985643268849676) (lf 286725)) (node (lf 15637880999) (lf 9150548916650155622428) (lf 6789167522324991524902) (lf 15637880999)) (node (lf 7822338331541218279556) (lf 954873080621727816) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029942616135) (lf 1103496268921569316) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7527046286980775231620) (lf 3219847) (lf 7010456383720266088468) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 8634112148975479734316) (lf 8560172056890246201400) (lf 62126769446957)) (node (lf 1495239061920104516) (lf 9150621005030519259220) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906726061) (lf 1103503966845255736) (lf 15906726061) (lf 15906726061))) (node (node (lf 1515669) (lf 900825487919087680) (lf 7453223278585886048278) (lf 1515669)) (node (lf 9076653868811560468630) (lf 1116991671688364084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 126452293828710) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800631) (lf 720658405899026440) (lf 8523800631) (lf 8523800631))) (node (node (lf 123708011454623) (lf 1026943869403299936) (lf 8781505947684724785178) (lf 123708011454623)) (node (lf 4228341815) (lf 8265060181606887161914) (lf 4228341815) (lf 4228341815)) (node (lf 14832738461) (lf 1103478675661520916) (lf 14832738461) (lf 14832738461)) (node (lf 3178773) (lf 828759092217905160) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3490135) (lf 8560009903114404757516) (lf 1335435)) (node (lf 7181131819) (lf 9150638988642703196188) (lf 7305793449980110340134) (lf 7181131819)) (node (lf 1035937878814244998) (lf 1026930673720262728) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805726941351) (lf 1103492970520854566) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1812111379) (lf 1116978478823964700) (lf 8781370836397368541204) (lf 1812111379)) (node (lf 12148170899) (lf 8486322028001467220020) (lf 7674737351848366751806) (lf 12148170899)) (node (lf 121509793800333) (lf 1008923972731666518) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040935654) (lf 1103490773510832196) (lf 16040935654) (lf 16040935654))) (node (node (lf 8043618172539944263818) (lf 1008916277022687304) (lf 7305739397988488773654) (lf 8043618172539944263818)) (node (lf 1515703) (lf 8633941017687197483062) (lf 1515703) (lf 1515703)) (node (lf 122609976533143) (lf 134701180551176) (lf 122609976533143) (lf 122609976533143)) (node (lf 1121531563521933496) (lf 828746997589819400) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6644097059) (lf 125353654730852) (lf 6272640670563140157472) (lf 6644097059)) (node (lf 4362477601) (lf 1008908578629353530) (lf 4362477601) (lf 4362477601)) (node (lf 123160269373598) (lf 1130500273559961622) (lf 123160269373598) (lf 123160269373598)) (node (lf 3178785) (lf 882809985133166600) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630814725) (lf 3457381) (lf 6789194529629104635916) (lf 4630814725)) (node (lf 1351106279510409228) (lf 8043618180232095678508) (lf 7305703380186586021930) (lf 1351106279510409228)) (node (lf 114912455614661) (lf 963882478899740748) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642341) (lf 1103490771766001706) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 46731190509573) (lf 98965375549492) (lf 7453277320681902964756) (lf 46731190509573)) (node (lf 103915996881045) (lf 9150449850652492824628) (lf 8191291226307494019142) (lf 103915996881045)) (node (lf 1513271053890756680) (lf 9150612001129799385178) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 974899) (lf 1103512766159634536) (lf 974899) (lf 974899))) (node (node (lf 88521223348365) (lf 1035940073541779532) (lf 8560226081394077073430) (lf 88521223348365)) (node (lf 1414164371814629402) (lf 8265105215404137693238) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1745097) (lf 134705073340424) (lf 1745097) (lf 1745097)) (node (lf 1040505) (lf 909815090625380360) (lf 1040505) (lf 1040505))) (node (node (lf 10773132750418740527108) (lf 136348771008632) (lf 7305739403486046912544) (lf 10773132750418740527108)) (node (lf 4765294659) (lf 9150485886046581620800) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 1130500273828397082) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 1071965570347876360) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1269899) (lf 3408241) (lf 8560172032700990390284) (lf 1269899)) (node (lf 8707655931444491223180) (lf 8634040091381441675308) (lf 8191183127821809025072) (lf 8707655931444491223180)) (node (lf 1486246156249423938) (lf 963886876006727764) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 61030076801099) (lf 1103492971191943216) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 152835740327954) (lf 100064887177270) (lf 8560181044298291658772) (lf 152835740327954)) (node (lf 105015777091751) (lf 8486511179185817124916) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698586323) (lf 123153758945376) (lf 14698586323) (lf 14698586323)) (node (lf 2056371) (lf 1044912086343319560) (lf 2056371) (lf 2056371))) (node (node (lf 12819095707) (lf 1008923973604081750) (lf 7674593216869081333786) (lf 12819095707)) (node (lf 12685107381) (lf 1035927977370370102) (lf 12685107381) (lf 12685107381)) (node (lf 122610245001371) (lf 1130496974353940492) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293443) (lf 891803990382395400) (lf 3293443) (lf 3293443))) (node (node (lf 8412526040113556504708) (lf 9150404801462079504412) (lf 6789149506826970382372) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 8634112159970596012096) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139264581) (lf 1103490771094913056) (lf 57731139264581) (lf 57731139264581)) (node (lf 3506491) (lf 6493920523659648335884) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548899) (lf 3178833) (lf 6789095450437302304780) (lf 548899)) (node (lf 15637881009) (lf 1008892085954936860) (lf 6789194543922755797030) (lf 15637881009)) (node (lf 8412670172896167501956) (lf 9150548940839411433544) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108203214782563847118798918) (lf 1130534359360454692) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1302667) (lf 3441023) (lf 8191048004439824875540) (lf 1302667)) (node (lf 106114751766673) (lf 1053936878321745964) (lf 8191246182614638837816) (lf 106114751766673)) (node (lf 130306155323595) (lf 1117009263874408532) (lf 130306155323595) (lf 130306155323595)) (node (lf 1067481769849749676) (lf 1103512762938409016) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 50029725442067) (lf 1035933476740448320) (lf 6789149499130388987926) (lf 50029725442067)) (node (lf 66524816023607) (lf 8264979114614571089974) (lf 66524816023607) (lf 66524816023607)) (node (lf 52232641372183) (lf 1117021358905032810) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 828744798566531080) (lf 16712130791) (lf 16712130791))) (node (node (lf 106113677893777) (lf 123154362925152) (lf 7453376403172240179226) (lf 106113677893777)) (node (lf 106115691405471) (lf 8265105217603160948794) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825498701915) (lf 1103490770289606676) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162391) (lf 909823886718533640) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597603) (lf 3473755) (lf 7231862344203410636812) (lf 1597603)) (node (lf 1053936882281627786) (lf 1116978477951549468) (lf 7674737338654227218470) (lf 1053936882281627786)) (node (lf 1646665) (lf 1035937872975020104) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 1103503965637296166) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10134659219) (lf 963864887586111532) (lf 7674584206371291693076) (lf 10134659219)) (node (lf 12550824099) (lf 819754096684089396) (lf 7674737355146901635140) (lf 12550824099)) (node (lf 8707800064226900869260) (lf 1035945569556414550) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211049) (lf 1130514570432561222) (lf 7584211049) (lf 7584211049))) (node (node (lf 18143888236565) (lf 1035937874786959432) (lf 8560117995003019984918) (lf 18143888236565)) (node (lf 12953526453) (lf 7822320307239519846454) (lf 12953526453) (lf 12953526453)) (node (lf 16711868629) (lf 134701583253512) (lf 16711868629) (lf 16711868629)) (node (lf 2056429) (lf 909811792090447880) (lf 2056429) (lf 2056429))) (node (node (lf 15235063971) (lf 126453166243942) (lf 7305658338692754096160) (lf 15235063971)) (node (lf 106115691389105) (lf 8634112156672061128762) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332689952801) (lf 1103490770423824406) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326241) (lf 999903577189629960) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11074183301) (lf 3408231) (lf 8191147079233580695564) (lf 11074183301)) (node (lf 103915460059301) (lf 864785693971841068) (lf 8191183124523274141738) (lf 103915460059301)) (node (lf 128107132035271) (lf 9150593979034708475980) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282160193960349040712) (lf 1130517867088445482) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10182981046450943836164) (lf 837769595577647158) (lf 7231952420594004721684) (lf 10182981046450943836164)) (node (lf 9002857884217955877012) (lf 9150485879449511854132) (lf 8781695123058330501190) (lf 9002857884217955877012)) (node (lf 123709085524113) (lf 1117012562812010586) (lf 123709085524113) (lf 123709085524113)) (node (lf 1666396739890462770) (lf 720652908340805640) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 121506572181645) (lf 112159515197516) (lf 7010483408616565243930) (lf 121506572181645)) (node (lf 105016045559963) (lf 8634058111277509328950) (lf 105016045559963) (lf 105016045559963)) (node (lf 2040033) (lf 134706147213320) (lf 2040033) (lf 2040033)) (node (lf 991345) (lf 792723697592205320) (lf 991345) (lf 991345))) (node (node (lf 11611185315) (lf 7895981168451274506268) (lf 7305766425083811184672) (lf 11611185315)) (node (lf 13624713411) (lf 9150539929242110165056) (lf 13624713411) (lf 13624713411)) (node (lf 106993846205060452603936802) (lf 1130512368456482842) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3522869) (lf 1071967769371164680) (lf 3522869) (lf 3522869)))) (node (node (node (lf 42334217805837) (lf 3391859) (lf 8191291194421656813580) (lf 42334217805837)) (node (lf 401451) (lf 8634058105779951190060) (lf 8191237171017337569328) (lf 401451)) (node (lf 129206375243971) (lf 9150566961834990714964) (lf 129206375243971) (lf 129206375243971)) (node (lf 1630361895557480490) (lf 1103509463866605616) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12282159251) (lf 100064887291958) (lf 8560289130689348747284) (lf 12282159251)) (node (lf 105015642841255) (lf 1008905281033994292) (lf 105015642841255) (lf 105015642841255)) (node (lf 14430134419) (lf 9150621013826612281444) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 747678904554258440) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14966841503) (lf 117656804786262) (lf 7010528444612839030810) (lf 14966841503)) (node (lf 12953559213) (lf 9150639002936354357302) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956933029609626) (lf 1103486371706159116) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3514795) (lf 1044926379994693640) (lf 3514795) (lf 3514795))) (node (node (lf 6912663591) (lf 864776897878818844) (lf 6789167521225479897124) (lf 6912663591)) (node (lf 97926090784102505085681668) (lf 9150639008433912496192) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13134550210374361710628) (lf 1103473179177041956) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3195205) (lf 7305577262904345001996) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 6051252709085342334988) (lf 1204357)) (node (lf 127555698213028) (lf 1026906484464451612) (lf 7231952430489609371686) (lf 127555698213028)) (node (lf 56630687883331) (lf 8412724213885960978504) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726957799) (lf 1103483074916057126) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 11879456909) (lf 918820094950866972) (lf 6125039689778361270292) (lf 11879456909)) (node (lf 3691421747) (lf 94566456623148) (lf 8191264197013148352568) (lf 3691421747)) (node (lf 112713566560397) (lf 8634058128869695373398) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211051) (lf 1103490773108179006) (lf 7584211051) (lf 7584211051))) (node (node (lf 1270064574820999186) (lf 1116998270033264704) (lf 8560036930209727168534) (lf 1270064574820999186)) (node (lf 1405189058732695606) (lf 837769594705231926) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 12618104419007622332438) (lf 134700106678280) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577781943) (lf 909809593067159560) (lf 16577781943) (lf 16577781943))) (node (node (lf 15101075617) (lf 123154363039840) (lf 6125057710773940551712) (lf 15101075617)) (node (lf 105565935583390) (lf 963872583295090746) (lf 105565935583390) (lf 105565935583390)) (node (lf 1576329145255452762) (lf 1130534358286712852) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3293463) (lf 855785088431357960) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409359877) (lf 3277151) (lf 7231871351402665394188) (lf 1409359877)) (node (lf 1417261) (lf 7822239236948668891180) (lf 8560199068592405823526) (lf 1417261)) (node (lf 57729796874311) (lf 9150639012831959007304) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870067985174806694) (lf 1130534359494672422) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403111059) (lf 1053936880133685292) (lf 7231871355800711905300) (lf 10403111059)) (node (lf 31339638579237) (lf 7527136372163099492404) (lf 8560199085085080240196) (lf 31339638579237)) (node (lf 1712209) (lf 9150639020528540401750) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 1103496271471706186) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1279038238836817932) (lf 109960223506504) (lf 7305793441184017317910) (lf 1279038238836817932)) (node (lf 16711622837) (lf 9150485880549023481910) (lf 16711622837) (lf 16711622837)) (node (lf 1843415) (lf 138001057775624) (lf 1843415) (lf 1843415)) (node (lf 2007261) (lf 1071941381091704840) (lf 2007261) (lf 2007261))) (node (node (lf 15235113123) (lf 126453166358630) (lf 8781397864592202580000) (lf 15235113123)) (node (lf 106115557105825) (lf 9150639005135377612858) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321377) (lf 1103509462121775126) (lf 15101321377) (lf 15101321377)) (node (lf 3260711) (lf 936856480001851400) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1237127) (lf 3228009) (lf 7453313345080875483148) (lf 1237127)) (node (lf 97318390243469) (lf 900814490990870572) (lf 7674728333653995716650) (lf 97318390243469)) (node (lf 15638012101) (lf 9150611993433217990732) (lf 15638012101) (lf 15638012101)) (node (lf 15638257893) (lf 1103512761998884906) (lf 15638257893) (lf 15638257893))) (node (node (lf 10537312389) (lf 963870384875814966) (lf 7305766418486741418004) (lf 10537312389)) (node (lf 34638441930791) (lf 9150539922645040398388) (lf 8781695136252470034526) (lf 34638441930791)) (node (lf 123159329734800) (lf 1026943868799320160) (lf 123159329734800) (lf 123159329734800)) (node (lf 2007251) (lf 792710503452475400) (lf 2007251) (lf 2007251))) (node (node (lf 8117414157133615939724) (lf 1035944471588290644) (lf 8560009910810986151962) (lf 8117414157133615939724)) (node (lf 105015911211163) (lf 8486511180285328752694) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 1130485979237498892) (lf 52232909840411) (lf 52232909840411)) (node (lf 925761) (lf 891802890870751240) (lf 925761) (lf 925761))) (node (node (lf 12148121765) (lf 774704905331245084) (lf 8191237162221244547104) (lf 12148121765)) (node (lf 14161600707) (lf 9150566950839874437184) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 1130534358689366042) (lf 15369789603) (lf 15369789603)) (node (lf 3227961) (lf 1044957166320730120) (lf 3227961) (lf 3227961)))) (node (node (node (lf 95118293082253) (lf 3539315) (lf 6493929535256949604372) (lf 95118293082253)) (node (lf 352295) (lf 8634085127377715462188) (lf 7674701319752812838968) (lf 352295)) (node (lf 1053954476615417994) (lf 1008922872280514644) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 129207851638955) (lf 1130507972423172152) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7896026205551422750854) (lf 1008908580441292858) (lf 8191048005539336503318) (lf 7896026205551422750854)) (node (lf 135802505322663) (lf 9150611980239078457396) (lf 135802505322663) (lf 135802505322663)) (node (lf 186922681647172) (lf 1053967665586847844) (lf 186922681647172) (lf 186922681647172)) (node (lf 2007221) (lf 882786895388639240) (lf 2007221) (lf 2007221))) (node (node (lf 158333969637404) (lf 117656804900950) (lf 7305703371390492999706) (lf 158333969637404)) (node (lf 12684992669) (lf 1116992771602710582) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 1103496267310956556) (lf 14832853205) (lf 14832853205)) (node (lf 3260681) (lf 855777391849848840) (lf 3260681) (lf 3260681))) (node (node (lf 15503646887) (lf 900805694897848348) (lf 7674674287159932289060) (lf 15503646887)) (node (lf 125907840311491) (lf 1116998269160849472) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132933) (lf 1103478676735262756) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260743) (lf 8559955859918876213260) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 7231844329804901122060) (lf 1204359)) (node (lf 3959791659) (lf 1035913683719208988) (lf 8191183122324250886182) (lf 3959791659)) (node (lf 1468229559387742274) (lf 9150593976835685220424) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 128108608413863) (lf 1103489671985922086) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14027202705) (lf 1008892087766876188) (lf 7305631310497920057364) (lf 14027202705)) (node (lf 3691405347) (lf 7822239241346715402292) (lf 8781587028970692018232) (lf 3691405347)) (node (lf 130306155323589) (lf 8486511197877514797142) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324327) (lf 1130525565012131902) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 120409073885339) (lf 918844284475113544) (lf 7674638250666331865110) (lf 120409073885339)) (node (lf 136901614297269) (lf 7896071254737473241142) (lf 136901614297269) (lf 136901614297269)) (node (lf 16577716439) (lf 134700509380616) (lf 16577716439) (lf 16577716439)) (node (lf 8121032761) (lf 720660604922314760) (lf 8121032761) (lf 8121032761))) (node (node (lf 2617548835) (lf 125353386180708) (lf 7231862355198526914592) (lf 2617548835)) (node (lf 35738356228145) (lf 981886981804605498) (lf 35738356228145) (lf 35738356228145)) (node (lf 123710025195679) (lf 1103473178237517846) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244315) (lf 936849882931986440) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483134469) (lf 3309923) (lf 6789167508031340363788) (lf 2483134469)) (node (lf 26941055082509) (lf 8633895976193365557292) (lf 8560289140584953397286) (lf 26941055082509)) (node (lf 44535120437257) (lf 1117002667207360584) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273498697) (lf 1130504672948715562) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14161240211) (lf 94567329153068) (lf 7305676346494193844244) (lf 14161240211)) (node (lf 1387137825643986964) (lf 8265006135112823734324) (lf 8781695121958818873412) (lf 1387137825643986964)) (node (lf 62128917192777) (lf 8412724223781565628506) (lf 62128917192777) (lf 62128917192777)) (node (lf 7583965233) (lf 1103512764549021776) (lf 7583965233) (lf 7583965233))) (node (node (lf 86322065875085) (lf 1008918475777507404) (lf 8191246163922941165590) (lf 86322065875085)) (node (lf 2039993) (lf 7896161326730020814902) (lf 2039993) (lf 2039993)) (node (lf 15101239497) (lf 138001997414408) (lf 15101239497) (lf 15101239497)) (node (lf 1810621) (lf 792721498568917000) (lf 1810621) (lf 1810621))) (node (node (lf 55528894275619) (lf 136348770959472) (lf 7674638256163890004000) (lf 55528894275619)) (node (lf 869299194305052832) (lf 1116994970625966138) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15101206689) (lf 1130494776270176282) (lf 15101206689) (lf 15101206689)) (node (lf 3457325) (lf 909835981346619400) (lf 3457325) (lf 3457325)))) (node (node (node (lf 145140366778372) (lf 3391851) (lf 8781478918390379118604) (lf 145140366778372)) (node (lf 103915460010125) (lf 954857686519414828) (lf 8781541985277836836906) (lf 103915460010125)) (node (lf 50032947060803) (lf 1117004865827897420) (lf 50032947060803) (lf 50032947060803)) (node (lf 15638241481) (lf 1130507971886301232) (lf 15638241481) (lf 15638241481))) (node (node (lf 14295670933) (lf 1026920779659116598) (lf 8191237155624174780436) (lf 14295670933)) (node (lf 34638307581975) (lf 9150548929844295155764) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107603027) (lf 1053965465624068192) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 891789696731021320) (lf 2023635) (lf 2023635))) (node (node (lf 10805829783) (lf 1117009265149542484) (lf 6272640667264605274138) (lf 10805829783)) (node (lf 9224227824150619963546) (lf 8634103147273783115830) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610379350171) (lf 1130493675819008012) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195139) (lf 792724797103849480) (lf 3195139) (lf 3195139))) (node (node (lf 15369281669) (lf 810733702350274588) (lf 7674755349754201849888) (lf 15369281669)) (node (lf 8338874188302428700867) (lf 1008911878103760960) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442819) (lf 1103475377931894816) (lf 15772442819) (lf 15772442819)) (node (lf 3359035) (lf 5903624713299868942348) (lf 3359035) (lf 3359035)))) (node (node (node (lf 6346382602072256233604) (lf 3449251) (lf 8559964871516177481748) (lf 6346382602072256233604)) (node (lf 909351) (lf 8634103141776224976940) (lf 7305793459875714990136) (lf 909351)) (node (lf 44535388921925) (lf 1026937270790029396) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224435015574619766954) (lf 1103492971728814136) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 12416458903) (lf 102263910432826) (lf 7305631311597431685142) (lf 12416458903)) (node (lf 9076653869361651925158) (lf 9150620987438333214772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 186922681532436) (lf 1053968764158951526) (lf 186922681532436) (lf 186922681532436)) (node (lf 8121147479) (lf 999880487445102600) (lf 8121147479) (lf 8121147479))) (node (node (lf 106113677910173) (lf 1053962168901124186) (lf 8191183115727181119514) (lf 106113677910173)) (node (lf 4362592315) (lf 9150449853951027707962) (lf 4362592315) (lf 4362592315)) (node (lf 15101305037) (lf 1103473178103300116) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 936842186350477320) (lf 3195149) (lf 3195149))) (node (node (lf 12416508069) (lf 954848890426392604) (lf 7674728330355460833316) (lf 12416508069)) (node (lf 125907571875973) (lf 9150503904843137646664) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003056068993060733092) (lf 1103486373316771876) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3490121) (lf 6272568601973985820684) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 548869) (lf 3293515) (lf 8559964867118130970636) (lf 548869)) (node (lf 12416589989) (lf 981870489130188828) (lf 7305676356389798494246) (lf 12416589989)) (node (lf 8412634141899923931268) (lf 8043744296414825070664) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029942616103) (lf 1103509463061299236) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187979) (lf 3416479) (lf 7231817312605183361044) (lf 1187979)) (node (lf 1369155863667154988) (lf 1035922479812231212) (lf 8781532985775163473976) (lf 1369155863667154988)) (node (lf 1495237412451287052) (lf 1035944470984310868) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906676941) (lf 1130525564609478712) (lf 15906676941) (lf 15906676941))) (node (node (lf 1515681) (lf 963875882702389312) (lf 7674584207470803320854) (lf 1515681)) (node (lf 1515577) (lf 98964503134260) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 1117019159881777254) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 747680004065902600) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805813393) (lf 1026943869671735392) (lf 7305793443383040573466) (lf 10805813393)) (node (lf 69823216705591) (lf 8265096210403906191418) (lf 69823216705591) (lf 69823216705591)) (node (lf 8265136760400524181660) (lf 1103486372243030036) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3195157) (lf 855780690384781320) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3359067) (lf 6125057699778824273932) (lf 1597579)) (node (lf 129205167038635) (lf 1053928083168247836) (lf 7674728331454972461094) (lf 129205167038635)) (node (lf 8486466154191170060422) (lf 9150611991234194735176) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 1130514568285077542) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812127763) (lf 85771236130844) (lf 6125057704176870785044) (lf 1812127763)) (node (lf 12550856883) (lf 8633895980591412068404) (lf 8191246185913173721150) (lf 12550856883)) (node (lf 130305886822541) (lf 1026938370301657174) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958122) (lf 1103496271069052996) (lf 1958122) (lf 1958122))) (node (node (lf 8043618171440365453450) (lf 1026930675263766600) (lf 7453313350578433622038) (lf 8043618171440365453450)) (node (lf 16711622839) (lf 864791191529979958) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068439) (lf 137999715434504) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056427) (lf 855768595756695560) (lf 2056427) (lf 2056427))) (node (node (lf 11208532131) (lf 1053968765702455398) (lf 6494001599448057430048) (lf 11208532131)) (node (lf 106115691421881) (lf 9150593969139103825978) (lf 106115691421881) (lf 106115691421881)) (node (lf 123160269340830) (lf 1103486372377247766) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211553) (lf 891817184522125320) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10000375941) (lf 3506533) (lf 7231916387398939181068) (lf 10000375941)) (node (lf 97318390292645) (lf 8633913990591875072044) (lf 7010591503803715354666) (lf 97318390292645)) (node (lf 13490512069) (lf 9150566957436944203852) (lf 13490512069) (lf 13490512069)) (node (lf 62129454227529) (lf 1130512369530224682) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 46732801187861) (lf 1116991672963498036) (lf 7674638249566820237332) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 864790092957876276) (lf 8560226107782356140102) (lf 9002857885867424759972)) (node (lf 123709085556937) (lf 9150639022727563657306) (lf 123709085556937) (lf 123709085556937)) (node (lf 811091) (lf 666609712007053320) (lf 811091) (lf 811091))) (node (node (lf 103914654638221) (lf 112159246647372) (lf 6051252716781923729434) (lf 103914654638221)) (node (lf 1414164371814563866) (lf 963870383332311094) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 2040021) (lf 138003608223752) (lf 2040021) (lf 2040021)) (node (lf 1040497) (lf 936836688792256520) (lf 1040497) (lf 1040497))) (node (node (lf 10773348923200854310916) (lf 6715389547731715719196) (lf 7674674284960909033504) (lf 10773348923200854310916)) (node (lf 5033730115) (lf 918839884616663104) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 1130504671874973722) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 936859778536783880) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1400971) (lf 3457393) (lf 7453376395475658784780) (lf 1400971)) (node (lf 8707709976289488486540) (lf 963864885774172204) (lf 8781478938181588418608) (lf 8707709976289488486540)) (node (lf 1486246157188956235) (lf 9150548947436481200212) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 61030076604459) (lf 1103496269726875696) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 152837887811602) (lf 1116992772206690358) (lf 8191264177221939052564) (lf 152837887811602)) (node (lf 105015777091735) (lf 8634085131775761973300) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916739) (lf 1117015861346893920) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 675621309442588680) (lf 1859795) (lf 1859795))) (node (node (lf 14966579355) (lf 1026938371845161046) (lf 8191102050933888303130) (lf 14966579355)) (node (lf 12685107373) (lf 9150620988537844842550) (lf 12685107373) (lf 12685107373)) (node (lf 120410684874907) (lf 1103478675124649996) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 909818389160312840) (lf 3318163) (lf 3318163))) (node (node (lf 1368103) (lf 837755300114546716) (lf 7305658340891777351716) (lf 1368103)) (node (lf 55530505183301) (lf 1035933474928508992) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139018789) (lf 1103496268653133856) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162431) (lf 6789068428839538032652) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1161964990027153412) (lf 3211601) (lf 7010456379322219577356) (lf 1161964990027153412)) (node (lf 101166882275492) (lf 9150593952646429409308) (lf 7674638259462424887334) (lf 101166882275492)) (node (lf 1630279) (lf 963880279876485192) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 1130496976098770982) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1302663) (lf 774704907143184412) (lf 8559982885914686996500) (lf 1302663)) (node (lf 12953460881) (lf 9150638997438796218412) (lf 8560181064089500958776) (lf 12953460881)) (node (lf 114912724082829) (lf 116556689178708) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 1130534360702631992) (lf 1957999) (lf 1957999))) (node (node (lf 50031738724379) (lf 105562176880704) (lf 7231871356900223533078) (lf 50031738724379)) (node (lf 66524816023605) (lf 8633913996089433210934) (lf 66524816023605) (lf 66524816023605)) (node (lf 65426780905495) (lf 136347898544240) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130775) (lf 855766396733407240) (lf 16712130775) (lf 16712130775))) (node (node (lf 123705863938193) (lf 123154631360608) (lf 7674737332057157451802) (lf 123705863938193)) (node (lf 106115691372703) (lf 8634040099078023069754) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825498701911) (lf 1103496267847827476) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211543) (lf 936845484885409800) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7305649320498383061004) (lf 7158066364012550996100)) (node (lf 1053944578930204810) (lf 8412526040109193527340) (lf 8191246172719034187814) (lf 1053944578930204810)) (node (lf 44535120453701) (lf 9150620998433449492552) (lf 44535120453701) (lf 44535120453701)) (node (lf 8781695141208057757862) (lf 1130525563401519142) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10403094675) (lf 981879286095626284) (lf 8191093040436098662420) (lf 10403094675)) (node (lf 12550824083) (lf 8264979113515059462196) (lf 8191246189211708604484) (lf 12550824083)) (node (lf 8707854109071898132620) (lf 9150621006130030886998) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856913489) (lf 1103496271203270726) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18143888236557) (lf 109960223391816) (lf 8781478923887937257494) (lf 18143888236557)) (node (lf 136902151184565) (lf 7896107283534492270646) (lf 136902151184565) (lf 136902151184565)) (node (lf 1761493) (lf 138000118136840) (lf 1761493) (lf 1761493)) (node (lf 2056413) (lf 936833390257324040) (lf 2056413) (lf 2056413))) (node (node (lf 11476983971) (lf 1117019160485757030) (lf 7453232291282698944544) (lf 11476983971)) (node (lf 106115691389089) (lf 1035930176393625658) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510223393) (lf 1130514567211335702) (lf 6510223393) (lf 6510223393)) (node (lf 3195173) (lf 1071961172301299720) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3424615) (lf 7010591487311040937996) (lf 13221666949)) (node (lf 95119232770189) (lf 9150449846254446313516) (lf 8560118005998136262698) (lf 95119232770189)) (node (lf 15638012103) (lf 1008918475173527628) (lf 15638012103) (lf 15638012103)) (node (lf 13282196226605860044872) (lf 1130525563669954602) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 10182981059645083369476) (lf 864791193341919286) (lf 7305739396888977145876) (lf 10182981059645083369476)) (node (lf 9002857885867424645268) (lf 918833287546896436) (lf 8560226109981379395658) (lf 9002857885867424645268)) (node (lf 123159329734856) (lf 8486529217773582450784) (lf 123159329734856) (lf 123159329734856)) (node (lf 2023669) (lf 738667307118723080) (lf 2023669) (lf 2023669))) (node (node (lf 6936696433977169445004) (lf 1008922873824018516) (lf 7231844337501482516506) (lf 6936696433977169445004)) (node (lf 103916399583387) (lf 9150566945342316298294) (lf 103916399583387) (lf 103916399583387)) (node (lf 2040009) (lf 138004682096648) (lf 2040009) (lf 2040009)) (node (lf 991329) (lf 828752495148040200) (lf 991329) (lf 991329))) (node (node (lf 12148056227) (lf 8264916049926136627228) (lf 8560145022098342395936) (lf 12148056227)) (node (lf 14161584323) (lf 8265105220901695832128) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 1130514567479771162) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 999913472794427400) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1206988891270258692) (lf 3424627) (lf 8560226075896518934540) (lf 1206988891270258692)) (node (lf 401447) (lf 9150566939844758159404) (lf 8560226095687728234544) (lf 401447)) (node (lf 129207314784459) (lf 8412724220483030745172) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962059) (lf 1130531061630828592) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12282224791) (lf 864793392365174842) (lf 6272586621870053474326) (lf 12282224791)) (node (lf 105015642841239) (lf 8486529193584326639668) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569923) (lf 1035953267077333092) (lf 14698569923) (lf 14698569923)) (node (lf 2040053) (lf 765693303332175880) (lf 2040053) (lf 2040053))) (node (node (lf 8191210140627843104918) (lf 117657073221718) (lf 7305676349792728727578) (lf 8191210140627843104918)) (node (lf 12953559197) (lf 1053942376819408950) (lf 12953559197) (lf 12953559197)) (node (lf 9224362949183415074970) (lf 1130507969470382092) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178761) (lf 1071947978161569800) (lf 3178761) (lf 3178761))) (node (node (lf 1324114369164140578) (lf 9150449837458353291292) (lf 6789194542823244169252) (lf 1324114369164140578)) (node (lf 97926681079912863791333380) (lf 1053947874377547840) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603336999258325028) (lf 1130494776941264932) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162439) (lf 7453151215494289850380) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 6125039685380314759180) (lf 1335429)) (node (lf 127555698294950) (lf 9150611967044938924060) (lf 7305739406784581795878) (lf 127555698294950)) (node (lf 1468220762355195970) (lf 8486511190180933402696) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 131407277777095) (lf 1130504672680280102) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14026940557) (lf 954848891969896476) (lf 6789122476433113088020) (lf 14026940557)) (node (lf 3959857203) (lf 1116987274044571692) (lf 8560199078488010473528) (lf 3959857203)) (node (lf 121509793849485) (lf 981902374027870294) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574823) (lf 1130512370872401982) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1270064576834265106) (lf 105562176995392) (lf 7674611229068567592982) (lf 1270064576834265106)) (node (lf 1405189058732695604) (lf 7379562420672666271798) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 14967038163) (lf 137998641561608) (lf 14967038163) (lf 14967038163)) (node (lf 16577650871) (lf 936831191234035720) (lf 16577650871) (lf 16577650871))) (node (node (lf 123708011454609) (lf 123154631475296) (lf 6272631663363885400096) (lf 123708011454609)) (node (lf 105565935550622) (lf 8265123232001670463546) (lf 105565935550622) (lf 105565935550622)) (node (lf 1576329145255452758) (lf 1130488178931875862) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3326231) (lf 882806686598234120) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 7305658327697637818380) (lf 2483101701)) (node (lf 26941055131685) (lf 8043600165833586163756) (lf 8781559997477323096102) (lf 26941055131685)) (node (lf 44535120453641) (lf 1053952272424058952) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 1103478677137915946) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 94567329038380) (lf 7305658332095684329492) (lf 12013723795)) (node (lf 31339638464533) (lf 7822284277342989189172) (lf 8191291225207982391364) (lf 31339638464533)) (node (lf 53331750395977) (lf 1117010363386036310) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584161873) (lf 1103509465611436106) (lf 7584161873) (lf 7584161873))) (node (node (lf 88521223397525) (lf 109960491941960) (lf 7674728322658879438870) (lf 88521223397525)) (node (lf 1581241) (lf 918834387058524214) (lf 1581241) (lf 1581241)) (node (lf 16711868617) (lf 134702925594632) (lf 16711868617) (lf 16711868617)) (node (lf 2007229) (lf 738678302235164680) (lf 2007229) (lf 2007229))) (node (node (lf 8338730055520019054755) (lf 1117021359777448042) (lf 7305676353091263610912) (lf 8338730055520019054755)) (node (lf 106115288670369) (lf 1053944575842664506) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025113761) (lf 1130534358420930582) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309863) (lf 999906875724562440) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3309929) (lf 7674674273965792755724) (lf 1368199)) (node (lf 130304007577765) (lf 9150485875051465343020) (lf 8560172049193664806954) (lf 130304007577765)) (node (lf 15638077641) (lf 1035940071998275660) (lf 15638077641) (lf 15638077641)) (node (lf 16712016103) (lf 1130534359763107882) (lf 16712016103) (lf 16712016103))) (node (node (lf 12147990677) (lf 981884783653765174) (lf 8560145015501272629268) (lf 12147990677)) (node (lf 34638441930775) (lf 8265105214304626065460) (lf 34638441930775) (lf 34638441930775)) (node (lf 123159329702032) (lf 8634112177562782056544) (lf 123159329702032) (lf 123159329702032)) (node (lf 2007219) (lf 828739301008310280) (lf 2007219) (lf 2007219))) (node (node (lf 8117414155484147122316) (lf 1035944471856726100) (lf 6125057707475405668378) (lf 8117414155484147122316)) (node (lf 102816351084699) (lf 1008906379606097974) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224275530) (lf 1130488178260787212) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 794689) (lf 936838887815544840) (lf 794689) (lf 794689))) (node (node (lf 15369347237) (lf 9150359765465805717532) (lf 8560172043696106668064) (lf 15369347237)) (node (lf 15235342531) (lf 8634085138372831739968) (lf 15235342531) (lf 15235342531)) (node (lf 15772475619) (lf 1103472079396962336) (lf 15772475619) (lf 15772475619)) (node (lf 3277113) (lf 1071984262045827080) (lf 3277113) (lf 3277113)))) (node (node (node (lf 112710479126669) (lf 3252619) (lf 7231799298206673846292) (lf 112710479126669)) (node (lf 516139) (lf 1008900882047959084) (lf 8191210153817619808312) (lf 516139)) (node (lf 1053962173263995018) (lf 9150593983432754987092) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 9224444023324234498250) (lf 1103489673193881656) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 10805764245) (lf 1026922978950807610) (lf 6125039690877872898070) (lf 10805764245)) (node (lf 135802505322647) (lf 1026919679543509044) (lf 135802505322647) (lf 135802505322647)) (node (lf 186922681647124) (lf 1117018059967430756) (lf 186922681647124) (lf 186922681647124)) (node (lf 2023543) (lf 891794094777597960) (lf 2023543) (lf 2023543))) (node (node (lf 158336117121052) (lf 1008926172358901850) (lf 7010591495007622332442) (lf 158336117121052)) (node (lf 7084401006900703232156) (lf 8265006138411358617658) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 14832853197) (lf 1103509461450686476) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 882798990016725000) (lf 3293449) (lf 3293449))) (node (node (lf 127005875298467) (lf 9150485866255372320796) (lf 8191183121224739258404) (lf 127005875298467)) (node (lf 125908377182403) (lf 7822338331533634011208) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474179749) (lf 1130500274499485732) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342663) (lf 8781316788803793485836) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 7305631306099873546252) (lf 1335431)) (node (lf 7181017131) (lf 9150620974244193681436) (lf 8560118003799113007142) (lf 7181017131)) (node (lf 127007083520195) (lf 1008916276150272072) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143526599) (lf 1130511269750145062) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 936845490254913676) (lf 1035913685531148316) (lf 7674566191972782178324) (lf 936845490254913676)) (node (lf 12282405043) (lf 7896026217641687826484) (lf 8560289150480558047288) (lf 12282405043)) (node (lf 114912724033677) (lf 8634085150467459645526) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960551) (lf 1103509464806129726) (lf 7449960551) (lf 7449960551))) (node (node (lf 120409073901723) (lf 954873081225707592) (lf 8191147084731138834454) (lf 120409073901723)) (node (lf 12953526455) (lf 8043645207327418089526) (lf 12953526455) (lf 12953526455)) (node (lf 14967038103) (lf 137999044263944) (lf 14967038103) (lf 14967038103)) (node (lf 1693419988264484920) (lf 747682203089190920) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 2885984291) (lf 125353654616164) (lf 7305649331493499338784) (lf 2885984291)) (node (lf 35738356228129) (lf 8412724206189379584058) (lf 35738356228129) (lf 35738356228129)) (node (lf 122610245099679) (lf 1130494776001740822) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277083) (lf 999900278654697480) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630618117) (lf 3375461) (lf 7010528436916257636364) (lf 4630618117)) (node (lf 11068262641749675245580) (lf 819749697698054188) (lf 8781650069469870669862) (lf 11068262641749675245580)) (node (lf 57729259970569) (lf 954875278705459276) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642343) (lf 1130507971483648042) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7748434236364146507923) (lf 900818890580885556) (lf 7674611227969055965204) (lf 7748434236364146507923)) (node (lf 1387139475112755220) (lf 8486367063997741006900) (lf 7674755370644922777670) (lf 1387139475112755220)) (node (lf 1513262256791060552) (lf 8634085152666482901082) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 13577312605488242360368) (lf 1103509466953613406) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 103914386186389) (lf 1008918476045942860) (lf 8560181045397803286550) (lf 103914386186389)) (node (lf 1531963) (lf 8634031089679745056822) (lf 1531963) (lf 1531963)) (node (lf 16711950549) (lf 134703730999304) (lf 16711950549) (lf 16711950549)) (node (lf 1126034063100707004) (lf 828750296124751880) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 29140078338053) (lf 9060728944) (lf 8560081971703559094304) (lf 29140078338053)) (node (lf 869299194036617376) (lf 7527172407557188288576) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1013431976714698912) (lf 1103475377529241626) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244337) (lf 936857579513495560) (lf 3244337) (lf 3244337)))) (node (node (node (lf 145140366778372) (lf 3441003) (lf 7231979437793722482700) (lf 145140366778372)) (node (lf 130303739076749) (lf 9150539918246993887276) (lf 8560226092389193351210) (lf 130303739076749)) (node (lf 58829979623499) (lf 112158642667596) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712016073) (lf 1103489672657010736) (lf 16712016073) (lf 16712016073))) (node (node (lf 7822230220957683957892) (lf 1035927978913873974) (lf 8560172037099036901396) (lf 7822230220957683957892)) (node (lf 65424633159703) (lf 963869284760207412) (lf 65424633159703) (lf 65424633159703)) (node (lf 6107619411) (lf 9150639026026098540640) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 909804095508938760) (lf 2023603) (lf 2023603))) (node (node (lf 12819112095) (lf 116557561708628) (lf 6789149501329412243482) (lf 12819112095)) (node (lf 9224218816401005428890) (lf 1026920778115612726) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 121510733373595) (lf 1103473177566429196) (lf 121510733373595) (lf 121510733373595)) (node (lf 3219847) (lf 828753594659684360) (lf 3219847) (lf 3219847))) (node (node (lf 125906229502117) (lf 7379517370382741323804) (lf 8191291205416773091360) (lf 125906229502117)) (node (lf 1613893) (lf 8634103152771341254720) (lf 1613893) (lf 1613893)) (node (lf 15772442787) (lf 1130496975696117792) (lf 15772442787) (lf 15772442787)) (node (lf 3391803) (lf 6051198665889813790732) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7526974222789667537028) (lf 3506553) (lf 6051225691885624573972) (lf 7526974222789667537028)) (node (lf 909375) (lf 1026915280557473836) (lf 7453367412465659838520) (lf 909375)) (node (lf 44535388921869) (lf 9150611997831264501844) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444022773874507946) (lf 1130514569493037112) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1319063) (lf 1116994971498381370) (lf 7674566193072293806102) (lf 1319063)) (node (lf 9076653869361651925142) (lf 1053941276368257076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916741) (lf 9150639029324633423974) (lf 14295916741) (lf 14295916741)) (node (lf 8121147447) (lf 1044916484389896200) (lf 8121147447) (lf 8121147447))) (node (node (lf 123705863954589) (lf 119856096477274) (lf 8560117997202043240474) (lf 123705863954589)) (node (lf 69823350956091) (lf 864793391492759610) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101304989) (lf 1130494775867523092) (lf 15101304989) (lf 15101304989)) (node (lf 3244301) (lf 999892582073188360) (lf 3244301) (lf 3244301))) (node (node (lf 15637733541) (lf 8265105201110486532124) (lf 7674737337554715590692) (lf 15637733541)) (node (lf 125908377247941) (lf 8265096218100487585864) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074083391570215076) (lf 1130507971080994852) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162443) (lf 6493929530858903093260) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286739) (lf 3342667) (lf 6051225687487578062860) (lf 286739)) (node (lf 15637815461) (lf 8412724189696705167388) (lf 8191120071929467584550) (lf 15637815461)) (node (lf 8412670170696942895236) (lf 8265105225299742343240) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273252903) (lf 1130531060825522212) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187975) (lf 3359103) (lf 7305604288900155785236) (lf 1187975)) (node (lf 12953460909) (lf 9150620983040286703660) (lf 7453376419664914595896) (lf 12953460909)) (node (lf 1495239061920055308) (lf 1053958868554301524) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15906676909) (lf 1103509464403476536) (lf 15906676909) (lf 15906676909))) (node (node (lf 101165808402580) (lf 981890281211904064) (lf 8191093041535610290198) (lf 101165808402580)) (node (lf 35737953558581) (lf 1116991672091082804) (lf 35737953558581) (lf 35737953558581)) (node (lf 52232641470487) (lf 1117021358502314090) (lf 52232641470487) (lf 52232641470487)) (node (lf 7986798647) (lf 765694402843820040) (lf 7986798647) (lf 7986798647))) (node (node (lf 12953329821) (lf 1035951068658057312) (lf 7674728324857902694426) (lf 12953329821)) (node (lf 11732696719620923932726) (lf 954865383100809274) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1826911) (lf 1130507970007253012) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 882802288551657480) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335443) (lf 3391835) (lf 6272631652368769122316) (lf 1335443)) (node (lf 837764100167843978) (lf 1116978477548830748) (lf 8191237165519779430438) (lf 837764100167843978)) (node (lf 1035945575462789254) (lf 1026930674659786824) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 135805189808295) (lf 1103496269055787046) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3422740499) (lf 837764098019508268) (lf 6493992585651732906004) (lf 3422740499)) (node (lf 12282388643) (lf 819754095744565300) (lf 8781650082664010203198) (lf 12282388643)) (node (lf 8707854109071898132676) (lf 9150611998930776129622) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958118) (lf 1103509465208782916) (lf 1958118) (lf 1958118))) (node (node (lf 8043618172539877081226) (lf 1026930675532202056) (lf 7674674279463350894614) (lf 8043618172539877081226)) (node (lf 16711622839) (lf 9150449851752004452406) (lf 16711622839) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 134701314785288) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056411) (lf 882790193923571720) (lf 2056411) (lf 2056411))) (node (node (lf 11476967587) (lf 1053968765970890854) (lf 6789149504627947126816) (lf 11476967587)) (node (lf 106115691421873) (lf 1008908579568877626) (lf 106115691421873) (lf 106115691421873)) (node (lf 122610177982622) (lf 1130507970141470742) (lf 122610177982622) (lf 122610177982622)) (node (lf 3244321) (lf 909831583300042760) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074117765) (lf 3539301) (lf 7305703363693911605260) (lf 11074117765)) (node (lf 103915728511147) (lf 837764097147093036) (lf 7305739408983605051434) (lf 103915728511147)) (node (lf 128106595147973) (lf 8486511192379956658252) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500738633) (lf 1130514568553513002) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 46732801122309) (lf 98965107228724) (lf 8560081965106489327636) (lf 46732801122309)) (node (lf 9002857885867424759956) (lf 8412616116499787612212) (lf 8560289158177139441734) (lf 9002857885867424759956)) (node (lf 114912724066449) (lf 1117012562409291866) (lf 114912724066449) (lf 114912724066449)) (node (lf 811059) (lf 675616911396012040) (lf 811059) (lf 811059))) (node (node (lf 121506840682637) (lf 112159515082828) (lf 6125039693076896153626) (lf 121506840682637)) (node (lf 1414162721943142426) (lf 9150548930943806783542) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16711950537) (lf 134705744510984) (lf 16711950537) (lf 16711950537)) (node (lf 1040481) (lf 1044923081459761160) (lf 1040481) (lf 1040481))) (node (node (lf 10773348927598900822020) (lf 6862963500321660567580) (lf 8191183119025716002848) (lf 10773348927598900822020)) (node (lf 5033746499) (lf 9150503900445091135552) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 1130507970409906202) (lf 6913024067) (lf 6913024067)) (node (lf 3473717) (lf 999910174259494920) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1663115) (lf 3482023) (lf 7674737324360576057356) (lf 1663115)) (node (lf 8707709974640019669132) (lf 9150548925446248644652) (lf 7305766433879904206896) (lf 8707709974640019669132)) (node (lf 1486246157188948034) (lf 963886876946251860) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 1630363545429098570) (lf 1103503966308384816) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1252047979033059346) (lf 1116992772475125814) (lf 8191291198819703324692) (lf 1252047979033059346)) (node (lf 135802505339063) (lf 1008905280094470196) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295916691) (lf 8634112179761805312100) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 693635708220506120) (lf 1859763) (lf 1859763))) (node (node (lf 12819095703) (lf 1026938372113596502) (lf 6494019610548032061466) (lf 12819095703)) (node (lf 12685107357) (lf 1035927978309894198) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029675210) (lf 1130500272888872972) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326211) (lf 936839987327189000) (lf 3326211) (lf 3326211))) (node (node (lf 3691307043) (lf 837755301054070812) (lf 7674593222366639472676) (lf 3691307043)) (node (lf 55531042054213) (lf 9150620994035402981440) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603338648727339076) (lf 1103509462792863776) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3350935) (lf 7010429357724455305228) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 7231817308207136849932) (lf 1106053)) (node (lf 1044936280432230564) (lf 1008892086894460956) (lf 8191147093527231856678) (lf 1044936280432230564)) (node (lf 47833655337027) (lf 8265123239698251857992) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407277777123) (lf 1103478676869480486) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 86871083401350) (lf 864776899690758172) (lf 8781343814799604269076) (lf 86871083401350)) (node (lf 105564995944592) (lf 1053936879261270060) (lf 8781541992974418231352) (lf 105564995944592)) (node (lf 121509793849541) (lf 1117009264277127252) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856929895) (lf 1103489673596534846) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 50031738707987) (lf 105562445316160) (lf 7305658333195195957270) (lf 50031738707987)) (node (lf 1405158271937331252) (lf 837769593765707830) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 12618104422856248672326) (lf 134699569741832) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130743) (lf 882787994900283400) (lf 16712130743) (lf 16712130743))) (node (node (lf 123708011454621) (lf 1117015861950873696) (lf 8560181047596826542106) (lf 123708011454621)) (node (lf 864796144299327646) (lf 963872582355566650) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 69825364451415) (lf 1103509461987557396) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 1044931877552914440) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1089541) (lf 3162463) (lf 7674584201973245181964) (lf 1089541)) (node (lf 8633913990596238000266) (lf 810742498443296812) (lf 8560181054193896308774) (lf 8633913990596238000266)) (node (lf 57729259987013) (lf 1035937873914544200) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076843046387410583718) (lf 1103509463195516966) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 12013707411) (lf 1008900883859898412) (lf 6494001592850987663380) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 8633913994989921583156) (lf 8560181070686570725444) (lf 6863008549520194945170)) (node (lf 8707854107422429315212) (lf 1035945570495938646) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856913457) (lf 1103509465343000646) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 15944730714125) (lf 109960491827272) (lf 7305766419586253045782) (lf 15944730714125)) (node (lf 1515701) (lf 8043681236124437119030) (lf 1515701) (lf 1515701)) (node (lf 15101255881) (lf 134701985955848) (lf 15101255881) (lf 15101255881)) (node (lf 2056381) (lf 999883785980035080) (lf 2056381) (lf 2056381))) (node (node (lf 12013854883) (lf 1117019160754192486) (lf 7674593220167616217120) (lf 12013854883)) (node (lf 106115691323553) (lf 1035930177333149754) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321437) (lf 1103496267982045206) (lf 15101321437) (lf 15101321437)) (node (lf 3309861) (lf 891820483057057800) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221798021) (lf 3457383) (lf 7231952416195958210572) (lf 13221798021)) (node (lf 103915460059277) (lf 864785694911365164) (lf 8781478934883053535274) (lf 103915460059277)) (node (lf 14027399365) (lf 8486529206778466173004) (lf 14027399365) (lf 14027399365)) (node (lf 136904835916005) (lf 1103509463463952426) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10537312403) (lf 900819990092513334) (lf 7674674278363839266836) (lf 10537312403)) (node (lf 1499191) (lf 9150503893848021368884) (lf 8781695125257353756746) (lf 1499191)) (node (lf 1008921229187940496) (lf 8634103170363527299168) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056437) (lf 747674506507681800) (lf 2056437) (lf 2056437))) (node (node (lf 8117288054694580748428) (lf 1008922874092453972) (lf 7305631313796454940698) (lf 8117288054694580748428)) (node (lf 105015911276715) (lf 981884782781349942) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117015867253227720) (lf 1103463281961631756) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 991297) (lf 855774093314916360) (lf 991297) (lf 991297))) (node (node (lf 15369281699) (lf 8486276978811053899804) (lf 7305793446681575456800) (lf 15369281699)) (node (lf 15235326147) (lf 963875880890449984) (lf 15235326147) (lf 15235326147)) (node (lf 15772459235) (lf 1130525562596212762) (lf 15772459235) (lf 15772459235)) (node (lf 3178809) (lf 1044949469739221000) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1207006483456303108) (lf 3473779) (lf 8560289126291302236172) (lf 1207006483456303108)) (node (lf 516145) (lf 8412724198492798189612) (lf 7305766438277950718008) (lf 516145)) (node (lf 129207314768067) (lf 8486511196778003169364) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411962027) (lf 1103512762401538096) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14429905047) (lf 900822189384204346) (lf 6789095455934860443670) (lf 14429905047)) (node (lf 100617327796375) (lf 8634103146174271488052) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569875) (lf 1053967664647323748) (lf 14698569875) (lf 14698569875)) (node (lf 2007269) (lf 792714901499052040) (lf 2007269) (lf 2007269))) (node (node (lf 1318945) (lf 1117010364392734806) (lf 8560054946807259938842) (lf 1318945)) (node (lf 12685058221) (lf 1116992771199991862) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956382669815962) (lf 1103489670241091596) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 792726996127137800) (lf 3211529) (lf 3211529))) (node (node (lf 12282290339) (lf 7527172387765978988572) (lf 7674638258362913259556) (lf 12282290339)) (node (lf 112713432342723) (lf 1116998268758130752) (lf 112713432342723) (lf 112713432342723)) (node (lf 1603338648727093284) (lf 1103475378200330276) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3211591) (lf 7674512144379207122956) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 6789122472035066576908) (lf 1597573)) (node (lf 127555698294948) (lf 1026906485403975708) (lf 7453313359374526644262) (lf 127555698294948)) (node (lf 1468229558448218178) (lf 8634085142770878251080) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 131407277777063) (lf 1103486373450989606) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11879587985) (lf 963856091224653852) (lf 7010483405318030360596) (lf 11879587985)) (node (lf 3557187619) (lf 7379517383576880857140) (lf 8191291218610912624696) (lf 3557187619)) (node (lf 130305886871693) (lf 9150566962934502342742) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584211047) (lf 1130514569895690302) (lf 7584211047) (lf 7584211047))) (node (node (lf 120407194837147) (lf 105562445430848) (lf 8191120063133374562326) (lf 120407194837147)) (node (lf 106115288719541) (lf 7527136373262611120182) (lf 106115288719541) (lf 106115288719541)) (node (lf 14430134471) (lf 134700240912392) (lf 14430134471) (lf 14430134471)) (node (lf 1117028512710705334) (lf 999881586956746760) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 8265006124671624773776) (lf 1035953267681312868) (lf 6493992592248802672672) (lf 8265006124671624773776)) (node (lf 105015844192414) (lf 8634058113476532584506) (lf 105015844192414) (lf 105015844192414)) (node (lf 1576329145188302934) (lf 1130491477466808342) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3162395) (lf 891813885987192840) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630585349) (lf 3342687) (lf 7674593209172499939340) (lf 4630585349)) (node (lf 26941055131661) (lf 8264961094718503436332) (lf 8191291208715307974694) (lf 26941055131661)) (node (lf 57729259986953) (lf 1117002666804641864) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454243941) (lf 1130500274902138922) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14161207443) (lf 1116987274648551468) (lf 7674593213570546450452) (lf 14161207443)) (node (lf 1387139475112869924) (lf 7896071253637961613364) (lf 8560226106682844512324) (lf 1387139475112869924)) (node (lf 62127843418185) (lf 117656200806486) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584161841) (lf 1130534361910591562) (lf 7584161841) (lf 7584161841))) (node (node (lf 88521223397517) (lf 954875280248963148) (lf 8560172038198548529174) (lf 88521223397517)) (node (lf 16711688377) (lf 9150503894947532996662) (lf 16711688377) (lf 16711688377)) (node (lf 1761481) (lf 134703328296968) (lf 1761481) (lf 1761481)) (node (lf 1941725) (lf 747685501624123400) (lf 1941725) (lf 1941725))) (node (node (lf 1351717) (lf 128652189614186) (lf 8560054950105794822176) (lf 1351717)) (node (lf 869299194305118384) (lf 1116994970223247418) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101305041) (lf 1130493676758532122) (lf 15101305041) (lf 15101305041)) (node (lf 3375405) (lf 1044942872669356040) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1630343) (lf 3342697) (lf 8191183108030599725068) (lf 1630343)) (node (lf 103915728511117) (lf 8633995055385167888428) (lf 7674737340853250474026) (lf 103915728511117)) (node (lf 1044949476249747652) (lf 9150621000632472748108) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257865) (lf 1103483075587145776) (lf 15638257865) (lf 15638257865))) (node (node (lf 14295474325) (lf 1008906381149601846) (lf 7305793440084505690132) (lf 14295474325)) (node (lf 31339772698647) (lf 8412679166894570913844) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728595) (lf 1035951067114553440) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 855760899175186440) (lf 2056439) (lf 2056439))) (node (node (lf 8117414157133615890572) (lf 116557293158484) (lf 7305649328194964455450) (lf 8117414157133615890572)) (node (lf 9224227824150620029098) (lf 9150593966940080570422) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1558297154224275482) (lf 1103469879031496716) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162371) (lf 999889283538255880) (lf 3162371) (lf 3162371))) (node (node (lf 12148056197) (lf 774704906270769180) (lf 7674737335355692335136) (lf 12148056197)) (node (lf 14161633475) (lf 1008911877164236864) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 1103473178908606496) (lf 15504007363) (lf 15504007363)) (node (lf 3309881) (lf 5534689831825006821388) (lf 3309881) (lf 3309881)))) (node (node (node (lf 112710479093893) (lf 3375481) (lf 7305586274501646270484) (lf 112710479093893)) (node (lf 909355) (lf 9150593961442522431532) (lf 8560145035292481929272) (lf 909355)) (node (lf 1053962173196812426) (lf 1008922873220038740) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9224444023324234498218) (lf 1103490772705525816) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 12416376981) (lf 1035930178205564986) (lf 6493974572352735019030) (lf 12416376981)) (node (lf 135801968320663) (lf 8634112153373526245428) (lf 135801968320663) (lf 135801968320663)) (node (lf 1531270608053633044) (lf 125352782200932) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523817079) (lf 909808493555515400) (lf 8523817079) (lf 8523817079))) (node (node (lf 158336117375009) (lf 1008926172627337306) (lf 7305739400187512029210) (lf 158336117375009)) (node (lf 1564735) (lf 8633941019886220738618) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 1130534357749841932) (lf 14832853149) (lf 14832853149)) (node (lf 3326217) (lf 891806189405683720) (lf 3326217) (lf 3326217))) (node (node (lf 1035927981061849222) (lf 900805695837372444) (lf 8560118002699601379364) (lf 1035927981061849222)) (node (lf 125907840344261) (lf 8265060189303468556360) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229124) (lf 1103483074781839396) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408201) (lf 5682272791614206427148) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 7674566187574735667212) (lf 1597575)) (node (lf 58827831877675) (lf 1035913684658733084) (lf 8781478932684030279718) (lf 58827831877675)) (node (lf 127008023044291) (lf 8486529204579442917448) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526567) (lf 1103490771497566246) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1204243) (lf 85770967580700) (lf 8191075026037589147668) (lf 1204243)) (node (lf 12550840499) (lf 8043600170231632674868) (lf 8781650079365475319864) (lf 12550840499)) (node (lf 121510062301325) (lf 1008923971792142422) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735147) (lf 1130531062570352702) (lf 8523735147) (lf 8523735147))) (node (node (lf 6862900449933387776138) (lf 963880280480464968) (lf 7010591492808599076886) (lf 6862900449933387776138)) (node (lf 12953526455) (lf 8265006136212335362102) (lf 12953526455) (lf 12953526455)) (node (lf 16577650887) (lf 134700912082952) (lf 16577650887) (lf 16577650887)) (node (lf 16712130793) (lf 765696601867108360) (lf 16712130793) (lf 16712130793))) (node (node (lf 6644080675) (lf 1117018060974129252) (lf 7674584212968361459744) (lf 6644080675)) (node (lf 35738356162593) (lf 8486511182484352008250) (lf 35738356162593) (lf 35738356162593)) (node (lf 123160269373654) (lf 1130496975025029142) (lf 123160269373654) (lf 123160269373654)) (node (lf 3326235) (lf 1044936275599491080) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483200005) (lf 3391845) (lf 7231889365801174908940) (lf 2483200005)) (node (lf 1351106279510458404) (lf 9150404810258172526636) (lf 6789194546121779052586) (lf 1351106279510458404)) (node (lf 57729796874249) (lf 9150539935839179931724) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454243913) (lf 1103489672254357546) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1220629) (lf 954862086109429812) (lf 7231916391796985692180) (lf 1220629)) (node (lf 103915996995749) (lf 8633941016587685855284) (lf 8560199086184591867974) (lf 103915996995749)) (node (lf 1513271052884082760) (lf 1008926170815397978) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 974947) (lf 1103512765488545886) (lf 974947) (lf 974947))) (node (node (lf 121506572230805) (lf 1026932874287022156) (lf 7674755344256643710998) (lf 121506572230805)) (node (lf 34638576050203) (lf 954863184077553718) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843413) (lf 138002265882632) (lf 1843413) (lf 1843413)) (node (lf 69826438225983) (lf 882793492458504200) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 55528894341157) (lf 9329164400) (lf 7010591498306157215776) (lf 55528894341157)) (node (lf 869298094524989600) (lf 8265042170506912530496) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1859683) (lf 1130496975293464602) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 999907975236206600) (lf 3309873) (lf 3309873)))) (node (node (node (lf 17717329929) (lf 3457387) (lf 7305793435686459179020) (lf 17717329929)) (node (lf 6936768500368374268044) (lf 954857687458938924) (lf 7305739412282139934768) (lf 6936768500368374268044)) (node (lf 58829979607107) (lf 1117004866230616140) (lf 58829979607107) (lf 58829979607107)) (node (lf 1117020816129425608) (lf 1103490772168654896) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1237015) (lf 1035927979182309430) (lf 7674737328758622568468) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 981883682330198068) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839151171) (lf 1053965466563592288) (lf 5839151171) (lf 5839151171)) (node (lf 2056419) (lf 936825693675814920) (lf 2056419) (lf 2056419))) (node (node (lf 14966595743) (lf 981902375571374166) (lf 7010510430214329516058) (lf 14966595743)) (node (lf 9224227823600260169882) (lf 9150611981338590085174) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066955) (lf 1130494775330652172) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 855775192826560520) (lf 3227907) (lf 3227907))) (node (node (lf 125905692565637) (lf 7896026204447548293148) (lf 8560226086891635212320) (lf 125905692565637)) (node (lf 42336097181763) (lf 1026926275673751616) (lf 42336097181763) (lf 42336097181763)) (node (lf 8634112179769926238370) (lf 1130507970812559392) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3440955) (lf 6124985642184786214924) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7527046280383705464964) (lf 3539321) (lf 6125012668180596998164) (lf 7527046280383705464964)) (node (lf 1450033) (lf 9150611975841031946284) (lf 7674728341350577111096) (lf 1450033)) (node (lf 42336231399437) (lf 1026937271729553492) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726117) (lf 1103496270263746616) (lf 15906726117) (lf 15906726117))) (node (node (lf 1515671) (lf 102263910547514) (lf 8560009908611962896406) (lf 1515671)) (node (lf 9076626847213796245654) (lf 9150639001836842729524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832804037) (lf 1053968765098475622) (lf 14832804037) (lf 14832804037)) (node (lf 8523800679) (lf 1071938082556772360) (lf 8523800679) (lf 8523800679))) (node (node (lf 12953329823) (lf 1117012563684425818) (lf 8781478926086960513050) (lf 12953329823)) (node (lf 4362592311) (lf 8265042167208377647162) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 1103475377126588436) (lf 14832804045) (lf 14832804045)) (node (lf 3260685) (lf 1044928579017981960) (lf 3260685) (lf 3260685))) (node (node (lf 12416589991) (lf 8412679153700431380508) (lf 8560181053094384680996) (lf 12416589991)) (node (lf 125907840311429) (lf 954873079682203720) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041038983332) (lf 1103489671851704356) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195211) (lf 7305586270103599759372) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p37468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23a5f2c8750f1d1efe3928bf117d21a6c5f247658eca1efa9c7c06102864d9a9c6c2b5061e038c3e7936991021e2a3cec8610f394d7e030875d037609dc6a64e718e5e1ca4044809126bd35361388e368ebb1ca4392938c83771cbc39587290e4a06ec3ae806126d239c46a68261271b06b41184d4d83761ca49c68e7126d2382c16782f11b6a4e3c071878b0eb21db46a69393806a01629c8c60108354e3e04f80a526b2374a9bec2e3072139c6719875d03764df4738824904e639529c6c28707214da63ae81bb049a094c9b48e5494c30e6416783908f6329843d8538b826e4e029c3c03300b135de44087b08ebb35dc045875c9aef06ec9c2872f0e564e1c72a826704e607e4719475d83764e140e08de91aee08cc394839307321d74094812d2702374a3aec1730f4a1d743bd806d006235329c4c8830f314e1e6bb81bb270a07046f482330e521c9c39282450462382c013802b00764d646e9812d00da1de43ac8797270e0e4c0b5816708ee3b046da8eb7014a154c089538783760a1c9c2c72f0e561ca4392826504d24e0e03281a704614df61368e328377274472a81bb03824da61358e70843b22043f641c182ba1ca41d78392837706ec4e88e551bd20704044816b02ce058c7608db51ba64da410e445f8f3a2184401421d814a1ca43938725043608745da8111172e1e5c2c5875908b71e8c0ba41c193a239549be845f08b64df41678de90e5e1ca46da839307320efc0e080e30f161d643d1817302524e046e99369025a024c6bb53818e521c9c9bfc06302454da69b4812d00c235da9bec729072d4d9637186d700a6015417f936488b7274472a872926fa39c41d5839105c6116a1d6c72902ba0eb41c9537d93a209ac72a537b82ea044c2c480e4a6b3058c9ac535d81c6364e02c8a818f162986440876c9487220c3c241bb93a2395439387290376290c392822314d506ee4e88e550e521c940dd8a4704462a3a52bc88910d12746394872510cb019411641bb83762984394839708bf0bc422dc2731c6508a624684748377298439481bb0725070604f80a526b906ee1cc8db514c2219454087290e4e1c9437186d7072e0b3c18e8e8d05fe01540f782291caa4dec6e980a501c606ec1e081c11d6e0c46033847683831c9422f88b308b506ee3c6875d0eb61e2c3ac8779014a06ec017800d033a382c02580471b2635dc097806c83770e643c5878d0eb21d743e7875b13a2078c18881c11c1606ec00649d187320ac418741c183c60c440e08e0a88b7374c394872508be116c5228a57021a274498f808e86231d0c188537b9d1a1cbc39487270dc61b3c03181270026027c0568d93058e078c0718e0b0f160ad43ac87cf061d4de615a803f03854dde3948392a6eb1d943da4a618e5e1cb439387250dc21b5c044808b02d6059c0b1815d1d82374c6f4858f0b16154c9b48eb718aa11d429389cb14c2054c24685bc90b7221442d536f8e521c9c9b753738e521c94116537180c64dbe0598126a6d7061c03d486590ca1ca41c8872f0e561c9c39286df0d9e0e5c045816b02c605741168ec11caa4dac75b8477079617dc2fe820926db081c1df536b9ba61ca439387250aa629ac1118a42a6d304a4095812d1b2635dc9b3c04500f54d96394808d072d4d8e394936181120e5a432d35b0dae1b3c32c83250e451da63b48864a6b74d549ad535f877e0e4a9aac74326a94d769ac8dd2a6b72a543a28a90a6b31ca4393935780c6049a9aac74b15254d4e39286a8a68b4d143ed531f86da160c98f476b8ed621f29a8c0ef05fd1f0e44287c2a69b1bcc9a6534f8e0a1044287534d853a0b1a9a5c1ab00594d261b380d5268f1bb414f8333058d4d1644487c0a687136c27a486d90da1b2a40bc87b102d4d0604c83bea67f0d0c99ec82d10721f8a99dc813104b222441253398d9620a443d886ca66f143c99ac813103f222440f53338e520d641ad82ab04554cc615c932f8f921dac40d84f495032a043a28a7ca64b4c9437547c590f61f12996c33907714cae3848510a65313742ab53278a62169a992c0270052177a991c58300ea06340a95321836608aa98fc18b00ea054a972c6df0da24b9298ec36d0e794c6e340857508da129a98cc4d909e54c5e009802908054c56988931380ca069c115424b834e092c1134c5787a211c262ac06707a211da628c6f306520da41624c4f989e314431b864318ad314662d863918a9313e6298c510c7a313a1aec72906ca0d72988c72906b9148e0b485230b411f9644087e4a61f0dac39e530d80ae108c3888420a6171fcc984c8610f214c1e21193058c221864375530386c60a7c16241ab835206ac375530180ae108297fc57b09594bf60af85a0905f220441752fb8af612c297cc087011a065a97bc7291775293e527836516f94bd6344873ca5e716d426a52f18e4a1ca45da52ef8fda2204405447180ce11c269fcd3f0aa63512975c06707964baa976c05708860f2421152eb891211c20f0c1e103a200b2974c58306e61cf2973c6e10da64b961b692e38b061cf2970c1ad044d20fe442883ea5bf15ec39e52dd8dd21b6c19181f305fd4b6e22e8558a54f189496c44cb8996023a443c889110d139e05d812089cb1394273802ca54b4a9c952860924414b660d681f6a5af162496ac4dd0aa9312e25b84bb1895) (ReplayFast.packedGroup 6 0xe4c0b181670d4a4ea40dd8abf0d2a07cc5d5423d8dc61b5c3928729047a4bc447c83b526be4f4c0b193af05fe07cc5d88bab0d424f2a1dac8f9046627441da823d1b7e4ea46aa8d5b84e636ea6aac72f0d9e1b8c36f872b0e4a1ca40fc82011b6e0b142fc93c3155d2afe6ca8dc50dc61b5c39287291b760bfc16b8b0c91f30ed411e92f10d9e1b8c36f872b0e4a1ca455f8dc711f208141058db70bf22ea40df8aaf18a20c645bb8aef87022c3247ccdc70e4a1ca447c82330e5e1b3c3718dc516022ddc1168dbf15de381c1698db7058a36ec11c93e3155e35e46aa4aef8e4a08cc39488f91b8e3714580822d1b7e1b8c36b8b0d15de07e417d4b01a5e21cbc36786e30dae1c943948381161a0bec0fc8201058a1c8c557830d17652afe978872f0d9e1b8c36b87250e524d7c55f82fd161a2c045bb83811b4e39cc183830b05ae2abc5d98e19058a07f43914b018e4a1ca447c87270e5e4f5a55fd2f10d9e1b7c39587250e52081410585f917521d245bb833706522ecc5578d5b17610ed611e92f10d9e1b8c36f86d70e561c943948abf16024d7c9b593a51cb60ed45bb8381161a0c0c18c81fb04062abc6fa85f9278706fc5d443b584664dcc71b935f1b46396c9b5872f0e4a1ca418e83bb161a05641da82db03f638429d2d36b0e4a1ca497893c316ee0cdc9d253c38e4a1ca41418bb0a6d708cc9b9935f25e21cbc37186d70e4a1ca41db82fd16ee2c341c08e5b1c7a39cc1d0823727aa377a580cdc3047a2afc1378dc6957f08cc4e88abf1b7e370c11a82371b6e355402393a914221b8c36b872916020e441c993531ce3059c17f4b018e4a1ca447c8e70957f1c9439488f90e5e1c9c091c16302464ebc1c98345830e0efa11ec72f0d9e1b8c36b8725068a1f6c44487b7157e4f7c9b5935f27a64f0417f82c703e64f8403187270e52058c09193d303e64f0c9e0872f0e5a1b3c36f872b0e4a07040fc820102ae17e4350806903762c049e4823d037e339c34a8cee847b086c11e4b018e4a2c0467981bf04854f963a58d08a7c71b3c36f872b036e08d42fc82011b854f863508a10a7bf4ea455f53dd852a0ada55fcabf1b8e08cc9b9821b1c794dce0319372a7b71c8c57f53d582b24e2c6b653d38e524f460b18396a6d708cc4e8821b1b7d2afe11987250e52086c55f838506f226dc5f6936b045a36fa9d5c335076d4dae39289b706ee08cc371872926be4f546288b01045a1b3c36f872b0e4a367c6f882db05aa06fc7068e3b19e6080c2fc4abf84360ddc39787270dc61b5c392872926d60df455f93db00c64d7c17e93d716454dae10d837727a24d7c9ed4abf8e4a2afc18e832527552afe39293d316d90d1637186d70e4a0d141bb821b068e0a6414a93db26be4f441be8abf27ba07ec9b5830316454f769af80630e5e1b3c39386e30dae1c9439482fd16462a941dc82c702b202b40934abf8dc61b5c3928abf26d6314417e8aa4957f1cbc36786e30e4a2afc591831905894f6e11987250e5221946df53d9887a017601b805c95ef18e45f54aef84661cbc36786e30dbe1b5c39587251b6e08d411c8dc31aaa4f6416293db05f607cc10087231ba217e46bc8aef15ee18e457f4d799b8a08cc3978725037e0ad45ee8d79271e0ee29edcdc50e5e1c945918aa507720ad49c78d78a7b31b3c36f872b0e4a082c2fc93d916462d6c0df936aa7b30c7418c8abf037e2f72703c3770e5e0edc6e281f905a636ea6adc1bf0c86381a1dac219076a4e2c6ad8d67047237d29ebc3b902b2061c09153d58e4a1cbc36786d727aa0edc1038d090e461d2c68553d580c61cbc39387250e52081419b83bb1a160564091818f0e9a337a9e9cb23066e1d0c5b553d18dc61b5c3928b6d05fa0c741928bed0e9e342a1a2c21b06894d7e0b0935ea79b018c393872927994f3e03187270e5200c40198d6d1b0e4f36056813b02494dae18e8329154939c639783bf1ce24daa9e4c72f0e5a1c9c394806302c64f0409193c307264f24034818702ad4f260b1935f27821cbc36786e30dae1c9439493c907560e5c16382ff03e62bf43508af727971a540dd53c982c61cbc6b3938b275e0efa9e1c16326be1b8c36b87250e5209fc50893af072e4f0c17f53c785320e141a1538f81224e3a3c2c78511061dba6e6cdbf0cca373269fcd3f1a394f16135826d1c194f0e0f986a0a6a71ca41c881f326a54f060569358a6cf02240459366a7734ee49dfc7250d494ebe39493aea77309fc50853b3852a4eca6add3b91ab6358a9dec7270e4a391c62a8e44a77700c403753b9847608dc6f853b78f4e4ed643a8770a75b027c05293aca7670adc9a28342a76322243ed53af87260c741cb53ada6b236ea9d5cbeb0e862fb23dfc72517c61efc34a8beca7531ca419a93a89ab708d46ad53a986460e421d6c7290dc61b5c0ae83ad05fe0e5a755ce250c123aaa9d3c8830ef51d663ac876d00bd4e963a18bb294af1b2c52b883ca73b011c03d4a11837609c49ce49d9831e0efa4e7c9cf13b206fc50853a38d22287a5d7c7290e4a2ebc3488baa8fe321d43f8422980c21c9c3928228a7430f1c285841aa73f009c118539d837635349c2c27b1c214dbe0188058a6bf018c9b74d4d837609dc9af938513a235340dd539b8f1e038a9ccc09f014a4d646df539780b20004071539580ce)) (q (ReplayFast.packedGroup 6 0xdfc0b94df5969e058c13a8e189ab700c40198d5f279a35f26aacd5b006a35546f4c7ed1102373e3b680589af309f472a4d5b82c6356c18281fb1b9e35e26adcb3d19fe058c6fa8d5b1b9f09d46fe4d5b82c633fc59e8df5059e0424091808d0e4a06940fb81fd1bd2373c33286a51ab537d671e82d51c7537a639386df0dae1c9462a8dd18d4a18a26e7ce9705aa39f26bccb3d1c7607ec6f84d5599fe058c1678d551b9e0b5459e808b0e4e1c9413a8e3b1c8e4ef410184770a1639441e08d789b9f023404587270e4a3a5c62a84771d2a00ac1e0850b272207da6bcc4370829355659e81090246058c6aa866504fa38f26adcea11c160b540fd8e8c9aab2cf467f81630e4a35543548b3d0c024e843128e9504ea39126aacea104ea395267fcb4f02c64d7c6ce8da7167a09d46cf4bed8b56130a5f1c7250c2e1aa25a7c16326be2f8c13c8b4e8f271dd43c9939697bb1a946f44b4f97ba4d7c0b186e30dae0794181815902ca022c3938729279e377c74d80590eda1dc43b9888110ea21843c587a719e6038c0748b4f013e16345f64b098e4e1ca45a7837d161133ce3d4879101161c9c39480e301d2027c2c48bed824a04a40ba4bdd97ba058c9af8be384f2369a5eec16301161c9c392872905b64f3c02c876f11061dec13682731cb638f49b98b6b046208cc6b6802700da04a40924bb19cb60b6c6d14bab814a0cfc16d8111151e2ea65f2879a96ef1c943948df5270638da5b6c2e5104d2c8e0d38b228feb1f9c3fa4b6b80c21c94394824904591e16019812b00b61e140644b5b814602846dd935f1b392d2e394937c967b01943ae4b238e4a1ca40328245045d2c369db817295ef2bdc3d44b018e8633da55fc6df0dae1c9455f4af780b621843b94aef80da016c552d3b50ef92a3e05280e2951713742c4855695071ca40b183928fbb22143ee4a7b82e6038c535cbe50f4d298e40887e70f012926030809304a64e7251dc37d27651dae3b5881a904f1ca41d58390902b221441347bf889613421dac88510290e6e14a82b8847b0a541a14123847a0ed40918a3b07361efc72d826b1c7a1d741368e18948b1a9475048f9846238f23dfd35f14761cbc393872b0e4a1ca43df88f914c629141dd8159024e4e2c013823104c923e651d872f0dc61b5c395830305fa1d740fd831d04c223e23dfca3b0e5e1b8c36b872b073223e4524830305fa1d743df4a4987321c943948b0115de4bc2522c7250e5229aa47cc7250e522914547837d14910e6e09183b5047a0e6c47c8dba8737371c51d872f0e4a1ca43ae8a7b03e60e6c5228a8f06fa292418e83b68737370c6e3872f0d9e1b5c395872504c207ec0fe81d51b8a0edc3918dd107362f7457b8be294f7370c6e3872f0e561c943948a6304c207ec6e283b7073629ae5808b7694c71c943948b23148923e61da81230e5e07949d588f894771cbc395872500ca018413288b291f30ed46e181231b8e1c9439488f925e22ddc1c0839b161a0c8c6e248f98246371c37186d716020c8c17d4123876a048c9dc8dc28f7f07ec13041238e5e1c9c394806302450ed611e86e30dae1c9439483b50f7e23e49af93d302c64ebc1c982ff050e07cc54586a127962a0a47cc23d0f7e0ed439387250e5223e41c88397050e05ac5358dcf0b1e162c531853314e523e611e83b50d9e1b5c39288f9050e0eac4e88a8b1b7e356c10081f30e463744541863d151923e611e83b50dc61b5c394839302ce23e49d482fe91f31ca41c9808b26a61d740dd87db84ee36fa3dfc3b50d9e1b8c36f86d70e561c943948a8f050e34241c8839302c6059c47c8a7b05fd0ed61da86cf0dc61b7c36b872b0e4a1f6c6e38a3b050e2c043df837d1a1223e417d8a7b83f208040f98dd10bf233fc31b8cf291f31b3c36f872b0e4a081410583251ba217e4685864319e51efe1da87db1b8e28ec1438b010dc61b5c3df81f305f6082c47c8dd08f7f1c9435087bf1ba528ee3ed8dc7076a1b3c37186df0dae1cac3928a8f06fa0e145248a3b063a2a2c17d81f9040207cc6e885f9150618dc53d47db876a1b8c36b872526be1f6c0ff8303154a2c041438b23951e0e1451d4b018e4a2c041bc838517d92c063928b6d06fa2c8a552c7db04163a7c47c87250e921d4c68448f98e4a1b7c36782050e56082c2fc88f903fe1b5c5ee8be90c6e2afc5f148f9850e0cdc5458a7b0c862a323edd35f00c61cbc393872927ae1b8c36b82fd076a1b3c36f872b0e4a1f6c5918be917da0e146d38e7305ae38640fc82010e4617e474f8beb0c862f723edc6e30dae0bf41da87250fb60df41bc8b6c8fb71b8c36b82fd076a1b3c3928da711f228ec3ed820703aa1c8c74f8b5b16d6190c5b447db8e4e1c945a58e730e5e1b3c37182c51bfa2a9415a82b3061a0d0c5b587db0a8a222459e8aaf90264d0a47cce730e5e1b3c37186d70e4a0b5c183830b1c3207e410082c527b50ed639786cf0dc61b5c392872925e229141438bb116ee0ed447c935f16020bf458683811b4e39cc16b83071c322abc0fc82c496031ca43928bb125e21b3c37186df0dae1cac0ff820504160c0c2fc8b0d17520e0474f863717562afe352862a91f34bc436786df0e561c943948dc707022c3447c820504160c946e885f91766190c5d448f99b8e2c046e243b58e521c945d892f10722) (q (ReplayFast.packedGroup 6 0x154c6d6416d82da09d413b8e9516b63a820b6cb3d1c7a39145ad8b7a821f043c0b647b596f633ca0b6c10b0ef6108459e87910f6a05b43edd3bf04ee06ea3dac42102162cf43c8816704ea1c9c3928e951d3631542a98e968f234ef42a98e4c82171dec2108b3d277e042c3ed8dd28217042c087c16b19fd042e3938c93021e1c94394810b172e2e6c6ad93bf0ef605b40dd86911731042e649810f1ab62f8c085879102d61ed44f38da68f23324c6ad93bf0ef6108459e816d037609dc3c880a51b3d042e6498d5b277e042c67f816b0f21324e0ae8cfe821f356c5f193bf0ef6108459e810f1abe103439386d70e4a1b84293816d192606ea087cd5b17c64efc2108b3d021e1e446afc16b19e51e462108b3d0ef6022c393872502da06ec13b8d9f1c9a142c2a980e51c8e1e4423b886107820f2c3f9841508623902530c17314c22a3a6adcbe3277e108459e816719e5326613b8e3c992709dc6cf8e4d0a16324c34f8c989aab142c0724cff97c64efc2108b3d19e738f413b8ea097c74efc2108bdd967a2dea5d8cddd025636025bec4790979048e2108b3d0ef6048c6e68dd296f709d46bc4a45a76a203a442c4210ef61c944428dc3148a396c0b3816b1a9a368c73486a917c62d6c05286011cda398421b850b01ca4c2c20c4b5b8e4a3552522c421167a221413a8e3691f3029443a939a910b108459e87250d4a353473e826f1c79108639286a50842059c3d9c88504f61eca442ce3304f23a82210c4211b3a4efc13d8db48f6b057c0b58dde884323e43da8421148921ae442886b0d952916392827b148910863da842101be1c941d6827b17b923e613c87b4904f112426a47b58e4a209c2108dd901be0eb43d9c27d1c31108639487b511f210843d98b5b059e0e449df8e33050e022c3928729045a09dc7064b5b8f661ed447c8421275a1dec6dd872514f604b46af8b6b1c1a09dc413c6a51c651ece47c87718e4a1a9450844218e521ecc16783910e5e05bc21093a9077d10863d982d7059e05ac3bd808d104e371474280a516b637e401a819b27261db43b8888110ea1d5c3c587a7001a03940bb83c10a0a142c2d58e791d0211242104b5b964609cc71d48f98f6a1dec47c8b5b04da2dec6e38e5b014a2a3c53d878b025204b44408cff1ada1db402d8a49006a37f25bdc27916b705bc06f877b02da38646798d5f1ca22d6a47cc16f01be1dec0b687b511f2386416a8cf31abe39445d8877b1b763864706833f1c2a1cbc1dd872916fa0cec3a18b7a99e71dec6dd87b501161c94394812d02e6279c3d4833f10c238343bf822d046600c40364bb196d62d6e13a8e0c93cf02945ad811091f305bc3bd872f0e5a0b6c47c815319e60eec5b582731c7923e616d88f901be33fc5d847b581be1ca41cc87b5059e0e444f382db19e633fc47c8bb19ab600c401a8d6d1bfa29241368bb09ab71dec6e380a5011a022c393872500b61db444087570f16003407283c10a0a11dc74b83c5078e3a4474a8445084123e604587250e5206640d088f899ff05bc06f877b02da1c9c2158cff1d32359c74884311d2a14646ad4cff886a33fc6bec5191d29359e3bd8dc7014a05bc06f816d0112359c072878b11021de43d18d7d02ea16a42678479093a4eec6b64d7d8112022c095812d1b0e35b4022849d00f9359e39385051ab716c42cf4cf38ef61ca4167839105b6371c052816f01be05b4393812919e605d43d388750ee21e3c02f80e50a0a167c67f85b11d3133fe215808d086a10ec74a8e9107921082679c72f0e5a05bc3bd81530e520b3c1c882db1b8e029406f816d01121c9c2d4859f0a0a03943c588810eda017c21585191d2a10c421a8e911d3212742674b5b8e4e1e6c3cc887511061e3c3d280e502ea14145a7c5a90b3d279e1cc87290f6a0b3c1c8816f0ef61cbc3968e1905aa0de41c08e1513ce2c26081815093cf1dec6dd872913ce04ac0818d7c8f6b1dec58487b31b762a3c3c588810eda1ed49c98dec8f6b02240458059005e00c46af8a4900f6384412693c48f671dec13687b31b861ed46db8b2304e636fa3dac77b0e4a066c3c9827b106a374c3da8cf28f6709b45a78a8f0f1622043b687b326de359a3d9ca8f0f2221843d9878b11021db4392827300b209ec001803516b633ce0f68b778c021aa25adce551646382a584cb090e5e1cb40b7877b02a62d3e5a78a8f0f1622043b6879110c21ecc392805904da09cc13d8003006a2ddc0f68b6b0c021aa472a4b4f8ef609b41398dc316d636fa584c72f0e5a05bc3bd81530252022c39387251b760294547878b0f1e220443a876d0f3604440898b091c4a315423a8229092638847148e1d086a0172584c5531c5a05ac1bd8e188ef7022c39386e30dae1c94394935f02c605940ac8b4f19fe1dec73983031c3238b46ec8d5b1bea38349b982310466009c092812916b60e7c5848e1119e62dac4308d5f0efe01b25adcd5b02e629ec3d48b5b10c235f43bf93cd00da357a739cb3d02c639cc71e8b3d0e4a09f43528e549cfb09d41358e5a9ce7058c392827504ee2912703c75502e91dee5a7816502c61dec7168e9b167a09d47264d558c4a1aa23bdcb4f02b2058c04587270e4a1ca46aa8e191bb2356c6fa8e0d26e608c41198027024a04a470388830ef601b46af8e5196d609bc7084e078f4a) (ReplayFast.packedGroup 6 0xb32162c6f305891c8e376872286bf1ca41af435b8e520d6a1abc72906ad139e03184e68243018c090411f80c6047a092c063024915be393856e884b015c212442780ae109a68cc6f3260534561e893009a23015496c4cff82163512679c10b1a7532f60858d329933042c6944c93821634625f1c10b1a292f760858d48976b096c39e4b0d961a01625d8c0a3025604425d7c5db00592eb6340873c96db1f1c3ddc8670f75053e342873c829b053c39d814c96d70dbc344826096471a2425349e985b62a3a4f3c75102ed10a602b842893a3168c2d284e90ad90eb604c84d083831e3c37186d703824d7c1d641c18f1e1ca40e089d10721201e3f3880683831ca43c786d70dc6070417f8167072627464f4828713a107064f3878f0e520eac1c9816b038227a45918b6b13a208cc0858d1d1a4234fc6928d11014a00ec096806d022628163bc879791021e5a4f4c10b1a5209cc69649e78f1e2db46ce8bad0f1e2db439483ab072605ac6ca89e70382365c397872d0e4e2dac0a98d53025a27a43a48a04975b09cc6cf4b9b847600ec0364b998142038a59ec4c3157f1d4c0bb4a8381424e32093c725024d29ee0ad808e8f1300ac204475d8e96332223bc09b011d049e55f86a0824721843c4410b88ee049c3ae810b1732049c59e8725024636fc13b86a51ba51d769df8d4c875b2a0c9e983ab05fd049e23b810b0e4e1b8c36b87250e520e4c1cb8399059e2e6c031935f2702049c1d682ff0252009c04f83ab04621d7453d4b9b824636ec13d93bf1ba523e635984be88ef4efc23b8b5b04ee11dc47c4b998e5e1cb43938729173129ee6cf8a7b1bb911de9df8bdd08ed2e660319381024e006c0568b97811e024c04b81569727016c20a8a6b843a1db247cc12302161c9c39287291b8e38f4031939f024d212e9c487ee8247048c9df8a110f1d1f6e30587b590d6212a3c7d3bf08ee2cf43da475da78a09cc70841238eba048c59e805502161ca453581c107260e5c1cc82cf05e24efc0dd82770216392c6ee8d9f013602940478a7b00c204b46b1478b8ea233223aec123167a042c3938a6b0f1623e49df81bb0eba1e3c2d3478b94d610d43ed878a91f329ac091810b0e520e5c17882cf07260e640e08377167a1c9447c8b9694d7048c59e93bf0f6923e613b8b931b3e23e43d347ed94d605da3c5c12302161ca41cb82f1059e2cf46cf8a8f0eb31d643c546e1814a3552116c7590fd9048e23b872902160e4c1d59365045a1c9c39286e1173238a404d8123277e023c71281bb00ca25ec3328e0c97332e6423b46e188ee042c0e0822d0e5a1c9c39284b30dc216f45cc8dd91c5a16ac6608cbd0d4a32fc34881ba97330ddc392827b172f1a945ad4b939bba202e2d581768fff026c34c47b38fde1e4644187fe8d330194047447580ce11d223bd3bf0f6508b6442822d0e4e042c2d384770d324efc5ad8b3d0f1f14645cb4699845a042c9df869914221b8639385a70dc61b5c3948393072e0eac28e82fe8d3311dc11687270216169c4428d7c82db05b420a447788ee221434c8b3d277e2d6c6a68c988d3311dc44293bf172511de116810b110a11dc34c93bf16b609dc370477b85e20e5a370cb3d0e4e1b842d1469988ee042c393822d0b461e4459e8885277e2d6c3c78885045a1c9c08585a70a0a168c2d48477086a4efc5ad83c7082a1fb4440880b098612f423e845d167a1c9413b86991ac626dc0498b7a88ef221408593bf16b611dc3bd4b8d8e4e1c94188477b8e5209dc13d87b30726383471483ab00ca026c9b2808e88ef22149df8b5b171a1dec13b84768ef708b4393810b0b4e14142d185a9110a10349df8b5b086a1b5c36f863308322e643f6810d11021e8c3bd4477881a1c9c39287291d56182403384771c1a00ac1184b99975e106497784c2971b10d4442840d277e2d6c36b86df0c661c9c116810b0b4616a42d38505078e10543f688810f46202c26184bd08ba2e34086877b84f61dea5c6c7250e522ed434a8b8c972f09dc7224b9397262d6a5c6c72917192e4e1389384971b2ebc5d64b7b80aa023a530c43b09791e4603387270e4a11dc1e5801f08ea1cac091808f01264bea370c5b11c9508b69df822d1d821b843aec2771c991b86032875d04f638b2116c22d277e1b8413b8b5a8ef7042c3948e19072607041cc81731bb1048e03387270e4a048a370c2750459048e04d812308ed08b639287270ef631549df810b0dae1ca4370888516b608b459e87911c7a0e5c1c98d4d059e0bc41cc81c11b3e149c6ee80a50a1629ec0868b8d0d3e2e4a116ca61277e22145ad877b00ce042c3928729045a1ecc138827b07260a1c7084b5b83763a82530d3bf1caa09ec7064885a77e2f749df83770f651e6601880708ef7154c9df8eb70f1e01943bd478f84ee391a3bdc75d04f63892349c3c7084310d420b4123803e023a087c5bb09a9042e210877b0e4e1c94085810f1b9631545ad8122821f042c2108b7b021d05b6002805a821f043c0858421167a1ca49df816d02ce06ec13b8ddd1b3e4e6434981130f361e6443a88830f1e1e94530469388422cf49df810b02da06ec13b8ddd110a4ef4087808901161c9c0948bb1025a358c52480451be201f401a847900b21db444087fd08ca1a4c34f8cc8821f042c210810f16f705740b649e79b62)))) (q (q (ReplayFast.packedGroup 6 0x18c07c80fd029950ce010808b01e614e447e8533286550de39d83bea86b1d2c47d54338e9a23ca841d08302624032a18c12b025a3f9a864d175209a04bc86451bfa09a04b48df542fa7b22a04071542d809201faa15c6bf0d8a143aa14c1b103661baaa13d3ad06e601f2a12c5b30b49508e04d84d2a843066c3ab4e0d87923832a0fc3c70c12106aa0ec6090831506e23983110aea4eeaa0cc093049201faa0bc163282b0d4c08f54138cc208aaa08c097281f0574047540d812e502e0af808ea8130914a03c1a7044d50160ae838ea807470c92f926f02ba0ebc1c753ff8e864ffaa00c6470c8630aa9ffc74b1a05308e31e86410c72308a9fec74b0e8630e29fdd3f927f61d143a48beea7f734343a98bf2a7f31d2c3a1874f17e124fe2e185ec92334fe448c83e7127d4fe61f483e312494fde23e847b1fd14fd604c80911fdd4fce21a8e6108314fc6018847d00dd4fbe2a98460a7db18940fb53eb814a04429f4ca45097d4f9e05080a51fb14f8e3ad876ea7c3180c20b53df8a424f6e0b080b301e54f5e28c8426a7ab0a741b882c6a79f0d4c11353cd8a5214bc201425984b24f2e049807ea4a3087c3489250a7930e241528356a78b160c03c815686670ccc16353c38b8217a29dfc4d909e920de41b883ca77b035416353bb89d215a29dcc0ad023d4ede04a84d2a7670f44211440b8d8e17b2200c401002e102a9d6c09500fd4eae024849327530f2c20153a58db217e29cfc7cb056d4e7637385fca7370a7c9885399876a20fc2f386c509e54e5e2718502a7230cac166538d81de4e2e38a8526a70b0da439e5383853a0b229c0c3fd0bf94df69a2839aa6d71c5407782fca6cb173c33a535f831e0ee29a9c57508da159a9a3c5772643046c2b453078ba600b2981c829102e13d2979c3ed0fd62032978c5d30ba200b2977c3650e7906360c6817d011d4b863dd87e0a5b3173c2fc52a7852a0d1a760c287076d3ade2e1866a9d570cdc3914ea189b6156274fc35327a13a6e0308091011d3a662c1931f06da023c03081529d2f15d42b64e958792111498047b58f6a18326ddc1731b7601b2748c04900f93a361e384371cd13a160af8099011d39f69b487789cf3175433a4e738afa055a736c037086239a620b8e6194d6016a72dc5710af60484009807c9cab0584059811e9ca31a2425745618ac2139a726c5d50d49392e0368dbb02e9391e05c829f023d39161cf8b0c9c830b6c0714e3d89d215c42cc85669c7714740794db18cfe36c271bc11f26fe02ec2b34e33806a016a5d7c5dd175d188630e86210dd538b639e8259051d38a62c0873c87ab0f541e986ea9c4b0f3c20143b387661cf2710c8290aa938763dd823e9c330e745864e11853a0b12706c4470845382e3a889ba87630ec439e4e07806210ec2408dfd80b62a940374df98d0219ea22dd36908b537d62e785f694f7014c53d4df187322c326a2ca4904ba35126f6c09304a60a3a6efc33f022137761c5808e9bb30e9c1474dd382d6023a6e6c6a70d4a372e2ea867a9b8f0f0c20a4dc584660a3a6e1c16700a6023a6dfc17500de36ee9d387a49b6f0f3c2034db585ae2a3a6d8c5cf0cf536b603680c91b4f1e1c3be4da38baa18ba6cfd3b702e936566ca87729b3b0a541a04d97890201ba6cac7a91b0f381c0b9476181ca4c243b04d818792100a6bec6ed0e7935e62d884d49adb04a406e4ba981ca2ea40894d6782461d826b1c23300fd357e0d581e29ab74ed402d4d538792108a131c5f50429097e131873904bd35261e48447080d0516023809104b6051403d4d458292052c39e4d3f8bea101a69dc82310d134ce9b48a8e976b01b4444c8610ef9220e9da805e910304ac0198b0c90f7025424e807e90eb0f242034873828a051c39e43cf879e0f34375425d808e0974252807e90e309745da486f846601ea436c05915022a3a433c4a50e7921869da8058860300c458642f985f21b74180485f80ae4c1a3c2c0a30f09216602b847690a7042c69f484d90f621b2420c87b109920e643d88408ebf21d43af47fd90ea214a3e9c8750fa51e1e43a87868eaf22043ab47e991021ff23e5c7e90f9520b641c882c904720e4411481b9072206a3fdc8390ff5215e433885e909f219c427480990ce20223fcc8670ff1210e43388428ecf22243b348499112216241bc88910911f9e3f38856906b1f9c41b48118fce20422e5c8350b95215641a88548faf20d43eb47af906a1eba419c86110651f5643087d48f5321843d4475b91061d6a3f5c8830fd51eb644187ac8d9721cc365486990e21b2a41dc86f0d951d9e43486ca8b9720ec2e5400d8ece00323b1c76300191d863b0800c8ebf1d7c006475b8eb600323abc757001934b61b193469a530194990424b80ca092a692c09925e5020e030808280ff018403f45f98dde17e2164c6f305910b2e37982ca9a430154953447380ce11ca33bc7250ced07de02a81f684630194118422780ca089a115c0650455347603292e0845f019411743598e520d622b4c7270ad119ee392867a8ad71c9c2b5456d8e4e15b22b3c7270acd108e02b842281e7014c079407d80c201f203dc06100f5020603080808bef1bbc2fb45ff8dde17fa2fdc6ef0bf517f637785fc8a071bc428146798e4a19e233ec7250cf919d63928674858f1bcc16342cd8de6) (ReplayFast.packedGroup 6 0x26c6303860925a5234648a871f0e421c64046808700ae0154029801f001e15342a285390b4a450426a92971f9a4b0c46882f905fe1964152840707264ad41cc803708620c4ca23805a922b26c419c913b13261d5448a513b8e8e1d2448449b1a8da26c446b874711d126c604685390b4a44ec391870b28e251cc20889b0a8e71534a37547192e61d1c4b049b193621d1c4c3546f92661d1c490513b80ae0154029928b22760b5c916546d8e1e1c8aa35c00f003a1a1434481e2a78b0dcc9e254698aee1cf2a33d0970735517e841839aa73b1a1c0ee939d058950d602a8053053a0bfaa19c5cd0c5d34ee32c840692030f9c91148dd92421d5448048db8e0a34ec9a748d1919e234c46884110caa2372468c8d1119e015c00f800f0cb2236c20383e72555450602a8053279248dc94b82d722814f2604384d482db1dcc3f9843502d94ea633886730c514e7e54080e8a67f1b9437481b4a5c708c411582a524eb0d941ac4a05825e154c6cb8a05241d498e25e8d5b9ab6203a929d1ab086a46ba928c49324430f2c238520f814604bc089520780f601fc8f4c36725c545be2a98114a2d702940735169812204dc03d516787b21baa8b2c56318ad45660268501081144c6124911d835a08aa88bc13b27712ea6052812b1751441e09e93b8a1e7065426485bca1db19b482ec3d908e506360c68ff6a07f0d849e445e38f821f2c3b3887f0bc61c7281ec72906c21cf2806c3e72007170c2f34ffb8d821b0c9984ff78afa16f26e5c3e50c8e179a6dec15d0d3106ee39286a1037526260a98151008a01fa4a7c5cd129d0fee2fc85f7009e4ea21f8c3f107f600b24bbc0490105258e03380651b9523ce7ae92130862485246cc751132122369cf88468d6f0184032868703ba099a12fc06100ca0a1c0e9825e8d571aac35b943511f91ade355854b11e61d4447d46ab911a152c35546b180ce019436c870b28a91aae44690c911b2518c19a943301ee022c03288b91146258c2bd89bb0d5625fc3e29453072e270c352925113691aae45c89bb0af64324451829900ca008c031810d12ee26d410f916921da0b5c16a915b22d607dc355916f0c2e08048b886b122cd1aae0328063043e36f435b86ab22ce1f841d385c30e7a1a144d049778af622e403380610022019401180631b621a04a2989a125fe19ec37884c50baa1cf449889af0cbe0da431d88c503c606fc8ac496381ee022c033806100ca018c4a4806b12c6087c4da8db112ee25fc086900b1fee0b541cb900c92ef26844a4808b00c2009400887c512b610241cb89c307d20e1482e496381ee022c030806520763fec16a839720792236a31888d1c15253e32885f6928f231406288a2915f0da4162488d8a72223445748d5817e13d2457c9630ea225b2452c06700c615dc2b5488d911a0db419a808b072e50f244dc70b0e45223628288d9066a03dc045802300c6226c2d0888d0e1607dc1cb8947115e24f41c288d5021a229249ed27522620b5c910488d8a8a2232457d17b21e60b5c8b2488d81ee0cd446c889b111a1c8c45785050116168449e8947928e25dc2c78994928f16243a8897c927b03dc03080651246251c49e9207046e08e4907820723d1251e0329117046e08e488e8207220d24f603282d7249608dc11c9263040e47d2491d05720060b5c81c48af804619540fb488d8a0a022c2d0829900c622bc44688a9115a043426d858922f6155c87982d5267d226ea19808b00ce018c44d88b593a215aa44dc3350a0a51943e288d90e120a6403080250022019439b857528ce100c45a8923115e226c4a7893d07c601ac26c945f207e087c4c448b58aea1f1419a850528ca519c3a888b512b2494c4a354678cba1c8a929c085004a004403284cf080624bc1f184b50436494aa32c08b00ce018c36d85a50add2366a3288d90ea2238aa32d4630a96239aa31c7430e9626faa30c193077d514e03380651b62018401280110d02514a928c38524a1517e03380651b6219ec4c285bf07d25176434945b903613caa2cc81b10d1515e2c184aca8ab1a9c33e5081a12a42040968fe4a8a712bc25684c5080d514642187c6a89f075412f544d85260ae2864c36d00c2018c864544ba12204b47ee544984fe0ddc1dd54398b8617a2a19c08b072e1e3a8bac74b133943262be818f02a51f1603380630ae61f1284bc7c910364efa841c7cb10391f16271856c81ef512c04594332872425ca2483970732008404580f300c2019403180f70a72228c4738299219245d48b5900d06861f7c3e29083017e03d41de8f2500620164143877311721f5411c82bb0629420e07e9082a37f161c2ab51758042022c0798067021a25fc71e8e0aa193018403190c922ea03d48df40f7867203dc451544ba12e0084045944b01e5183e30786eaa89714e407dc9130e92270a07bc0fb01ee420aa24d0972866008404580f30a7251223f0c21f068e19a442b87e09c17382c4c8544991ce0e144e154319086179a8a5c8570cd126061c2891691ab26041c288d4a193018403190c8a10701840319019a032420a84bc021011603cc299874d0e96263280cd431212e04bc80c5083a106452aa23c7d70ee94e163799384a88b21843d3544389aa12b2a20c03100b650fe5528798a87b061c1dc543b80c2018c39b873902a603d40aa543980c2)) (q (ReplayFast.packedGroup 6 0x137c270803503364f8c9c94d898a7e100a4abc4f700ae438421580871af113de215808709ee10d421b895721d235e4875495789ee10ac4ab93c9086a36248674973a47643124abc42b09ee10c44ab843517c60abc0438055003e003c4b985b1216e43642d985af213a14fc69f9475080e42ac39e85e1006a066c9c9876f0ee61eb43d481c7038a05d40bb82b1046604a41cc807b06ea3fbc096823921120d3485e497392ae2f8c87390db0b7616dc84f89ad08f2126c244897321ca422c1e389970aa2159c23084fd100234fc9da9393215926b604384d092e711e424e8ff112d304b469d44f789ee10ac043853312d2002ca3e49699de2254e02a8eeb04da082c77744f79df64cd402985b11df251ec29f842b0016007c0078407085a10cc2a58ee50ed6104432984f68ed725bc3a1897289ef26b44a989690a12143427b876b0e394cd6a448efa855f10ac04385a911a20abc99a947d89aa3be299ac5a9266951de2178fb2a66b0abc215808709aa4cd2a37c5cd0bf14cd646892d382063e6a318c74713810abe3188103055d18c6468842b010e4b4c318843726371354874463191a210ac0438057263518b631886d90c594c6e26a90dea5a70abc468842b279236266c4923b80aa09b485b514f8f5a1dbc02c4d89841643124abc01f001e1bc437784071b110abe468842b010e0abc26a90ce855f0abc21581e90a9e14044ab5011a02210f4218928ca02349ec21b928292af015c21588d12792146e9448515886249fa157c8d10856255c02a8053003e006c007801d0a0a14b48088431086e450473f92972432449c93f92990a3614542038d3f0bc217c48f986eb006a4e4c0cd876d0ede4da43d680e501d2071c05282cf05b60ac48bc82af06a249ca69fc01f001e34fa8a0c42b279144a60a4807aa023015c9e492889dcf023400d800f027a441c1b180dc9cd3491c11b925e9b4f13fc39e4d3b8062222403748918262224267fccff229e04bc80e4cff826204ac80849b1a6d2038a4a2c6ef0e7a1a144a240078bc2141402b89b1046633fc02b876d0ede4da43d680e50002001c05081c5215126c602b89b10eda33fe9c99387215126c602b801d26d2039407480a1014a0b6c84390d304e64f3c85d49a98d1201e425848d1897607a446847b38f6611824d2c3c708c1265e046801b024247a49ab496b89b613cc40988252762155c0958bb102e60dec1a04965811a0e941ca4957811a1c9c2d18cfe928724b47748ec5025a3b9a496c92d1d9604bc78d492d826204ac7644915837e17ba468c74d137122460378da7019507a646889150e4222440f485450856015c00f800f125a3e5c69d9486925b10ac00f800f086a10b4a41490da90e3e5a0f4c891122a18d446886550cb207a448685450a7224b425d894d12c2260c4c384d907ce17049a785e7107e2082496c01f001e10ac203805700aa014c4ab899b135225ac1f3841122660b5c911490da8ee235a0f4c5390a8a245432c865511221c7c390805500a60bfc14881e9129a25844c1898709b224b20f4c8d103d222443aa890909762432496c5c111b524969f1805a923f015c7cb84331f3d002e02b800a923b0c94a36400b9dfa10cc77a40038016000c73448dd80ae014c78c84331e2122f602b8f4708663d02448c1e90a9a23720f4c3370a8a23440f487230e16450496989b10a9a24a20f4c65903d1104e01b833380b60fb43f5876e83d3195429c81e9017e19742098925132e2594199895088271974209892d03d214e405f865d0826262c00f800f080e18d44ab88d1096a0f9c27d88191026210c40f88910b82179a448c969128613649a783e711a212cc04685e7201a50ac4d28435263616847da441391a207a432e80bf0c6a1d44490894d130614e41f3896109b213dc40c88131086207c2f3942b086a52020f4c65d03d2234400f800f28de34eca3d433389b24d3c99a93be83d30e64468871900a60ccc019854d020e061c0f48891117a016c20987730faa0c5245ec8d100ae015400f800f086a10ec69d9222912300cc38c805700a6007c00780590ee61f5418a831305ae19642038413086a10ec8994413923a031444841e9866615344688057003e003c0f4864f080e521ca3741e9866600cca3e8053020e061c29c854d11a2015ca44928b225210d4050891d00b6247c44889290eda104c0628757117a07a491d88cea91302342d25487886a10ec93d5485859a081c1db547d8a72023402a85a524350cce32e86ed011a014c00f800f28fa247429c8107030e224406288bd24760da419982cd0dd21b8c72394870cb252142038f9d1f2a3c8c2d08919025e3a5c2ba8ed5092e1cf2a43c08d010e01540078f691e3a16840978ecf00fa01ec2ba8870a90b233c046805305ae169478b547d8a7251f2a41cd3b1f2951f6a3e9481811a007c00785a51a763ed2a3fc575270951f6468808d00ae10b42d28fbea8f7015ca3d84350876435aa3dc0571dea10b477954798ea226f2a3bc4bb11c151d600f800f0be6101aa39c811288f12f43a884bea86b1c3c1908722a5a7015c96492c7087e3efa964c43508663f4a91ec6870e7948ee387831b286939b61e18e6ca45b22349e15141811a1c342d2513b8fd60faa726c62f1c9a18c24d8c05700aa180435389b1247648b4301923c936326c496386052591) (q (ReplayFast.packedGroup 6 0x9cc9234973847601c24b4c5bb2791257e2ca800b00ae49ec08190d68b2b10d42188007001610ac04380570b2a257c84a851a92bf002c218843700aa040c85990dd041609b485f49538b2220d43ca459580a644840819074801710ac043801f001e257c4a984030a0216540058435086e25a4874400b8856007c00784030a02021c0058ef912d314fc26745958856007c0078953080614044af8595000e021c029853f0a5a041426789691dca3ba49358ef892d3015421a90ee92a716540818479000e257c2ca842b055e161c046808700aa2f8c6b690c10af641c44a98973086e43a485c90eb091212742dd8ff321421cf44b4826d04f2423486390d506960ec414793c51c6d25ce23c80551df23bac77e84890c0e3bdc9d083c70fde1e44231827b0cc21a9477f49538b2a254c2ca800712be35b402a820b12e641ec24e90c5216d41ee02a8fdf20e709b47f1497388f241c4105850b00aa25cc244820920f642bc8539073272607ac9cf507b806201541368059214a1dbc11d93a700e141ce86190a7274229ac9c9507180a63b9421b907b20e2082c839507180a601541369070a18335b44af859508560154860843721a64f24877d0b70416431613690c4a1a7021c98d50c1a7923be26b6c95f086a165421989531df9257e2ca805712be35b486f80571dea10fc773d0e300aa015c85a826d041643026b6c1030b2925e634a860a92bf1654003842b2282040c2db805719e60abc875873d0b76007c007909b12be36224bac08d00364d5c1b3812092bf015c77a85a90b0e023423c8489093a3fac0188969210e257c71b81291b7d257e02b808706c20d941a5828f21a609bc860459588560abc0438057003e003c4ba859521d635b42018479093a257c866905109aa015c7cb8cbd0b76470c39e8ee712d245da4afc5950856007c0078d6d080612248758975197a0abc003858700a625e47788f0b1f32142c9e4873d1dce14cc791856b0aa6257a4bcc0070b2a10ac0438053086e25e489590958a1650ac26a4979a12a1654215801f001e35b42018489080e43ac4ba8cbd055e001c2c38053279250ac39e84110a163b9c89290ef0ad6154c3298978a85714cc2a5876aa12b1654215808700a613542dd81069adb165421580870a0235b408790949adb014c0b781068b2b015c2ca85011de2433421a90ce8b2b001c215805500a635b42ca8f9b224e486421b850b253234fc8f9803500b21db410e936901d2039400481eb083516560038d6d085625d42c384351de2040479e85ab0b7a32f40298f0b0a1642f415789610e7a3b9c29c8f23131e029407287430f2a20d42ca4d6d800e015c86692890202470c2d580571f2e35b48e153e38e861d2c4de4975997a10ac157800700ae007c007873709fe100c2bd84990aea123c4cb942b27c64334944928722ee154c08089750b56470aa15ccbd0e6e007c00784ff08060abc2ba8997091e12642bd8f9b1de23e647918553020225d42d58f3ca7c732f439b842b003e003c27f8403055e15d44cb848f0b06126439d80070b0e015c029801b086a10dc8679127252245e494c80dd0a16154c69f82c512be1ba436e8526a66b11e43cc52d399e61cf2940cead08763a8a935c5ab0a16258291dc1bf057a44a6a2885eea1d7021c873c49b09a124464dc82831221439611d88890f31436e2bd8402a1773ca484ec365023d376623f846092af021c007912892a30154136826b1eb10abe00f800f0de21bbc203400792ae001c15789510b6237624a8c2af000e25446ecc1031f3925460038957055e4274215808700aa16bc4a8842d020614fc65e8f5d1a623e5485e873d04e609e41368f711f263e0c123c2471bb12e3602a801f171a07024a8c007055e4b4a49bcfc508fe3b7a48cc919126e0f944a8509d855e001c02b81031f2d0abe4ab8007213a0aba84fc0870916134284ec43108760f7402b909d0b62427a84ec0570206146a157c10b12ae001c157842b00ae0154029801f001e42742d885b30b5e42ec081853f21b6101c85e86ef0e7a3b9c6b69289224e45e490c8437014a4a6469f91f3006a43860cd93930eda4da43ab840f01c935b600f800f0856101c2f0805700aa006c21a843f251a485469f91f1006a066c9c9876f0ee61eb43d481c702ea0ac46b650dba90e49fa85ec01f001e101c3428402a177015c08190ada38a10d48e150aba39e10d48e8509da13a040c08091c6a13b015c84e909f82064a2a84ec42b086a42742db853f213d42a6105926aa13f427c0819280a13f042c00f800f080e100c377868508f2127439e81031dce45ec4b49056a13b040c94b508b9b3e4e4a844d27f0b624a0283bc74f131d255e15784f783d213864c7874b1315001e157805709ee255c86f84e1000e3bee49d84df896e262a003c2af09ee015c77a895721be10fc87190cd0e4213844c7843b28f6015485a80070a5a0ff44b084df1305001e02b8ef5087e438c390947b00a641dc02a90b50856007c007854f1a7e001c20344e189ee015c77a895721be10fc871947b1b16438402a90b517c60abc2158087003e003c2d985af213614fc69f9475080e42a439e85e1006a066c9c9876f0ee61eb43d481c7038a05d40bb82b1046604a41cc837500f63fac0968239210e0d3485d44df8df61c7443c8877107e207ca15850f0bd6) (ReplayFast.packedGroup 6 0x34ec70f873c9213001c09481a3087e2084098805712124144834820b104534ee00f800f0aea281627f840292130d3412d81a31212021c007807d00f61a24046801b024215d402b8cf309264a0439e4909810e003c03e807b0d12023400d81210aea015c679842b094e0abc39e482380ae006c136827904e6499ca0b9242904304ac02b805522c245dc8c7820b04da45ca1a6c25b0346001c02b842b010e0154007873b069a16f44108909025204ac502843b104633fc8b0807b049e09cc8b64a0580ae419c0a0918c93d321f400349098346001c1a685a910fb00cc6b648238e72015c00f800f12ea05042b1905f25fe3622410c25b0e760d342de85870e72068c00380bf0856023400f801b001e01a4098882106ce05349ab856325fe281421d8d890262015c954847d1a7520860d1853f0a66152c44a88971142136437d850f1042208c1da887d0e3a10f498c4899928a22621a6c25b154a0d340d180070066023402b805500a601643b693690f2e24249159139231a2e6409593eb110227a4167833d07320e3c9514909928a0cd419d907712110d360d1805700aa05041a69067206a10fc834820b04da411a1a5c08d06960e3a552c007017e014c083434d800e04c40d18033011a015c02a801b1ada25149158a05023e0d344cf4a0580aa015c915801d06ce0dcc113899f84e6495a0a0c08d010e006c0078141213a01ea12dc42b010e096c26a4861806621824cdcaa5270d259626c88da91cb09ec139925a84b7068c0038033288a096a161c5b71edd096e2d481a3000e023402b8055003605d4094813104b640d467f811f05860d34139904085870234094801b00ae001c0d1825b19fe04842b8813100a63ffc0508055206a4144019842b058643ac82f843d20d2427c104906500b240b41e294210ed90b0e02b8d7125a5096e0958129011a021c00d800f00fa15ec24e848d04b60b0c0908087001e01f4246857b00ae33cc47286d30b62159a472c087001e01f42bd842b1edd0b0e02b8cf3085637247b7425b810e04a4007807b025600cc046805700aa014c00d824f04b60d9408f918b22ae45b48c2916121e20f149c980a10af21dba0d1c057000e3e5c0d181051e820b0c2d4805700a63c4405080e517ca1e9c69c8cf3011a021c007817511ca04a4098812b1db63ca403e807b1cb64bd24a2c5ab11a12446098806e916f021c007824d00f515e60d0875a87c300e403742dd807204bc0654139811a006c09c834b023d0b6600f800f0af2436a0d1c057116e3ef41618f97000e10ac0468087003e006c007853f020a068c2d785710af615f47df8121080611c403e8f291f5e3eec76d80411409068e00380571f2e0b0c2d48f41116e239469c8cf30856021c00785bd0e7a161c85e8faf034604a40988edb00fa1a2403d41a3800e010402b80531e220b0c2d480a100aa3d8c0ba87a70f0e2f940658b9909b20f8416c82dd0a1e208443581a30ebd239602b80531e22028402a8f63011a23940ba87a70f4a2f949c48b991c820b3c7d283a5071e0cf41a58bb11e51239602b81311db6023404380570036003c094812b217601ea470c1311b7d22de16180571f2e22dc2db854b00ae3f0402a8f6300a63c44679842b010e134423c88e50c8e19244cd8323128a244447048e580ae3f0402a8f6300a63c4469c8cf3137219144cf83230d0a239439e891185b625947d248b78586015c7cb842b27c60c8c02b8721010e13442bd80531e2201547b18d3919e6239416d8fa504163e2445b907b0e7922de04683a5071e24441b288b692bf1b9428142c3a282015c7cb833b00ae3ef47cb81051e8241d4005c1e911a21382003c007010e10ac26a82c30016015c4af8f971f2a10b47cd50758b56138277acf3f1e8a10b47a04eeb80ae3ba67748faf1f7a10e47e04ee99de63edc2168fce92bf0b0c0058eea8f0310b47b345959f0e10b47c640078586002c00387810b29255e1058f3a8f033bac2dd81031dd1165600382c30016015c7cb8f951e7a10b42dd8f9a800f1654161800b000e10ac02b895f197a34c47788f971f2a10b41e18f9b0b6e3bd43c08ed51ede255c0a4836f20e91e063c08087003600f413c827309a23e4c7b8847900de04a409694171e45091e04382469deb015c7cb80531e16142c3fa841b0c0218243538fa092bf0b0c02b895f02063bd27b7cf6f0e7941ee0438057003a13443448681045609cc7bb4f6f810e12842684f1980ae0154388862e9dcf09b477349ad885626b2775c1031dd5257e00582c312be165277fc0531e1e3bde2168f149de710cca3b491988562462775d47b1df13b9e1398f6e9c6f014c787842f1e322f8e105826d1e11257e5f1842f12bd2f8e5f181031df92f8e136820b02063bba4afc1031de5165616180551eba040c775451b80aa349c64c8087003a1cf4268820b0d121a047ad822b12a10b0e02b80550b2a0b0c90a810321690b0e4af8037087a1654085808d00ae146c71b8ee70b5216dc2dd8ef717c6433473b873d1dfe41d41618d1906de441c4ab8d6d22ee04b482850758036003c838c53f01b93bfe0948d6c9def015c84d810323853b9e8a08e3792be10ec2ca80572512040c86f4d6d9b3e016228dc95f087a165428d8be38206015c773451b92be10ec2ca800b0856021c02b801d0a36134434486810456))))) (q (q (q (ReplayFast.packedGroup 6 0xb6c13684d50066028400f800f0b5216c429f8579069a100c23c88e11b263554837820b20950d36050834d17ca1e9c0ba813120c6082c822457982160b746c9834d9aaa42a495c42dd855e0b7216dc0cd027210c40038033021602842158055279216c429f85330a960b6c6c98d551c560b7491342db8b6216a400380a10272015416d9033244e04c422d8d5485b716c42d48007027210ac02a801f001e100c23c88e12072142c3b540cd8272001c019800b020a033416d85790b5e016421a843100aa489401980a1085602343b6876f26d21fa45218d5501ca0d3491b8505081e11e424985a1246216e62a884608b5f00cc2d780590b7209b421a803301421db49b480e5081e082ca1091ee8b7310dc21a80330142208a2d7c26d086a10dc104820524d915e621a84370b5e15e4104906c8b5f10dc21a8033014201542dc85af2472208e87092008b7310d4046902f27261db49b48d5501ca41ac28285a48b5f1c842158033014204c402c876d0ede4da452180e501961414278854e8af300cc02c848f8262365216dc435086e00cc0508055235e477c10490e1233d033621a8431020a10ac046801f003603342b8857b05b215f42d7812108e2474495a91872562142c2a98ba8819b14fc2d4842b086210d421b8105019a0b6c21a8437010e0154007820b2472477c43e8129026241b403d824904e6497216dc033010e015400f800f237649b4934920d080e34fc2f091ef2726066c6b6876f025204c43d6904910de0712066c53f020a10ac02a82db055e033216dc435086209b491240cd806601643b793a70b5210d4085842b00ae015400f800f080642f423c826d24a635b4488812b206e1cf40a091628017001c06688231f36247c45b8f830af2242423c80cd0856001c0298f0b0142208c7cd8139085a3e54005850b116e3e0c2dc878d14864e9c552891f00aa3d746988cbd010e0b6c85e8d3f1e9a066c3ad83c71f32123c24983b31daa371403842db80a63c2c05080551eba023404384f1019604a429f8197075e14b417c8f9305b6234a484c0cd0856001c0298f0b0142208c7cd8139085a3e5445b8f830b721e345218aa5123e34c465e801f001e100c20284f109fe17cc2fa83b31e9a00fc06581290a7e4be245bc05504da3d72005caa5019a208c0058f9a8b732a94066813910463e6c00380531e1602846aa800b9f3a16cc0054579807e081c7a6449180720284488877d17ca1d7c0f380e285bb43ac043800f093a133ca1382d90e79068e00f800f09462812066c0070066016409c8437086a001c019842b010e015c02a8053003a1db43b787e9274e0334808921d22564a6455285bb0142133c23c8489093a4a5482c83c708c601c42bc8661046608ac92640cd8eda4da43b78139086a001c02981a3154a208c89380a1019a0b742d98d55252d0b760038139086a014c89380a108560abc52193a70066023400f801b001e12442018405069a13c427f85f320aa032c16e81290b711246046801b08f21244247849320aa01bc094812f0b734be42dc9178819b001c09c843500a6449c050805524321dbc521876d006610ac00f800f25220f1ca10857923e6492469f85f509e213fc20280cb019a04a415888b728d612b2411c9091549096e94f92930cca492a0d1c76d26d204e421a8431000e014c89080a10346355484441a3827210c421a914124fd04e6215808700ae068c12d89450272521c08792888273068c0038057128a39dc12d803308560234043801b02724a3421f928921d616ec26784790932127482880590ede4e9c0378129025e4be48bb85b9a07a047a09cc007034600cc6e78945000e014c02b9123014210ac12d899f12d20ddc2dc8e7702de33cc043800f26d21e5c07182cf13d2497ca0183af067a208c39e813906ce0d948bb807b27d604bc82849e980ae01541369214933f251402b8055242a267c136925e933f2514003805300ae448c050842b04b625a473b8cf3011a021c1d78823032e04a44cf80e501c61414167838f06ce369c00f800f080e19642a7499f8346251402b842b000e00cc029912301421e349848a430ee6032c9c984f11a7e47c24b4c05700aa485413c926e869b021c00f800f00fa100c094834c80db08ec0364945820a096a484c42b12d12186430843b087a4b12430d2ab087e4aba411c087003e003c14786890d0e10121efc2050bf1096e0d1800700ae096c8e1890923720f7c4a282571046218402b8de319e610ac043843f23ae0b0c267482380ae208a4a2c057010e003c03f88239046218610591d887bf015c02990fb014201548d580330856007c007901d128a21843be806f08f208148ce939303361dbc3ad8a4307be032c8e784f10805251602b8055235604a467f894504f2472a4a2c01b00ae505c8da805500ae09cc8d5490980ae096c02a826d2355208e21f843d23ae12748e7434d89e2032a12dc25b1042068c1a689e8904316a44a2425b869a096c0d1800700ae4a24029805722720284019842b00b235b43b6876f0b524da452180e501961414278833b0a9d0d3612d8007010e015c02a800f025204c4095834d2456419c8c6807b104209244cf482180ae0154411922a869b006c094808d000e068c21d843f10420484098834d00ae10ac0438055001e242481a922300fa129402b805519e6) (ReplayFast.packedGroup 6 0x1f2061c4db09e5030601c88e0801b001c050800b027210ac02a801f001e041406682c3055e0b6c2ca80cb001a01a401c80c101861cdc16c84ff1a76100c69f899708f2160c496889900de3cdc7a18f350ef20f1ca1040c3800e04e40058105019a0b6c16180cb001a030403484b30856082c061853f09be15e42d740c3803e003c20190bd095903062198055117a3dac7e4847d0921003609c80070016033416182db019610cc2ca810500aa003479b8ecf1ed62084060820b1eb5030602a81051e6e028400d80c101ca2f9413789510f4e3d7c0ba81290256505c78e40c18856068c02a82af011a14142858f6904de3d7c2d2853f217a1cf443783a50725003600381390016033416182db019604141ef8139000e028400580cd05860b6c065810b0a66152c215801f001e14fc201847907c2103c2d4851b0f2a1eac5cc817503ce003406180c1065e22fa28dc4790b52204426084f78e961d144e043e18b5225bc27b80e4821704e4003800b019a0b0c16d80cb020a0284215801f001e042c282852d0a72100c23c83e1104203944c784f78f2a20443a584c087c310ac00f800f080611e40508f43117a0f1c69f8f35007e066c00687f5100e507c20d84631e92180433086a8821704e4003800b019a0b0c16d80cb020a042c1efc8bd04da255a14bc411130d042e00381390016033416182db019620844b0850b000e04e400580cd05860b6c065882109ed032e2ca842b020a007c007810b080e13c429f829707be0f847e28f45078e02841368f8d040a3d5401f94210f0609e413980cb1f521dac7bd43e188561654082810b003e003c203853f052e0f7c16e83e087bf01547b382dd1d9d0a5e007842b003e101423c840709e2028402a8039052e224479b4297801e10ac00f840508f2021c24884d51e89042e08280a10856015400f800f07be00e40858fc51ece3d141e38131092211e420184f101961e0c9b4875703ce2e62085c3df08560abc1ee8105104611e408580390142015428d8f371eb63d940988911078e22443be87790efe1e1c5f2875f0f2e1fa43d480c91aaa0a5c230826b12d5146e44b849180720284248891087bf1654215805507be0b7476783e1912610ac157810a87bf10ac05080551f8a3d9c76f83c707c23e341ef80e50f2a1fd420d860704163f3a1efc5950a0a142c7e683df034601547b382af003a14fc85e873d04ae21bc11382731ef50f8602a826d1ecd0f7e0d182af011a021c00785a103d2153c27e83fd0ada01fc0a0923c85b70b0c066842b00aa007c00782db07c2100c29f852d112a3d9c28d83e1001e10ac161801f080a11cc2e7867f0016082c1ef48958272137c49d89390a16234226fc4b509bd0f8621582c305b603340058105000e028409c805508f2124c44a889f11423d9c7a2813107c212463be8be501ca103c24848a1800e00e4066800b020a082c45e882111c1227e066800b02723b7c219820b1dc52256066800b020a16bc161849308f210ac16d80cd00aa15e4767889384da3b4a2bcc0cd000e015401c88e110423d9c28dc26d1f190b6e244882285870334005800702720b6c2bc82c30a36450243ec5270a9d146e08285af0b52146c1e18041135a11e4246805510fa3d6c2488ed290fb0154470826d1d9d146e02a851a8b5f015444f434b8b6e1cf2161c139019a0b6c005800700aa0b0c1a583c70a3610bc02080a100aa16bc7c28f5b1f1e39043c6875b033608247a545af80aa09b41378f5e869701541a542c3819a0b6c02a82c306973d941368f8a86930d2412542c380161654066857905b6001c04682c3074a0d2c2d7886f8e6a1ce4043800f06ca481a1a5c73b0e720414215808700aa12bc267853f0696146e7b0826d1f0d0d2e39c873b095e0e9428d83230695146e05f892d029a22541f18892858704e40058595019a15e416d800708560b0c9e48595020a16dc29f886f0e7a0f1c215801d135a11e47288681045621f4217851a913f3cdc44bc26d1e75146e02a8ee70a363daa43ec0551ec23cfc2488ed890df1cc43778d37095e2462161c42b00aa450416187819a4e09b46974595811a4ebc3c74579827203342bc82db04da16523b5c01b025204aca0b8f2c8b5f0c8c1c742db819a002c09c800705b6082c775457980aa1e047b042db841615e4085c42b0416041404384d109aa0b6c2db85b10a66152c344810a8af3351c2178d3685b7021c19a828e82172e34046808700360ec439e828f06e6095c1b2811f125a228444b889f0a1619247e940cd8016041409c8007085610c406682db0af2042c16e80a1010e4e1c3b693691aaa35e48e9457985b6033409c84370862001c019800b020a10ac02a8579236246a480a82091046464c23c820b21ca46922bcc2db0272001c019800b014215e421b81050416438410291a08af30b6c066800b0272001c2bc842b104611e408280a1010e1dac9c3876d26d235542d78d792041208e043801f001e362426745afa70e1dbc9d380330b5e01c23b5c437006602848de90e10412465a2d7c23301424e1c3b693691c821dbc9d384370066006c00e90e100de08dc094812f0b5e08248a991cd279e46da2d7d199232a505c8a2457985b604e421b8431000e00cc005810501424754870820923350d362db84d485b7033409c84370862001c005842b010e)) (q (ReplayFast.packedGroup 6 0x27027ffc74315e927a63a689e89ffb0d84152838906b12fae42288470f96206c5f582ba9ff307cc3174f8f83aa09825f5c6c909f1177e40d84fa87b30f642ef4bb597d61d345da4f8b960e1d1c5744f89a11e428c0968ff49f0f0f442394f6f8e524bba619c6430c8a30ca7b5c30916b93d6e18e82f89e970dac6be483990ba20e48014f3ba67a0d1a79acf0b0e8a1d0c6454f0b991a1d2c6474f099e121d143a38c729e1332343a88c769dff3bcc77dcce50e8a1d0c6704ce59de6338c3a58ce49de71d1c3a8874d1a192e665cc8eeb8e8e1d446844ed39da63b9e573874515d53b4e3a3875116093a863aa8ce099bb33745edc74d0e9e1d0c5ed4cdd99ba1d243aa8ce499bb2fcc3a38bd897d72fac3aa8cdc93531d3c4d44e5b9cb61d343a78aba9cb72ba43aa8ac29c831d3c5f444c7898e023a0bcc179011d38ee9a28d9c9c6f206c422494f87ee253a6e7c5cd0ca618a26e2c161016604826d4c8790f860ed415c86c909e9369e96b933b277d365604c84d49ac7193c2e68d629b130a1c0ea82689ac71c2c3144d3f82fe4cb269dc6910d36335a694c6910d363202675c02d055a337e27586ea9927136c750933b09e524f62c7893c97e31b3439e4bd78822182a5d4cbd70ea61d545d44bd797e21d1c3a28bd697e32fc43a88bda986b03149df4c2f87ce4c620efc3ff03be17f2616ca27018a322a4dcc9b90e8a1d0c68349b9a7ca342a27bc4f7137a1d0c4dc4c2982b2023a60fc7430e962c125f1cb8d0e8a1d2c5834bd599a61d146684bb58e9e2f525d4cce30e922f5a5ccccdf0e8a336a5c6cb050e862c0a577c0ad01b92a966f38ebd0b563ae2502c309000d27a63a18a0e93831d0c57549ad8ea228a24d4c7431589267e31b922c933705a471d49798dfe25e244cc6e7113115e6259857892e700ec4b94997886e3bca4c7c639280125d604d84d092d7057ca12496980622bba469c57711a507160b281c492af0dc49de4911807224424a8c583135125162bd945292771c34a32477b82ce1dea49cc637278524b60b58394923f0254a1349198e4e1ca49bf81630f1d227e14f889e921319fc9b246b786de1ada2b0c1650ac1238602381e291bb11d4239802b07ae4c8411748d3823615aa468c11b0ad21ba498848bf8a323a5245ec65d1d5522de0c78ff691430a9417d489f86c60d5a44cc35906be0d946944003800607b244bc6e70c5d22562e7867f0bf1224e16b80a101c600cc6c948918ee60162437c6e905fd219e14f836306b1208e04a8080904319c43514787809603723b5d29525421994926475f87d224fa2d7c7050df61c0468245958c8a18fc3248cea8af310d4430451b8a3630bc3478c348a371a543488c288a074c44122931489ff18dc32286431859137e6128c23183d12460188bb488bf138c2b443e18dd60f3c1efc5d900590ec61e49300874b0f1423d846085b70e5c1ca836126210b6630a8422855f010c21c85e507d907162b185a283470dbc9ce41418d02176c2358674827318b431482f70e2203ca036c167072900360d281f68017012403d400780a6003400581390282001c03681051e0501b6215808709aa10d4029810521f9001e16c814100a600340058139000e10ac16d8033086a01b423c81a3279240044cd8910834701b421581c50346127c16141c58856021c26a842b08620abc0298c9310ce0b0a036c42b086e10d40198053010e015400f800f099e0b0c8889143080a17842fa820b220a446c0cd93930ede4e9c3d6806d038a358c80042db82de0b640a0800d0272001c05f842b010e014c00f800f05b63b1c09883a5099e0b0c78a8403113213fc0ab43a5800e003402982db1d8e04c40b782d9028202fc21582dd11324f2478a42dd8b06055a16dc00d00a6345c16c8141192604e4215914105863c540d1882110ce3bea16cc141001a04e4215808705b20f7421884d51dfd0b660058141020a014c0068c930272001c215808700aa007416c8f051e063c3c16d8f15099e0b7423c84891d8e3c4c01c8131078e24443bc87970fd2118423185510cc225d478080a3022209cc19e82311e0d0b6e006805300aa3c140058be311b90b660298435086e45048a182d900a60154136911080db04c40364141801a002c09c800705b60e940a042af80a60abc6d443a5886e16ec0298055074a43d487f820b04da43da1d2c437086210ac02a8053074a0ec48869137041609b488c43b180a6324c02a82dd200a3fe4105826d1ff90e9601985a9026235b20a0c2db0b6216ec029800d1926002c09c80070856345c7818f17074a0d2c0a083b11d8d05060298c93010e003c16e942702823c3c23c848d1e020f0c78980a30256154c230845f02250ec6029800d05b604e400583a50b763c0c2db85a9000e00e409883b10466392a1d8c00d00a601547828d171926002c043826d1e120ec414743a580a60154782842b21d638da16dc053001a002c16d8f1511ba014c1d2820b1e110e96029805504da3c1216dc42b0272003416180530016001c02a801f001e00740198435086e450c888810521fa14fc20384031a7e178423c910503364e4c3b6876f0fd24e9c3d68911038a4004119820b2756446c89f8235078e118ca09911485b3082c88d42c380a63bfc21884352269079e2bf850282171b4c3668526819b10b47e640cb826e) (q (ReplayFast.packedGroup 6 0x331426c83e90b1e13cc40988250aae042486348d580ea063c2be83670b8629e44ab88d519260fa45368c9721422b8246ac367188a31045678bd30b1e1c0446a8b371d6f0e2418f83b894f329e4665484d80ea387461093fb031e0d9c2be811b214d20ae70e8c2127f631946448c3f0b86431c084811b18d62f4c22e92db105220ac42b8eb7043240fc5a0884d12ae2b4a863c075031e15f41b390a7a14e4c448638153002a506408183bea14313640df90a09c3b3bcc4dc93fb2096436c5e98e1d21c31d1465a4e1d8b8601d40c7857d06ce1c042c78f350e8a2a444ab8be3037e23545b7903f1ffa0e2410c81090776155c13f8e1d105523564268293105221a42ab881b0212235286dcee721af1d14663504b80ea32e46478d0d09b2458c2a48c3a8e071c043818b469df70cb41dc4ef38a9601d2775c2070e453b9e1b3811b06b20e2c1b390d700ea046c853932321b524e652b89389c4306247fb4c4d87ce2fea610c07506ce15f4394868b1af92f5608183b897a7136c26e8c648993132404746c38d8617a21efc5d707bd178e37e85e2969b2f4c1838b4c96b307340eb802c95d716b4701407580ea3bec03a8ef294f3324c62f488b94c612f241cc7e90ef11ee641c91408bc70a4c184876728ba178c43b82b70bca1c72365c7b917a901d6365807517aa1b2c03a87b98e8e1d4467b46cb8a8a14e4365475fa10613e2365ceeb1752412c36587b922da3b9c5cc8f09227e170c26d875f0e8a312464f8b5508ba38823afc5c3194629e45ac8c4d0e1206fc1498a570ebd1ee687086cb9dd62ea482583670b062e6478485c3184244fc26d93491da60ce40c383b9077e0ddc13f86cb0e8a29d464f8b55037e1c242c7884d0f7220a4445823f0aaa19943a046cb994629e45ac8aeb0e1206fc14987b90d96090c3e58069057602fc0ab4c2186ce2ea408d8c21263e1ba486b8359214e0e2c86d48d591aa0542775c5450a723baa5fcc3e907ce2fe2775cba920964d243a887471da63bac65b8c8d16e20a4c2e1870909b251741f3854d1871462e1f1931921de121a710c58f1c4138de71b893ea14342843af51738d161cf2870c07521c145b637680750aee1a2c81e5167a8b213e28b1c645201938864268e2095d72d64651916315d501de03b82dca20b0f9ca2e4d3b9a764414671516389ba213614987091099458608481508ff71fec4225157866e23428a9c6351135450e2c5858d192945062e186689843046c1b38c21268d441e24b8152a1ff4004188506b80ae023a241c45d0905324e22e83e90186324c40c810910ae41ac98850e1853e1bb41b3872906620b14163868b262a04fc39e50bb87aa10a2672ce370bdd01d677f8ce51e1242ec08d81090a9a2ea403a88dd06722e6487f88291056205c42b8659227e1c8c38580c3220e438285dc54d1752237467283670cb242ec36e8eaaa1ff44fc87f90eb0e8a3122883c745220d44fe6608745197d44de14984db266143c625b848280eb339478488dd00ea3bfc2a687510e8e31746648eeb21e230e2892c70522431364a2e511b8a72169203ac0751dfe14e41b3811b184330842d249578656255a88cc1d90bf5445625c84b517fd444619d8722a17742ec8539315002a00ac20185faa21b1b743914b09820a2c22883ccbf1892335c22e8666a20b1a3c66c50ff989a43ac66050fd87c64c6203ac11b0aee01d42b54d679ace032287bc5cd0bf543d643c871ca1e3136c1f184b508ba13cc24190ef90122062875c4db25b5439600a802b0805427622e909ca1c331341f18c1ca1bb0fcc2fe4b19861a2c6255dcabb06162a8285dc6e70ba6429a610c08b18412ad60308067010a510a54dcad3156a0c2c54d4933a17624ca86dc01d011d435e0318023214d2d9e37b86fd0df22d9a86ac5c50d1e19a2869c3b9040a0eea863c367214e05440aa8015031601fa862c15d02a10ab61ac835b00ca0aae15582ad0059430e031806102a92816257809509a924ce5ab830717b123a64748a05126543061e5847299cb43042a28ce4a1831d143a387430a8a338285fc64f113542f638981f30b9a194c31548a187120c7c45050bb86120c3458f50b9a60218ba610c16b2665253e342894e91bb1bbc342908c91a3195444d40758aee234446e868500e9223644686430c923082446ccef0c8e30c2361c6c3111942de022807aa16b51449e150b38d8e0aea2ecc7130bb21baa857c0452153024c03d41f58dca1b6c0fa50a784564c420fac1f50c6521761838a3e90831c4437543e18e260f82306c85d10821832852c6dd0c5d428e26c900d87ce4034850d45b1089427e26c8c96a13b0f8c649509589b60f9c279508d8e5247a24e0c9c11f1542260278406a0f70fa49cc5077812201ea83ac6cd0da218a2837c50b1fe141ae10c8eb6a0cb09b47ef505f818a2fac49f504b854a40fc1c4870f0642447417d45df8bbe2112824c70f06420bea823c2930e0e1d9a5ebc5c50d362f5a822c5ff0bf20ffc983504185260ada03ac3670aea046c46885690dca1ba498a83590bfa124c115815300ea00746de50398e260bfa81bc1b70bf13fe63898ff8a06b1594375407580ea06140a950338dda40f2810c047010540461498309056d23462bb836711a140061eb916685730ae42ef87c88ccf171434d8666890b01ac24249c18e9a) (ReplayFast.packedGroup 6 0x4ade0b2811e85d30bc417483bc8fdb1fb407152a98e8a28aa951c12d007601ba950c6870bed49e62e6864f0bf149b61e8842891af19fc46b51138b9a444a58bc33515670dac7604a9988da3a5a44fcddd0d32227a361c6c3162e0c3454c46c386160c2455940db81b60b3235fc6bf0d8549ae18e82fb05fe0854934c28d1b851e26027878903c5107e20f912d22d9499e02781e2a2470cc40ec910d058a1ce48915263a32a00b406882c6a4bf0d8c165522f83b2173489ec2c50e7217e220fc5d7083e18ba82ec6e520ba15b2897c7250d0235f2891d3a50e452f9e1b48be6a227194c2fc510f86d207645f350c788de159a505c7451415369e8ab83370cb250d4688820e862f0c5c9a64be7862e38425b2c72728fd2cbe0278cae965b12349db4b09a67a155a57bc55322b92a2e5b783071605264e5b28be7060e2bea4c5c159023d261e5958b2f165a369c59849838066028c0958113241a016a157c47b055d25e61e3841492c3028c08941b390ca089c0d9867487530ea439e494d8ce21a92490c095091a01f400b8470920319fc32d92d891af173c33b445f8ae6117a3fbc3b50fed18c632e891c803f001c3a69471000e007c003858d28f114ae16b886c8a0f15dc08d8367161113863388472864b043454542c389b2143a14bcaf702e507a621892b6803f07a43184007800e1382007c2950ecd001e2a68921000e003c29c8960800f001c02b805500a63c1488784370a56444a007c921000e07a402b80550a16151400790c70cb2261c931922e801f2534490805700aa007c0078983080e2402003c1e90b0e015c02a8053052e001c46b870f064a247417f898b0c6a195432c865d0dd20a444c3898312424e2c2e089610e0a1044283883b109e25e44c94007852e0b5c003854d12410a5e2a69123010e1354490801f001e0b0c2a28539080e25848638296a247497c48e88d70676023402b8053227a448c169912f072a15348ab8921130e498e31f898aa4bf021c02b8053003e003c32c865d0a56248426a91391e2210ec8998545080d14ae043865d09aa248432a89870cb2007c00782c30822101c2958960a4bb142c5c950c78b9a015c02a90c6a4af0f0c2094d8986d63622728c0791ca144a61b8912883bf1a240ef52538d0a4e028f7c44b12e946f62b891ee823315dc08c44ab86c646f2254c4ab0e6e12a202ec43b00b92e4e0b684352612039400480011725491e2eb9300a4870dbc0e982c4a47f03141cd4b29809a100a58ec23104cd2b160308067095d2ae603180670ad92aae5558b2906122b1254fca9f163a2ae291cc0eb05fd2c761848b1c953f0c341858a9ea46f1b6c36e80bc97e72dcc5f98307160d2aee4998aba95570c2c1868aaa96332c6454d5231829a4f6c083522d8e92244a913c6e70db20bf2906d3890edd311637b8c44a40f188c375520186da063c73951f7820608528f8c7130c5d1be62d786f8847f087c11f51ef8b324eea8f5d1f720b208e492651e98e520d9c47451d3882232e28e6c7cb10fe1c7266fc71119bd472e0318065262146de91f91eb047640ea657c067236d046608c8caea387087c1a051bf8112133a6cbc03d1b2d46f614f82c6a377058c9ab4957853e255a8dcc15302ae4f043c751b7879600b28dac0a101c9468601393590f1d42b61eb8470a13f1b942b64c458b5e31124b2c5c512c931ae8d08a9497a742b479e484997a6427c6354117822e15a2334c8490cd146c61e49194a35f266c08351ab85fe469605b86eaa343342c10f8bbaa33b4b1c96492d0a33710cc21f8f96a3331c5466f5197852a51728cac2a1054600b2896c2a7225921ee024887aa31f13a4853512d855200b25d5d17f249e487c93c8bab2259463694d85ab2391324626c8c90a2e713742c7934ea2db1c549a8514180f2515a894c0d50599441e9c6854ea1b702bc05886eaa1af1a0c392873c8e071bdc38150c78c9e1c2c3174179830a05e2728c5831ca1429e2bb8566a1434f741be8e3a995f13bc2b446f98df232ba825c743177140fe377868306e61c94474c57d0e79231e47488c69de71a0c392857d261d2c6658c871906122a6a773c7110c553ade604874518193906989889e9c6f44a415b4e1da26a3c3c21a91329b97170c6e54cc58dee1bec65b4cb38dee1bf45b84cada7b6054264bc6390c862be264ac74b1c8131363a58afc8cd708643354c458dfe32b2335c4590cd531060448394984311ec9314a6d8792109216ec2dd0a7e01d22f1c63b1a010b762f182dd0e3226e22f1c2dd0e961d0c61085e3189a2dc22f1c2dd0e323cd43a5874300ea30840c7857d06ce1ca462086e90daa0a7c39e8b050d16178c53684db1991310616e87191e6a1d2c3a18c21192a31145828c41199132564ab8c209927136c26c8c94989b01d40c783671d6d311608d8ee7218d310626d85e38b86178a610d3f905b9292e5ac82c490d31d3c3a58a4a90570fa462642dd90563bcc36a80750afa0d9c394917300ea14cc15286d505221ba403a857d06ce1ca49fd818f0e7a3cd453689b900ea063c2be83670b86412c38190d717a61d9c4348813105a13d405f82dd02a2128408491bf116d29b61b3811b220e15b2415ca6d105529e654881bf160529b6299807491ab30ec3a28c36909b38dc061482b9c3a30849fd882b109a23546598c591a16)))) (q (q (ReplayFast.packedGroup 6 0x3ae2449c8930a661bb437989c091271bcc4ee488f885628220c2cd1f074234ba073c9fd01ce061437686f1152e224c64580c5144e061c5f78a8b0a6e223a449c18501ce27f454b82b50a6e03f42998893158e061c9ce4ac78dda1bc49cf84bb2719224e6a08e031b5e07f44498e26952f1bcc3768b03152e1d4c5614a978dda1bcc58181930ea22ba24fec1850dda3282073c1850dda039c65046cf83123372073c53701ce061437686cf056a27f475c8e0501fa351c64b889d060e4e7c0c38bc293fb1b3c15a89fd152e10fc5048e02952f0c1437786ed186e30949cf84ff030e08540f98bc3060e2cca504c43d087e10dc75293e31d5927f64aa86ef0dda35046978d230d7230dc67a83e7086634dc9f18d38913b10d421d8b2a8d9f1bbc37686f315e62b2c58186451cb63ae20c2c1850de61b3c3a78ab70de61bb459d488f860a03f444e41858e960c3436786f117921d2c18686cf111e06145e7488f861a0c245924185817e1b3c18680c5111e1d2c18286d526d606145af488f8e661cd4861888e830b06144f548c7886a380244ec6cd0daa2b2417f46cf952e27f439a80e7060a0edc37786cd0daa064c0c88187118e4d4436786351846227456b8ac718c20314504489d8dde308c0f9889c8d9f1b3436a830526a2057407387330d9e1bb437886d316be018c012806713a2441c21186250c362b7656e8ec296bf1b3436a830526a20154a074add84e239aa56bc15d0da23c640474ac98dde1bb40f9865e918f27f439a80e7060a0edc0ae86d50de61d0c4638ac900c6019416d4ac981ce1cd418283b70322503a54bc9fd15071bb43788a818326153a4fec193030e14dc3a689fc93bb1d0c56e40e795ae14dc56482b501ce03f41679451152e07e46cc82d51bf5039e4ee8a8315920ad418286cd0daa03f464b80e703f20bfc59940e79a4636649c380a11502039a599c6ef0dda2ccc5af864516dd325e75c8e051b66351c05080e726121dcc0b6805d16574f947574b15886a3aba4eecac906122a0c4ee8d47270e1db49b4944301fa36ca4eecac9061a0c2456b82b513ba07e469193870eda4da4a2180fd1b31277618286d50de21bcc64b916d16562c540c389dc992f1bbc36686d50c8e19249a88b5c95db325c576863d15e12b266f5871b1b492b1e37786f328a62b1c31c8ac8a8a71bbc37986470c822bb26d2ca8301fa36926f5ca8315ae1bb43798b031bd63ae429b8acb1cb712ec2998ae89bd71bb437786f315e6191429b8aca967714cc72d4ad796762a0c07e8ad71b4b36cc6a3803300b22b663b6936923692b5e37986ed15b61bbc56b864315b12cee3768b3b19432c646d2818919412cee18683050de22cec6f583af284f1d2c5e74deb8d9a1b5407e82fc9b4b061c58c4a83950636941d780fd284e0ad418286cd0daa1bb437882070402366417f8deb16760b5c5a35427860a1b3436a86ed0de62b6c55b830b04020bfc54e4da5950603f418286cd0daa1bcc17e94271b4a2a72a13c6d5060a1b3417e86ed0de22cec5a38da584022a5a59dc309061a2cec58d80c5030e277a541c2010daa0c148b6820701fa514454b94530732369413c8deb1506366a6d2ce171b4a224c69a4a97a84e385c16b8da493bb2a5c06289dca8a714cc9ce545182ba0ebc1ca542785aa0b4c6cd4ca1a84e328297ec56325f9510e05080e683db066c0f6542b8e962802a13c75517a1509636382b6a8431d14639541f94d625e2a0cc48d282702542684a5794ae179aa01c745191d282e5058a0ea8031bb477f53e59d4e4f8e027938aa7932f2c3a58bc8a78b09ec1368e6ea77b124c20453b7893a3a429d7c5c1208d4e969d3806e942b1bbc37686f315e6031450a539d8dda3372545c6ed0de62a2a58cc6ed0de64e7254dcb1915362d041838bcaa73f1bb437886f318022b2c06289f4a73b2b6c37686f118ca0314501538d941a031463a538b8dde1bc443a4c798e8a33e24aac6ef0dda1bc463e8c8b0c8a3002460c75317c1227605f87330e6a430c37886f312aa227406288c098c31bbc3788c610c7a190c63c4c618dde1bc463d86391901251e05f87330e6a1bb437886f32186251c4ad4b978eaa328256ac7330e6a2e5a55cc7330da62ae42d049fd8de21bcc4fe8ad5018a31821a3c295043e0d1a760c3371d8138a637883731c514e0628c8d14a6cb0f5c2af8310a6b3195c1095349808a020a9a3c1d50d0e17e21f0d12d07c14d1639b873902a5282650f874714114cde2b8857d02414b0602393aca2934c6426c933686830e1414c8340a0174b04805812f22914cf63aa84c2a6671a142ff533186323842262c4c519b94b3e39a873302a14b06098900aa46b04c40959008a46719c41155229844e08ac255890903c50cce01b83c508fe0cca107c1f3041d453618e83bca127424c91992bf0c124b3a849d0932452180c91a50938c0e1814960500fa01e04bc095901aa01f403c098914ca0ff41fc7f55017a02e3f7a6d1c6a51b461a9a843d085025a426283fd09b025a421a80bd07f025a424a805d0170256402a996c9a1117206fc46253238e864c863a58a28a63f0294072531b814a044a98ac36d02a54c1e2b19220a5f33efc2a98fbaa5eb17d493352efa852089a96dc73d093625d296cc06b11714b5e22183b0a5a70f1c20b52c7811213421a1c2990685) (q (ReplayFast.packedGroup 6 0x1a0c17883952876455c96c88a2855b022c033802100ca018c15682db01e614e4374856f12fd0ab603380630e260b9417891f10dca15bc391897e838724ac1e380190c02022c01081c3055a118440087f10836105c282842f01e60bc41398f60855b0f1c30086350a6a200423186610273022c010806500c60ab416d86e70d4a04e20e1c92b00321804045802100c6070c2a082ad0a6e03ca2a0c01901160094010801100c6101c156852d01e514f638982f11c9914d61e3808b0042018c3f8841b0a0a03cc156c2f104e63c742a98f6883870f1c012801108c220043f884170856101c3e2854512fd0676300892b00ce0184012801100c618d47808ec71e2e3c4c2a983c7033a118440088030fe21e7420b920f085610bc7728f0f0a02101a0cecf1700ce3c4c0318f010aa601847638025002211e423f8f0f033a1014506897e833b019c78980611d8e0094008847908fe3c3c2028541081100664958065033a454c07f81c3003214f413a8f068033454c07f81c3004a1e3c045808500ce0184008806500c6165c3e28019055a3b447bc883313a216942ba8535099e10243d78f7a906701940338f7900c23b4401280110a8e101c2d888331ee90ab62cb87c500ce0184012801100c60cfc7648f2b055a151c20385b11e4e20ce254899712350ab6045911a8033165c3e280250f1e022c00c808500ce0044031883313a2169439d85750a6a0ab42678409132e23ba419c7c500ce0094008806500c6151c2b884070ada16c4374899706be23ba2cbc08b264e168a29ed15301fe070c032853d04ea3df229ec06700ca14f413a8f788a7b180413a93a10fe620cc984850b00ca018c78f80a50aa645ac50e83850b2d070e300806700c63e9c792853d1e1a070c7d5453d80ce3e9c0308ed7004a004443385470a7a101c2d889971f4612a448dc47f1235219e0338fa700c23b5c012878f01160214008806313a2168c2d285750f8a14d426784091f521ebe4cb847d1235070e052850b27421fcc98480e4833b06744e18335245906764e1892b00ce018403280630c6a2b1c462886711fa2b2c47380f7070a3c3476b8fa71e4a3dcc7c980a505ae0f1c7af8ad51e9e00ec0ce82390ec61ebc0e14ad580ca3dcc0308ed703f2074c7c2823711712b2e31a8aca958f2b1c565c713152d2b1e4738ac7154a244a563c381060e3e4a552ca8b15661aaa545c06500c62a2a54bc1f30c5e1b9c17d436580ca018c1b2835a95170d841ad4a6580ca018c1b1939a943b01940318f1f1e0e3df4425d3a1109645ba506c06700c615ac4fac085004a00442b887c50aea134c204845692df022c032806305c60b6a495c92b12de018c79480611db6022c5068739143a27d45458a6507252a2e50e80631e52018476d808b00ca4c44152839514cb4324451812d03263d0250ec0631e5201947bb8019004a00447d282ad067e23f2506c92b12de258c4da80651eee019c7dd86651b9a3f0a4b7c6350e164442495c92b14120cec4b74a09934218dc4dd49f593862684679808b00ce00940088063132227d44e885a30aea1f144a4840912b60fa47d749f580c63ca40338fbf25f216344bf897109d215ba4b7c6350e46008c358870f0d5207dc4afcfc30c0a3d8a495c9af133215344958645135525563429044928f1b6436e913c8aff1a142fb43fd8afe0ff44af9252914300a42768e97256e159a449c06500ce36c2447c267030b024c03e40c7818e039e37686f11e69031e44980c7061a0c2407388a1284e039c44980c7061222840c2874b168906160738893018e0c2406288a128560c1439a80e707720e240c2828706ee224c15a80c70612228413f80bf0e66055c967806902121d2c532888f171d228618280bf0a662a2c1d0c74d0e962d520c2c0e70e6a0c141df8893018e0c3418480bf284e1cd418283bf0a662a2c3a68b1e818f224c15a80e7060a02fc39986ef0e6a1bb437887310de6061406383bf17a22f845e58533018a2f644f681570a6e2f0c1f383a1008e228475293ab080e00ac47091410801228639a86ed077e2f0c25d8bee87432bac6ea40c791260ad437686f1018e319437886ed0a6631d429b8c011916255425d8eb9040e380a063c27f030a224c15a80e7060a02fc39986cd0e6a1bb406280c703f2041c1d08b1917a2055c96783b9050e01a408493db06ee299c4508b91111f090c970823c87430c1405f8107040e07e439986ef0da21b3439a86ed0de21bcc29985370a42147431783a102ae094c02388e10056101c4478aa513ba306a447c6ef0dda223c612859519e9223e37684ff186e0f9c44789971f5d0e863768a15141a27d450e863b1549031e44982b5018a031c0c280e71baa2c34691418581ce02fc1828893152e06141d092cf14120ad46ea839d1bf6058c4a386ed151625bc56a4a09830a1cd407380bf0e660c1454b83a102ae0e646f643a1817e2a2c58c4185952e224c15a80e70dda282456381850a6e15245cb4185860a02fc39986ef0e6a1bb43788a8b18ca329c58c8c0b02ae0f9c0238185087e10d444e8acb074237846a48de295971bbc3788e5d1a92397a563cdf30742375254bc893060e1bb45a385330eaa2d5a449c6ed0de6224c56d85330de61bb47c54a8b81de041a504cde5074239924fec6ef0da21b34376865f040218ca4eecd47162a) (ReplayFast.packedGroup 6 0x1a249744019855a14d41728019055a086c4d78913221e2822172c01904360ab41cc8535063218d417281d906ba085a172c21b141226ba156c21b0032299431a82ad11fa23dc89188f50c76153447742ad8032097c10d82e512260ab4485425f94ca097c35542e580320cbc00c83990436008c0fb80850c6a084c10a81d3051d0ab60458a65071e008c0fb806700ca018c31a833104260d7c0e988610e461c3435882e50b4e1aa484982ad254a154c1b288ac8437006431a821b0662226a1afc35f130223321afc37d06f223aa10dc63500320d7c532821b04be03ea10dc8e711fa021403286ab117218a4489837913760a3c141821b24810d7e53288fd06320a740f992430c5a47c410a821311721a342df85d504fe06dc4da823f043e19a43db433b80d6121a00cc01910ce0cec29a86350f5e225c31a889b06bd0df61be8381119521868c0860722bd0d7e29a86350f5e0d7c01181f7042a084c0db88bb01160e54430808500ce0194353828f04aa19e444c88fb11c626fc4618307147522ee3a489b2913318dc44c88c911fe26dc4d182950b8a1a3c0ea87e11175226603280630d2a45c413a918290c318d43d7808b06760d7c1c98861112e1c3c54b890f0a9a242c31f8902912f245c1af88ed01160e4c01180f7119a1c8c1c2870b0e1a0b940fb85a7120a24f448348618e9218d43d7833b06be2184464435f81160194031946d072a44341af4861867618d43d7808b072621843878a97137e15344d9863f1269218647f806700c2019407b88eb06f20c1c938926f223e49148268437078e02940188221124920ce31a843710c11ebe045806500c650d475587af0dba0b6a401d44b20f91ece8099145025e42421fccb6d047d088e34283f88033088c31a891d00310fe655a83f715890d96478821f12f50ab61fc86050c06481200cc803122600641b287b311720ab44d78893136a1a8c4dd868f05063e42401c01906ca1ecc45c82ad135e224c4da822300ca018c7fe88fd043e3ddc30186a31f010fe61fc925a86cb0ab4111801911260194031863506ca50d47fe8287136a26bc47e86a3137622e410f868f1f010fe6303920886cb0ab4111801906bb18d448e89af112626d404280610042004403280630d460a3c4dd86b70d0e4d1c1ae81d50c7e1a3c46288fd04ce17fc498873b06e60fdc1fc905d114603744ad897f018a0434847435d80ca018c152835c86b704bc80a42ad8446006431a85cd1ff1088e00c863504460ab42e6934710060d942e6889301160194031835b1515200e2e68803268e1aaa401c5cd268e0d96042828e855b02141568223051e18d411182ad00ca018c3d786ab074e0d9498842ad80321a1c449808b00c2019403186351b124d1c373835d071e0ab4419890a8447022c03280630c6a088c40182db0dba3aac433c9bb0e8a270a401c08b07291fbe73490508a8333fc83f4365855a1b7475589ae86b70b6c36e8dd08447006444980650c6a1fbc40188e7136a244c433835b11fa0de41118f7286b71fbc48988e711260184032806314ca0d6c1b28541118a1ce445c830728de07ec7b88ed5046e3e0a433c2ad135d200e00c87ef10ce200c156890a90cf0064449880310660ab600c88930d52008c0fb82ad12bd20ce35489ab1366237c4d3869107023eb2401c8930d4a358a156c60705591fbe030806515161aac343836b04c91ece0308065289d1ebe19a8aa48c53022c355838e8b2f1b7444b454180ca018c1af8899214914f67ee85e51fd10b9603380630db60b9449d45278b4a0b962b8856c80330b9400c8527141214d631a891c8a4f18d448e89ae85cb006449582ad0c0e26cc303874513550ab6353802303ee019c7b2806300ca3d6404581391eda180c4d3867d0dce0b6c13a8f5e833b019c032945482733d643328f6c8033022c0328063003204e436e871305b504e600c808b00ca018c31a8e4d027218a437382e4827318d4726819d055a04e406f80191256022c033801100ca008c6e686a50d0614d437482eb0a4e0e5429e83968a6b022c03285348a7b29948ab932d03c625c42858f568a6b018c172419d8032019c03186350a6a06742b786db0dca1ba4317896f0e46382a0cec0190a6a18d40ce87271256022c042806700ca018c4e885a50e6e15d438889f509a637344cb862d0c5224c4373896f0e4514d6045806700ca018c31a85710ada1b6c37286e90c5e0b960f982da833b1f1403380250022019403184091d2e1b6c37286291bf21a9209cc6011256022c0338061004a00440318635027206747638f13055a15443e282e50b4a15c42b686db0dca18a429a8f0f081225143524535878e10bc23f87b3082d0b963e2855100ce3c4c1e380611d8e009400880630a0a13a420d8e970fde10243c88dd91e1d0ab6495808b004a00442d185a70b2e14a429785b1080e265c498419d803218d428e819c838704b40ba419d8116019c010806301e616942d382f10ae2427c8f841398032019c03280630c6a04e478f8f791e0e3df42a982ac82730064033806100c618d40ce82ad02723b7476485531dc104e631a8019055a022c033802102723f1c0e180f30a72270c2c585331321070e31a853c827318d400c82ad011600840e1845d027203cc38982e505e247c42ea8723136904e6156808b0e2204e42ea89630c5e))) (q (ReplayFast.packedGroup 6 0x6c04782731fc2009c113828b07251f9600687fe8bb328241398fde83eb0a9c0fa85d8873b00d400682011fe6006421f805b16f61dcc04b828d0f520e740998fd6873b3f947ed800d0fca3f9c1ce880b02ee3fc42d489068fcb0bc4620413381be041a004c2751fc201943b6821d001a002400080a504f209bc7ef8fe31d8a251468881ff1fca0b3c5bd8133012e3f6a099c7730faa1db43f2839d1c320c4c099830e928b180431284211fd524ee02d843f126b08047f94913806a27423acc609082d0abe00e802f84023f7a00ec6010c1224d2006cec5055e00bc7f7801d1fd600347ef843b087e3fa47f98e0d0c2a187613d8ff4855f3b1430e8fdb005e3fbc1578ff10b56017c3b987770f5220444a247498ea62fb2388c811097918760068fdf02ba24ea00ec00d1fbe00747eb8167127504762168dc6803b00347ef811d0a1600747f8411d805e3fbc5c98ec4805f3b140068fdf005e3fcc30e8fe702ce058c7eb8fd9023a4c246da8fe5041641ca08ec02f1fe61dcc9c98fdd001a3f7c136811c8c3b00344db411d840e3f8a017c00d1fbe00bc7f5843704f23f9c3ac8ad4805f112408e8fed001a3f7c1578ff1011a022c6a88d4f04f63fd43a493d9272601647f48fdd005e3a541e492ed0e22145c30e86eb04da0aac1398fe328123f823a4c00d1fbe02243b68773105e1ea413c8fe702ba058c7ed8fd909aa154c2d481770e92164a08ec44907a200347ef82af0c6a35446a793b31a2a4c341398fe112263154a0d84e9023a26d6a14823092271754338862a8a7b122426842af801a3f7c00ec16b12750036545936915ae3f8c10081f903fe3fcc762801d1fca0abc0068fe71fe21dcc3d489131fb60e740bb880b0b523fbc04484d509a610ac224844f08f23fac7f4853d24ad244e0ad89b51549007654593691596059c0b18ad51fae4f9c7f5891301ca3fd400e93ec95af2a2c9b48acb04e23fd41358fe11a423fac54b8ad582ce058c0b58fd727ce35547f84a8b8eda3b14006c00d1fe607f4545400d9596017c9c984371fba3fac006862512263fd2552c15b02b22a947eb4acb92263fd40f986a6954300d47ee42af82d205ac0af8fd7055e3f6a51dc50b083128de22a810e855f2a847f38a3b12263fd47628a371fba00d443680591fb21db43b7816526d21fac7f880e901c6141428580091fd618942138e9524da11247f48fed055e3fba563d369154b2a3c7ec4aa19fc62a5e1378fe695174e4c7ee4a3b85aa07fc7f24a3782de037c0fd810692270224046827704fa09c47f08fe71fc636f40b381ff020d00760d68fe1034a3f74011801d146e18944c889131fd528de0d68a36930309dc7fa899113010bde17b86011a2228de4c08fe0943b059c07942f7886e0f1c17b4a0d8eee017a4fac01913e928261358fe313eb026c5bd49ed886e181c00149d183f23f724dfc6170d4d1e861e28462870f09cc4108fe0826704cc3d093b1254e1d0c1c349b784f23f7a4dac2d51fad26ce35c88ba934f015c4d38fdf04e609b47f08fe300ca504449d49a78a423f5c28289b3134e3fd24d9c0e926121dcc1388fe300ae26bc30d8ff3003209f4a088fe6935f07e47ee8201006a016c7f9842b087a108c1e48fe8934f189435349919d8a18947f586171fe600d421b805b0eda26441358fe29323025c7ed809b1fde02249b4821d006a18046a88d4f13223fac21a93f30842016c28280090ee61ea413a82771fce3fd430f862313463f5c28580e31fe20b3c49685a5073216a40bb49a385e203cc05a91a49323189413b8ff48f631ec402d498184ee24d21d5c3ab125925fe6a88d4f004e02e44bf86eb23321c440fb497f8c3e1a9a4bdc21d26d225c416782f101d23f5a4b8cd211a223fac3008617083225be21b8ff292c711247f7452782d619c429385a692bf16ac4a2cabf17d924f67ef893b84f23f9a49ac6a71fe908b63498435045924c604d8fef012e3f6c0448fe927ee017421d876d0eee1fa440883a5097a15442d485ab0b423fc2495c43705ef08b420b42ef85e23f9c17782f71aa2353c13a8fe1035a19c441090ff25c6187c81a491b889234523ffc26d04e63f8c3ff8fe0922f01546a88d4f272601647ee802f034a00dc01683cf1fd1244e6e9906e921f1ae4261490ba1763faa483c51d0b4924167f489038912430247fc2711fc523f62d885a491ef006435686af1fde21647f148f5a6fa08f2307c25310f5111e309860e85b3111c16c407386e601cc0ab48f1a0164202477c51f0a2e1baa476cbcb13da031456141178aee045a475cd5b1175239e1e193e091c73b0c75786091c5d237e0278408919b011406e48c980921bbc37888c89197013406e48c987964ef245dc47b097d1e76984879d0f524dea45cc8b90c0a181c75848b99c62180c70f48b581ba344a456c049271522664ee8433112f10fc69c4861801210523f0caa1146e06fc5a8455589b64c0c2aa47b78172047a3d7c32705f11ac601a886c8cd310d42168fb68c53152c29c859e8a8f005429ac02b080d121e2e2810d0fc10e0699782ba86fb07cc10a436587ba15fa00cd46300310d7e0628f8886bb1d344c243198e9e1d2c487401980320c6470543318e4e022c03380631169006601280190a9a14e498043198032009443385310a8e4c02172c36123950ab60c983b88437) (q (ReplayFast.packedGroup 6 0xc7eb8ec5040a3f749c9876d1aee4da413c8fe71aa2353c16782e705c203a40f689ed0a0a1804485420584da08147f1422d803e025c7f1826f1fce09ac7f082711fea09b47ef80031fae3b141778feb045a1db44bd85050a1625ac7f8422d803e4fd476280971fc608b4177c26f1fce09ac7f082711fea09b47ef801f010a3b1400d8d511a9e189469082eb05e642ec282891712f61db2017c29f24bd00762d992fc8007000c1ce8fde8007000c01782ef043a007c00e809b1fde000c2828ec5086a50744bc84191fea3fb43008386873b007c762839d00390bbe3b6801f003a026c7f780031d8a1484116c6271fd500767f19065000600bc762801d0eda4e4c272401d843a000c0778fe30a0a3b14138826b1fea25c47f040038036003407980031fc600741168fde803b41cc001c2ef1fd6006c00680f3059e007c762809b1fde10d42148fe705e23f7c02f876d1aee00740014429885226da177c01b001a03cc00f8ec501fa3a54275809d12623fb42928fe704f23f7c13e82ef1fe9149600d800d1d8a03cc00f8e9501fa13ac04e89311fda49b43008fe91fde01743b68d77059e0bc41768fdf04e607b413d8fe11fba3fd4a0483490ce20d4c28144eb80360034079801f010e35446a7809b08923f8c98084270ffe09bc2eb87130c3e3f7a017c5211fd5007e00f802f20c90abe2ad812080ab11e4231402f80aa00340178524845b0bc454b402f803e09fc47f89bf1fe9007e7f1802f00ae007c7f9800d040213ac7ef402f803e3fcc017801f045a091c30e422d9fd60abc7f785971fda08b47624627886a017a2cbc00d00ce2dec7ef827b1fea09cc4a68fe0872710d402d42af87263f7c00682af1fd6015c275c69904e63f82157c01f055e3fca1c9c935003f3b1400c84eb003e0064006860720d63faa00fc6271d8a015c7f584370726007c49443939d8a189c02b8feb086e01547ef80530c6a165c1c982cf0e260bfc1028fdd03da00d43d843938c4e015c02a8ec51fd610dc7ef80531fae0e4c7f282d7119e007e2a48537003d0e4e313866d00ae3b147f5843700a63f5c1d58ff1072628ea336c055127913ae2758fde8c4f0064006808e8c3f268c7f345259fe6006404744eb801a2dec1cec09b1fde07fc0fc839d1fb911962e785fc869b026451b4247848e3f8c7f989bf20c90b661e482d8848f3fcc6a88d4f0136119430086170c2a3b147ef8feb0cae0d347368fe9048e4b6a232cff3013608047ef86a31aa2353c22a84d109aa1a041a58247801a09e43ff82731fce091c7f04393886e1fcc3fa93090eee3554000805a85130e7c0bb40bd8ac6169a05bc7450b25006e0138d511a9e0e4c1448ff508ca07dc00d8fd7016a02dc292401b8042006c0068393011e02f47f5809f09d600346aa80e51fe214142d285b30b6202742ecc1ff026513ae1448ff5004e0e4c23281f70c2e3fcc05e8feb26121dcc762843700bd119615482cf05123fd405e8feb08ca0e4c04f8d511a9e10a47f1826b04de3f847f3866f05e20bcc3758fd701763f6476280e310da4c2401a877309cb3f7402f81fd12dd10a600681f903fe08047ee8ec51fe60e744fa8fee851302f47f5839304e23f8c1448fed078e08047628ff30c0624aa144c2711fc609dc7f0827d1fce02f423283930042009c006828903ee08049d483951d3e49a491b428988ca09dc7f0867304e23f8c13e8fe7072635446a782cf05520bc417986eb1fae02ec7ec81f91fba1ac476240bd88ca0e4c6a88d4f017a3fb42148ff504fa0a247f344298052009c9f686250cda0aa430f42898042006c00680bd1fda023c23283930052004c0138d511a9e09dc1388fe11fc619cca08842903ee189c0ff8289044e33ac4d18106885302f47f6846504ee3f8433983931aa2353c15482f3233207cc85d40bd8726027c27282cf05521e7c7f382f10bb23f5c05e8ff504ee09c47f08fe328123f74762803526b902f60148625085213ac4bf80bc8f3f0aa42328393005235446a7827d04ea3fd47f086250cde187e8cc84288bb33b14272839305e20aa40148021001a187c7f785d91fc20d4c4b180bd09d64c0230fc4e507260bc47eb82cf013e0b8c07193090ee612ac22c80290036008400684b30c3e3fd4312808f085226bc4d3809c8c3f11941c98013004e1a3413b827112123f847f182251276078c55044e588b211941c980290026006c0108027001a35446a781f727da175473c861b0c4e3fd4484867d0d021a0c7f98271044e3f8c15588f710b207e43758fef1fba3b14272843f006a23ac2048fe888cb0e4c00d8021001a11947fa827704e23f847f1911d0512023a232c39300360084013800d011e11941188fe104d63f8c351899113a11196010801b072600a40098d511a9e0aac23286a30a4b187c903446580520cf41c9809f001a02dc27780bb09d63f5c1888fd91fda1aa430086251fd6212c2d38ff087273f7c13d8ff50d4a3f7c1398fe104f23f9c1c983530052008400d8013055609ec7fa8027001a35446a7866f08ca3fc43cf84eb19d6149405e479f8a4e13bc2d344659fbe09cc7f0827b1fea19c47f6866104f23f9c1c983531fb20cf41368fe30042006ca088fdb0fca3fbc04f85ab0aa645bc3cf8807106a119c2328591078e4fdc2828e951fd50e4e7ef826d1fc6003401082791fce) (ReplayFast.packedGroup 6 0x1dcc9c98f9a80a7433c1b884ab028a39548bc805305624d3416682c701ee0a8c1bc9261149250240fc90552492486401c812f034227141e08b58938b028c6b34379859a074c1bc498b814604bc6d64379858e051436e86e9059a433c1b884ab1caa45e405182b11cfe3a0409992ef20aa492401c812f046e36b20a2c379028a0b340e98132828b0de408384ab06de0da40a2938313160e44939498b84f2486468e827524910de608383710956433c82a8a4323e60b34164938306de0da415182a1131645e40978227249208e44e289c713920de4a0292729487074c2558a4324c250240fc8a8ba49209cc90c4a438956501c135924893371754477413386e2011c099807a829b05340ab8577237504ce1b88091238a433c7cd803309560ac409991271caa45e4051812b0192048c3b9938682670244099408d8f6e2b840468575114246521b8c371058e0a8c16681a927aa04a425590cf05623e6c01980590ede290c06480a10146449c8bc805315164f6c4cd8505231e4f7c597928924fe10c459b4b4986de074c1664b3b9caa45e249dc94512752cde6e380371cc12cce98c87f70881236e3d886328bbb13742c488da836b17740da4b2b86d614e42998cdc964b1d4c5d14b098052005c06e4343821a136c5848342963f013c2fa8d4896334c5c4654b15a8be4d0a57fc7b7264a047a567c109278d1b0e3618acf178e0c1c59b4afd84f209d49014aeba1060aea4dac6dd0daa1b8c37489b495d302d450e4ae5900e15b2570c0b902492b5e2a28ad58a7e3bfa37bc6fd0dee2d22565c7030e122dca3fdc7fb08810f8607583e0958f0264a0749af922e26ba17ec2a905f923f60b588fc8cd310cc33448a188d22282560c36b1d812aee329922e85bb178416e4ab988920eb23d0c47b0f412aae21f8e328d630bc43584aa781360a3a552c08b15712a86018805a92c304ac4b046f98e321be254fc57b21e52a5e33f8df4951705849b84a538cb2448a528c095276d28ee15491aa946f0dac58e4a098e5e46e237cc6f70df127d66028c110b1a303a4a9c953236927b60488e9093a3110c26749bf953e2d3457040cb8122032a1d5c563075526de025934a855f0594056813f055d0e9e1d3873c936319c498948e7885e239a437c6db10dd24364869288935f01d4344908c931f263c572875115f9062e1b6828d03160efa390d1df0e4247123c5c36d0f1526064c08c2e935b02fc8b049a79a2a2c8a32dc5cd24a50fde32d83f6934707cc7ad49918d123dba4c7cc4d0a962bfa2adc1cf0ab52606a18881892ff1a1c1b582871f1d25ee06284fa8a6b14d40f149718802101c02492fe92df33240868a2892c7493c82d823724c9257e4af8ac116060c2c553495f92be2c941868b6e92bf0c1c1848bee928b2514680869b1a0d2516348869519f924f65558bf292773414686868f1a1516762ce8116926b1a9c33a48418b9a2102499c295057524c632c9434925707dc106492994a6152c3a88a50922f1a0484644658cfe1192489c1bf107e1f0c85985e8921706fc41f87c3120f50942f4490583da1b9454c48ff8c8a190c61d48f797f22ffc1f28c3c91d70a341df48cf8e323bfa2d1d315219215dc2d1486d852a38da405c3691df50fde1fb933280af015c8d84807823e04940b285668fff3ecc23e8fb08fe701a411b91b68fcb00c401d803d1ea11ec61ea93008f3f009c01590e512aa101a3c9c04d1b6d1e2e18f943c8d63059c1c74673a326405411c91a28cdf40248ad823922a919b60a9804502a1199e73089788c4f087c86a4623815a04820acc1590241187e022807c8c3b1e2c660431b86364d32306c3d5084917664d68a0e8b2b2aec306400d801a16542ec86470c8233a22ecc5950bb233d2306c93315d1178e32b82168bb317842ca85e28baf00ac1134597865e44a22add2f10bf50bf61c48ffd01660c7417e452586de465416544ff86d24e42275d277249a0cfc8be44e580ce502a26fc589196d10a665f9143199110661b083b8875705942d0439d8dde48f21c3c6670b8a183218bc36d26bd0bee2ea85cf0cbd0bdea1a904904020eda179c68909a10bbe04d84d485cf087c1a0424782124a9a116ccad020d08160b585a483db11b46fc41ad8dce1b6417d40878d0e0754889401f86da0eea00dc369062d003626f898f09fe30da004c6811cf1000e0438fdf00063f5c11685d900120b3c0438fdf1d8a08b400f8fe3013a09c413582ef1fea3f847f582471a220bdc31a86010c463fb473693a9120900260438fdf00063f5c762822d003e006c00680091fc60274138826b04de0bbc7fa8fe11fce3fac12381ad086e017c0398ac70ed900260438fdf003e00247f0898113a100260048fe7010e3f7c0018fd71d8a08b400f801b001a06b40398fd9122621b2004c01f01363fbc0438fdf00063f5c762827d12263fd402c876d001226c2039c353282e4f3c9ab857700e5021e0018fd71d8a09b413d827904e63f8c7fa8fe71fc208147f282d70f264dd40438fd906a650247ee81ed05c31804353408780063f5c1028fe505ae007c04387e51fde09b47f18ec51b6a21b498480350ee63f7402f8207087e3fca102c2791fce007c04387e51fde09b47f18ec5045a3f6c1028fdd27261dcc3bb87a91022082c7f9843f05c20eac4af8ff085c309b47f1820b1fe6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d0c5498c5d145201ac06280029e3b0a4c1c04e418716390278cc29507013c4e91f80c5212d309e3a18f13184e192467b4f138c86191c61c4f0f9ed62bc25eac10117a93c3638c854e9e030fcc2bf417982f2055a76ec5cd28660f2485c42e3842e0b8c1084ded82120d1a20fc74b119e3b7420f8ded0c6a173c9a388950e324fec19181930832501c760441f9bda18d454b841f0e2607cc74a94329df71c6479a4ee58afa4c7276ecedd119e1d0c68186410a9230e2276c4ed0acd3b766f68edb8d4a42f276bc1d926613b465f1910f27f5107e3a5841e9d8b0a1c4ec452f8d0e4c3a20fc8cf1bda107c6fa86410e8614bc61c471583b6073c016441f8c6a1c540f990bd00320c8c20f86a503b62252760c6a711ad3a6ea11934109a5166e2cd85bc9d3306040834e85863e0e3407682f89cd3162466c4e618ae21cf233cc66d00fe4c522cec4e90b3905ee0bd83b8836706cc33c456d95ca02b42b64e5b81121692271c6f10e4e138c3754e4d8ace1ccc3754e37820a03f417f4e198c5a491c3154df58e86340a6f6c8cf10bf2c0432387190a92217a6f5c28d077910661c4841885530aa491c4ddf8e961d3c5ef4b018e962c025fec38d011d0e0626c80c5070106560ca88ea97eb2ff45fa4c07866a51823afc4db0ebe0e6a2c5c9f50b16163c6034ddd86e601e42c1815291ff1d1c60c485f8e86217a46ad3fd11a9217e61388ff1871117614a821f08b90c0e6e2830287ab0f5442f445d88ba13740868f3b0ab124de6ee893708fa11ec8274937a4fa120482947ff8ffe24dc23d84811db9377682a929108fe49fa6ecc26b240533062bc942c90db06fc4364c7586e631d246dc6e50dd2236a0c6c08b02c60574660818d09424d126eac16321892e9626c8938972f2e945cb4dd3851a023a5b6c0930101001e0038b6c89df001c27744ed800e13b24dbc007136d0f8600383e0958f001c5634525800e1492272c00709c91e7e003879e831b001c0c643df800e0f7a20fc007083d36f60039394965f001c5974477800e11da6d6c007281d369600392f0913f001c44f4d99800e498a0bcc00702f132be0038cae9b13001c6ee4d77800e4652264c0070991359e003912c898f001c2634b59800e2d62155c00705552556003895487e3001c1f84699800e1a626b1c0072819356e00394109aa3001c74d4d4f800e3a62690c0071d0933fe0038dd283c3001c0f0408f800e023a265c007099500b6003802c99fb0a7c197924299d7264448b82dc92731704382893899d3001c45b847713b1330600392c703192e963a58ba4997f41ec87a4cad8d123d2a652c5c528b131861b68583225d2d261b5828718c22d225dfc751177d3286194828703a6085a64bc1930b7931d6344807904cd2ff688a8bfc977f1d4c5df4c6182020efa62ad2b92566154c8c44083810625dc0238464984b30941a98a98984b1a0423681ed0cf21754353499f837e267a415cc0110563092626c00709da431c0164c418dd62ebe0038bae987b142c2d58c069497001c525455b800e156a619c037124930a61a9937e9847069c10492288fff1ffc76c4c0f88624892606c0351619302e1e183ea980b0cac1b482ac97e71a145f94bf98d022fce2bd938493b30db44ec49bd9e7a3e742d58f9a89ef1364288400789ee001c3a8874713791ee610f87b897b30f9c2e0898097971704890424380d6090a27bc54b09ed15ce2b99396978f206431b85c12861179e2e086370bcd2f0e375835525dd2f06317800c974b1d3460c4b9798361d1c61d4579866a0a345cb41e98af23f3c0f492c4972f06441df4669a5de19ea2bcc5790cd23f025c8cba50e962e8a5c7c6d90bf52dee23e879890074a749469299225649747cf47b38f66200a446c88d19e230cc6834b6d80c630a23d9c7b3026204ac8034a378cea28da5afc735077d2d5e035800296a308d48144b4d880e100c59bc68528dd2bae4bd80c515d52cc65988bc10e962f0a598c74f0ea630da570d067257a11fc9554a8b8abe42b253fd46313750c668e39057025a45ea07dc31901f5298e5f0875319e9290e3488c5e8def1bec37b49c988fa12f45318070938f33e43a28cf4938b152466e49b38e861d2c62e44ef8e4e1bac276c4ef09da00b24c5c6b3098525863c388cb0bf91ede32c891c8947128c748478399a232942c68cf68d6310442a0437992c248349c34371888a4eca1a8c5b109990cfe21c89b28593058c1a887b6857f2cc45a984111685068604484d4832f162c2c48c0c828b4aec92a8665256504ce2ed846f0cf9048e5158745144d044665a80c98e8a32e205acd051a1a18dc67c4053950e2a4431b8a7e807f433c15884ab06e2051472a91790146014c1b78369007e4e0c0999055007204bc06487830f2e02d41a486b1151503de01c8237131502d609780a3022100fe029836906de0dc425581451caa45e415890cf007e02d4164813320aa04bc01c80a301ed00fe029836906e212ac0a28e5522f2433c01f812b025e471482a815b0122065c29980f2807f014c1b4836f219e0dc425581451caa45e405182b1007e0b240999055007203de064898b0f061e5c07b81670223501c0889273067e492207bc0f724c208dca03924881ef50249248ddf071e49ca01fc053219e0dc425581451caa45e405182b1057e47cc01f80c90246) (ReplayFast.packedGroup 6 0xcbc5db41df86560da40d1868703ba077c145839d08060f2c25190e51a3228da0e2c3e7038a24fc14881b718a1048665a8d0d0e0230dc49d86a11a023e845eb8411087a048200dc01b0a9d095625a8c5a838b170c8824121a50a29b4947403f893612646be401b86560da401f8be70036095448e403f865600fc090889b0c9e18d428187510389140e60b89f2824300fc0908a0a838b1d1450741218d4200fc1958369024234fc5ea880b076e34b416680fd281207e44cb87b916d22eaa090c6a1007e0cac1b4884d0e5234b414f8d190716034408080f9077e140c5248e9f0242081c0e28b6923923e84180905a909b0cac1b489650f7221345b4929f253612ec4f8858d13ed2da634793a2909b0bbc6ca83be8f7328043dc88038b1a28a201fd157007d1e0e60c8c73107a3342214cc9f19c6163c21444df8ea22962117d14309be10a201fc32b06d21a8401f8d3b0f0608bc69f8bd5076e34b416690d11492265c82d812f22fd1e0e19583690e461b7462882c702020efc8e48fa11492416c0bb855d80625112117c03f0d420cac1b4822f1a5a346412ac10126d908be1958d3b084e4a3c117825504b71d1460e425586560da412a83bf05de4a6c21a8fa084ab05fc1cb422f99ae327c2088c18807f0cac1b4803f0e5234b414f8d1901a2040407c8bd5077e0e2c2818e9f0242081c3a881c586d2296452983bf0d4208bc2ae8d15038a35f412a868b09162da2117c76b045e096c3c1863b06331d1c681422fa7ae0bbc38d403f86560da4117884d12ca1a84195836913d6109c01f87230dba3144163810101f20efc1778a4910060c6438d851b231900fe31a8369065627ac3508b0f04be2d242bc8a4b10ca01ec26a802b007e07dc25d851b243e09cc927422f92ca0cac1b4822f0dba1c7c62882c7020203e45ea83bf13d60bbc524842710060c6438d8c390b1a3022117c32b0e46294c1174721a90e10b47ca422f8d420cac1b48b0f04be2d24525802b045e1c845ea94848e430cac5a48a59161e0da42bc807b0c6a25944f5842709aa1c8401f4a598e8e30e2390c32b169218d439083af14b2296c806874709b232da52dc74719ed296652d8c8d1a52258a4b2c32b06d22cc4426cbd5076e0b1c16686dd1dd51ee64f089f31402286c4f289fb05322592243c2c7059a1ba414886e7036e15bc1ed83dd0f7220f42438b9c907b40344268c908f73296463687b917090c96801883d104a0c94649900c864b318c5c3832518d11c8618c85ab17a500fe01f8b6b02021c8260bca131402428c4fd4b6ba2f204b482a44ab89560b344f58a4911e12da638d880296672ccc322863f19cd295e19591570a9618d429c836902020efc10388af1c220a445998b69196233ec6778c870e1217041f384d914ad2cce3a88c9d18e233545ec8cce96370f9c6728c2e8d6f305c3a88c308bbf336c3a38d088a4b177c2f3436f8c7e12dc1f18b3283bf0dbc0ef86b703ba068c16280d916d50b2e1868b1a84cf0194030826683bf077434482cb03be1b9c86e41df83ba1adc16585250dce077a4cbce47132d2fe63939468865f0cbc0ec8d1897d315249fe4bc58eea1d941424b6b87e635da51ac715222528ce51993431469166e2b8859a9597160c6754aa38df62b2a3cfc0230f3d2276215889c92ab2a8c4aa4ae98e4a2fe255dc163185122862ba88a094131cb45044aa38ba23c02532c34f13691a6e1768ae885ef0c8417b43878d360e1a039c16300e51e76052879c913f299444f47f384fe1fca3cfc0150f3d227621f889c93272a8c4c9466b98ea19ac72849478ca643da46dc6850bf11e4e36d88da8bc70cbc9218cfd03a60a1c4da8b6a81b7036c1f8d3f91562233a06dc7930ca617340ec911928de1ce4342832f01b6251c16683f116520f243528dce87e30cbc55d865303b251bc39c8ed70bc60fc4042825f051d1e4e56b874b119e14cc2cb87190a921d0c9fe89b91e6a32dc8518cf6805f0a7c3798db70f26075c0174a4b865e35dc5254b79845a160c5bc422d86da0cd40c3822c96f3061c1b692310af201fa525cd99004e292a598c16b072d0fc637382a105460fc488c4b2184a64f2a587c1d701b213fa2cbc597119d2af698c8a008c7337d431c8cf695630dac1438c06940f0a4c58743798aa60de2425c0a51095121e5038a6f199e32ec2438ccc86b7405c91a835b228d165e2a4859695472a8c184830b15792a8e590830d154528be0b583b893d70b240b18997a7720b1a320d42d02ad166e0c1859a8bdb1b142f642b985260c2406282b88b2f4ff432086490b2e37d24bbc74316e125be4b78bb88b2f233c29f859690d3263c5178ab105ce2c12419c833132e3ebc21c8fbc8e37466c7cd84372511165e61380871df6165c38c8f251661165e6608c2703b23c9431a8c271982192487b946f0d0a43943a7871b10d2165c5e28be912ee27ac035832f1a3208bc5bc821f20753c966608c2703b2309c66083290c6a43dc1b485cd00320b141668947009a015c6e84cc1a7f24ff466081b7184e173420f87190c6a19245f187431dfe1c6c5b890410f92206c79293191e5714cc65b4f2587ba0f8c2bf8c5c99834ff4613863521ee51bc34286491e4a18d4a3786850e7243dc1ee841f0e322f8c3a18eff0e362dc414982b9017e33049004f258c922c644bb871917c6)) (q (ReplayFast.packedGroup 6 0x5dc8f0462d86d20e6400d83050326301416280f9032a01ec2d482b1062a1f543b987d30f4e00bc28d884d004a20f431683c91b1227ac390817726de406c21e88d4907b146c1cc883d00352136980862c907b16a41cc82b1062a1f543b987d30f4e18b43528d1510670c949b7817720451ffe017854e8c5b1a9431647598f6218ba122c2452625146e1b4839900360c143ff8e11115e0a84017851b0ca624ac5878369060a22bc15082cd051a0804143822b00f604041cc82b1062a1f543b987d30f4e0c144578d1906d2153c2d48c0513d61a6c390872d26de00d48128273204d146e1b4802f0eb20e6400d87ff005e146c319c1931dfd146e1438b0f051a01ec100865f07320ac418a87d50ee61f4c3d38369060a22bc37386dd1a32153c2d48c0513d61a6c35287210c661cb49b78d490a351ffe01782070fb30da43accc070a9d1c6e548875114ed074659783cb03a2101a2f1cf531eaa10b47a8458b8e5a00c428dc0350bc50c6e18d8f6689bf479421a91e68957162c4fa819718390f3e3a2875118390c6e7b0842d1ec50b16163869b020d0a7614e843b086a488a14ecc0f2455090e0198031000504e614e870f1c6d03de09c8f64807f07dc10a402f86d20e6400d830501ee328439186dd058a075c1638243039a50d401791570af2040407c8bd503ee0e64158801b062a1f543b9805f0732006c1b48305058a00fc720889e807f0e6415883150fa61e9c3e793690d420c141b489eb007e121c3908a5902e6146c0968f3281ef0e6400d830501ee07162a5871a81ef00bc1cc801b01ee0e6415883150faa1dcc02f40f7838a455c01786a10732006c182836905620c543e987a701ee22bc70882cd0542040407c8bd503ee0b2426f40f78f9e4da410e8b0f06d215e41828b4900f6455c158820703fa0efc1db810101fa4c4c69682c7063627ac151825f007e2d6421380f7079e0f0425584811f5e3ee43ac8f60895700e43ec88110fa24e9c037812f1e6623e479041c586d20e6400d83050956294c2038025005610048ab802f0d420ac418a87d90fa620443d381c5115e384468c82cd1256023408080f90402137e26f8720838b0da418284ab1692294c20383cb080211e410383bf0202308ca2381c4805f152c01741e9906607a23ddc2d71e6d1ee670e878388761dc621891388e5b0c543ea88908d1f4dbc3474721862a1f3c9b4866f82ee121a2c2c771076d12ae026804f05990f3e776826b1ddd03de7c68f2d1ef603dc77c402f805e294c8ab839900360c141b482b1161e15e418a87d10f9e1f4c3ea8791274e4da43d38773079e24743918ca104be1a8436d86d70dba1b6403d8a4b18a20b1c08083bf262612ac0d084271b7a0f6a255c7210956345477444ab878212a42558d7d0b0a15443374721a6de1c8421d843f20c51c86836843d20c119be19287ff038a118421c8fb0879f0da42bc8b0f060a0e645a4807b0e361c841038201115e346416689b5020203e45ea82c90d4a19bc01f8487079e05dc0b984b5025a3cb2390c3690af20c145a483bf02fe0404696831b0d56023a38dc36903421c6c1038e111a320b341cb8bd48e3706841b483bf076e0404696831b072d19be9b780592726178e01b902a879f00fc24387e500e201bc096866f04f63cca01fcec71d9e36d4764402fa2ae29b452984010732006c182836905622c3c2bc85e3062a01ec20387d10f9e1f4c3ea802b07820f2c3c893690f4e1dcc017803e838b3f447e286651ef500fe2f1836914a6455c48e87230d421b5c0fb822b007e11e40e2936f079e145621f843720cd0f3e214843520d9071619281c50aa211847e5827b1ec907162cf83cf038a3efc9648fcc879f18fc3228ccd0e8e33b2192cfc91efe19947ea402f94a6100428a872d0aea126431a8a53161e101c012802b0802178c1b4857900f6455c53683050de61c7c1e7802f053a0234192451586d215e426a8a53161e101c1e583690af210042f1807b095a1cac31a83cd00520094015915714da0c14379871f079e00bc14e808d15ca0c9619282cd020203e40fb851526de4e4c817843520591a3e80f8435203914561cc848713ce305c0e2859f1e5e04b477044879e063cdc6da8f1a864b294c5878407004a100404686350796178c1b4915714da0f7418281b70582167c2438c170f060c9452d44878a2a1a3c3a884868a2b1d44637883d1999140e9b79387000512ae34590a9095110a696592bf0cca49621efc74518bd0cbe6538cc30b1e33e2145ccb5198e163c68641dd8e360772121d38f11d601ea120c90d0e4214547cd423fa5364a443329248845f296460c41df8ea2328a0eecf9f253210d494641c5845e10a20d1cc9f02431d1c65b40c98ea2326a00dc01b0a96235400d81210a960714954854b180a0da4195946104fe064c25580bf01b232f45f994030346077c06441a3830a0cac1b481a30d0e07748728d191639077e26c84f510321eec0ef8d19036e1d1462f82431529077e27a88190f761d1462f8a9518d601ac12041c59e6a07148b18c78838b136406441218a9630141b4832b28c2064c61b8a27196a322c25584d9017e034406c84f5197a206440988430f76213c9d88d0d0e0204840e28cf50d4a26ec1ef836906565184686827f0326077c548828b17ce10640db823f176d0a2e5488b6f05ce) (q (ReplayFast.packedGroup 6 0x97c415448783de07a20e3c1c718b511d6807908700050e4e01a839288d708ac1ed442986ae0e541edc35702c64c421b4ca4318b10d8e379872906c60d2a1a1c5d5280e19ea151c2a30bdd0cb62e0860b106e17a2120c5db0bae075a0e4c0170056019c80084ef0e4a11d206dc24101b60722195c54b17510ca66458691191d04e609c821685ff223c130425f84be0bfc63e42a3927e2232117c22f05460c6e2a593fa862b089c6fc42ff87c60f9c629425f87ca0f9c61f417f989605fa05ac25f01690b363928bac858f1c9c73042c581120a3a151cba9045f00042a4822e84bf18e431e864319d908be000854d1dfd07a6113830e83bb060c04741d99dfe1974a1a41d788d637e20e8c4530429071e1f48c8a8003071c2998000839b085c30d820c838f3bfc29c8000838b10c48fe419d8c2223ba0c6c5531f9106162a089430862403c0018185025a42120c2d0990862426a014c029080d03560b5818c80030354000417f986e2fec25c8c1a828b0efc56383b681ab061c06a81d680032b5c00041398c2e0832099c31b1eb9036e16b8e1d0f063bdc78840cd850e0efa00dc01b0c0a181c947401ba42a180c90f400180022f9c62882a10652006c3ec91571255006e587800117ce097c62882a105461b9c1948d1909fe006c1468287044e04e406d80cd04260b140fb88d50202153c5748c05011e4b1c0b581e90b7a345431287371cf1033600d8b0f0002314415182a10652346414382270272033432f86e70dba1ba427f8be7020203e42a78c05059204ca09cc465195e36c2099c287044e2ba42d4820106521c941cc86f30562194c46a80db072e4b1c0b585bd0e6e19a468a81c9048205140e382d704e63c1a066c00109fe03e40808201050e2c3c146807b0652346462882a1044e2f9c12f8d770dce006c15881c522ae294c2a5880b0592109c35380cc81b710046578df8819b1c6405f8399028219f4099840108b208140668929130e12ac49187e501b61cb40c282d71e2d036e8fa8239249503360e482410b160c5477a80cd038e036c2d582d71e2900060e6832906d204e400094610a9e50d48ab803e8003076400081f9051a04e4587801b0de6153c5408ae9180a075c20080d1058203e40bf825f11aa0674268832a833b2ebc39287590db613440f48d150c4219f46c4940882ff07e414683291d0a0bfc81c86d9033a023a000c28d027207645878329003619841b4839905621c64a1a91570a961c8c12f86db0dba1b6452582c7078202fc5ea800102fe074420084790d022d9467f84ab045e017c16641d1884e0f6a0bfc37702fd000600d854b06d22c3c09c943504be292c17783290e461b7416380f917aa04041e080290db2455c38c81f914920a340ec866107320ac4195840103a229b423c868116ca37e40ee8cff1576000418a87d10f9e1f4c3c893690f4e118c24387211f8e16ac7e2432b884e07a209cc32906d2081ca3081390a9d0b367e38f9d08c60c543eb8804845f1db43b987e90faa118c18a929282ff116423784ab130e36241178745170227dc6018343182104e61b48207059a07f409c857902fe097c047432582fe023a18dd215086a4862187c6a70ced03367da80cd1f7d0b361b4832d077d0b1619687230dba22ba14ec04d080d08fe312842683af0cac1b482c50771061679b8f631e0a3d9c61e8f6880031cb418a800100621f3c9b48515233a40146aa9068828b07240a282d70f71036e3e787d326d21e9c3374057a3c640c411c92028037006c2a580da8037153c0c283290036226c529805683930a7418d4185803606142a589b8830b0da40c28329059a006c2a78a5314ae1ada0c2c01b06d2081c19494611731036e00d89b880af1adc59985de805f18643d8401b8656006c1b48057115e3844150802f01b603de0fb8212805f006c38c8633003600bc2f0832b06d2015c16680d9115e1b8c68c8e1105623c34a308c0517e61a6c532818501b608040eb80f6838f0c3c13987cf1e0e34cc78f40f78b520e641cb86a50b36109c23a93fd038e03dc139827b1f01071e0e3823f086a239490a41c7864a0c3c0e482d7085200d40cd914f038d10a688491010cca440a0e4c4df006a01643b787730f5a1ea40e481770ce50c963e987d50f4e1dcc0bb868e83af4b1c1cb405783b2015a0e9c193119d051618787d50ee6051470e805d0ee105163ea87730fa61e9c3e7936902ee2a3c855805d22a1015e00d87191502074c0eb801b01b6165c0178bdd06561c641b483990de60ac42a785a928c2301452482c526260b0406880571b6e074435287170ed60b3c18787d30faa1e9c3b9883280af0da419587190a9e065406d8597005e1bcc02b93fd17ba1c5c35087b103d20d2c345848b064a0514218842880af0cac38c854f180a165c017839905620b3c1c686a11b7a015c187876a80af1f543b987d30f4e16a46de8832805f1c6406d865e80370da41cc801b060a18b4166810106d20e6400d83050c5a384401788d5059a036445782a10a360ac410b8213062a0a34143911d0fa61f540fb807b0f4e1dcc2a7825f0dce1b741cc85a90d4a374468a8057106605dc3ff8f491e7219947a147ff887a4dbc80d462d83b20e6400d830506d2075c0e987ff28c207e498983990036064c2d482b1062a1f4c3d3851b005e18b4006893b0d42) (ReplayFast.packedGroup 6 0x213e3408606906708bc419484d8e9620f679a8a29196e3c645dc48378096078a419c3f1083e18cc46785490a661d0c38c8be326aa1c640df874b1e6a235458d8cb690570db40ca808e90171524264908925f51e0e20685128def00440128407158901de203829d00ed1afe01d8dbe8c8f0e849fc46118a9216165ed83a1845e045a163c5770232161208bc1170c8e2fa446741178c861afc18281171d8a0e8208bc64307420db408b86bf060a0c5c4ec90c9032a0c0c0b18dd2822f045c29f83a0822f0e8435f83050c860c5c299811705ba0e2c16385a70cf1045e1d086bf060a190c29986f70a924ff418b818f0b060db440a8dd501aa02fc08b874b0c2221e41da880b0f05045e1cb92e702d6045a1d0c3a10d7d20561cb83b890170ed418489131465201601b8b0c8fff1b5c5f846fd81a601da35fc7191dfe2ac460f86bf10f2242c9aa46bf8e861c7437e86bf14811f66143834586da0cd41a247cf873626b411e47b98e3208bc49e4643845e141c32141dd86c206546c481dd07710b1e340836103260b1c1dc86d31849190e3e787b90c861d0c3a68ce28faf06fc78e47cf8f72191c5f447b9845e1c6477f853f03d11afe0df86be8f072b7c84a8ad08ed70a545034759a39a41021bacb2b06e90bfe17f8b1c86170fa427c42cb86160c24165430b956e0c2c54e42e9a7f20ba446745d383e64d62174c0510a922c042e9853f0eb20ba4558876a85d32ac45b682e88ed7014420087430e9626cc9aa8a2911ee1daa3b8cb0908491dae0df806b20550ba6558934905d11d662e98be7183d174e028885f0a7e08bc2e980510eb2174c397830915621d2c59f8b3513c228f41f480c5037e2fac48a47598e963c3a397c22f183d174e02887590ba61d2c39745d380a21d64558874b0e86323462e8a2915260fa42e94759845e3ffc3a58cb315a232fc566472f98f618f4509472d845e07a22adc0150ab5023614f808c8bb7141455141d78bb6075a390c7250e520e440f986a91a9a08045ee85970dae2d2c391837712762d6a38bc33516f11ade48c8afe82f3430c0bc46b1845e357a347d37317851a1e3938e4c8cf34324674460d8c8a2f622c2c5851899156e011855a811b018c04643878dfe0e1a0abc157015a46ea2ffc31f083117ee18f81930831174e062923a8ba30fa42f7458580c6019c2b544ed995e13b217fc04505fd122e26e800e80a301449fc446b86da0c7c1a242fd8a92233a028c051119d0ae634a8a2480a3152438c805105fa0ae41468eff063a43245fe83168607063c2be836d0cf1074e86d896080a3074c02841e98e861c6423541d383d23b6c15c40518c660bf414388cf05720bf42c283030326174c1c681e903a617fc2b88051040217ec2e893b920b901460f481d3045e17fc2b883030572014458480f910de122a2ffc7190e961d0c4dc8f3511aa26cc664896f2139014617e81d30b0a0c0c15c81930ba614cc5b686ef0e32041c0288e5501d60bb417a85ff0e5618343a5874311aa061451445ff8bfa518c6d245d387721ce42fe85ff040206b22c2c8cf03260c0c1178b1903a6041c72a82fd045e14cc5b685848ba3084c3bd81068b0b29b458c87430e96340c65b93210d6230e2235c74b17c63cd431e8a2883a70ae418e81d3083111763978584841f194c10742fd8c660bf2118c38904610bf617e88ce86070c7415c42fd85721adc15c868f0d0e07a415c86ef0bfe17f437386d90ba60bf4181836b04620982181c6ef057207a434385ff0bfa1b9c36c85d305fa0c0c29987190e961d0c76889b926aa26cc5148bb91992117465b430385721a1c2ff86ef03d217f437386d90ba60bf42e886e50ae2122c17442fd86c20e2417e846b058e0c0c10183b68d0f0ae434386b786da1a2a347c7390d170c7ca30446b854a0d8481e8ffd08d64cda343c22f16320ae4174c193063a083417481068cfb064c8a64673890e08320f4c1e9119d19a61b68bf883d314fc33f87250dde3b9423282b903d20a1c18e836b04d227b41df41e98cfe1bbc2e7846505722404889831d262e19a487281e88cd340f47fe841903064cda15cc22f0572141e2838309183d0ae615c85078e9625da15cc7191dfe0ae42be86ef0a0e1a1c33493f9261e1e3c352866f850e2842334c507207e0ae2283c53f057219cc9fc818f0baa1bf438e8879102a0ed42be85070e964fe41b687191df61d0c4dc89b30cde3322283c5d5045e1bf438e867305724fe41b6818f0cd2141c2be88790e961f7443487dd0f86513405f81510212412c9e392a71a12087c54946738cfe0ae437787251dca4fe2061ccc901863232283c075031e15f41b6811b268a19b412c850713b119be87589ad268519a60c786ef1dca1b7c2fe878f14124d8ca16463d818a3fec6d4871c8c73194487b42b9919e1524319822f0e961d0c6468c5d14522dc45828c3907c60ae2319c71915a918b62c3934e8c231d0c38e8b7106122c121d0c74d0e960e841848ae68c1750fc9b7417182e22ef2303c46d126918166408c6308222ffa301c61518ae24222efc0ff10f90bfe11882fe86070c0c93a45d58c6a22542cb459b8e4a31022c5c0890b41034606880d9005915b60238b208a3711646d845158ea62c9a196c705065913fe8e98c3a89df0ffc2fe44df802a01ea245c4730ad90cb6208832c84bf)))) (q (q (ReplayFast.packedGroup 6 0xd46076838d035a15240c9831d286e11ac558822f0fa2121c26481070a7e0d449dc8b0908e215a437292dd0c4d121e2de85330b4e023c236809d2692041a0d6c0ed071a374a076c31d0fa22acc156867d0e7206b424380ed1ba506b6117802100c6008c032801100c2019c00c88930cf6078c0d6820109d647ac4534487863a1f447ad92271346121a3e8c36107120c7415682a51dfd0be617c8a308f8b2a5c0d342298452214a1e7c8d50f66152c1e747b79c760e6a3d9c8d50f5f30e42a588fe8dfb196475546f98b9a194c46d80508c7710d4121c24300b5181e23d88bb078a4bca2eec07510c9171e7cc8f9d0aa63c8a25fc0211325096e12d842f087a3d020d3c1a7045e078a254d4071b6110660df841883b31bbc0ec4419845e2aa21fbc615084d0dbe23d8a6086bf10b425f435da6d2087428588611aa90c3629b93da84b7473c21b8f3e8053004c01441d98d0a4b7a093c3f700a1048e991812281f7009c00981e2804308bc01080fb04b6049a07dc021024e17743db80fa80430c3429981d9004207cc38986532866049c18680250a924c020ecc1270042455c0ec917513410c361868021024e224c76d430d8042455c1ae4021824e1064449836f2192064c186853f28c6008400880dd0d52018403188c51386256c4a2835f114510661b78ab1024e0c340128011004607644cc81e31162152449384230cbe1064208853312cd106600c806100ca4964834823923fd0dbe1868efe86bb049c0ec835d13410c36093808500ce0184012801103b21c3c2a58931117a14e42a289851332249c2118967080e267426a84bb082212a45708940824f08bc093414f8dde053a093c30d0a96049c1a4cab127f50c3677f87b7024e07642ee854b15620ace1598ddf11810ace1868cf4824f049c9fc836e824f049c29981270a92049c18282b313b205ec6e942b3824e0dbc18285c7056601440db8193083214fc38c8ed10e862132159c1270b8e0c14078834906de14fc0c984190df21c6476887430e963cd441e89b91452340c65b84d9186a0acc65245c783b22c041b7418591aa061409145af80f6004c023895486df0dbc2d787b727f516be0ec836f14c6152c093436f824e14cc1b743df87be316a1b7c36f0a92049a1b7c12707320c14167854b03260c4c2ff87d10f2218ec37780f10a7e0dbc2d784858e4a19fc772436f8a9614fc07881930bfe181c1b78c37152232d45818a271a1a340462d8c8b176e1c0420883e321fa0a548a491251032163c2e285c71012119c242436f8e8a30ec65c8d05191e317c27f836e8c0f152c0c985ff069216be49d86071276343461d8b07197234146478bbb1a1613fc2d7863f09b20a542e287da8c0f31143a28a91196a2c0c6808d0719162edc2e2821f09b20a548a5883a86931a140c985ff0b9e181c2438e85069118ee093854b03b2271a186caf1061a2f7a313c48710dd083e42b8626824f18ec77f40f18e26194c85e81f3024e374c35280f11dba2a5a093c1f30b9a1c4c3778653217a049c51d91f1041e1c541e48a970d49053e2c1814e87ff0ffc1dc468b99a212dc6094637942e18dc57a43ff81fa1eba1f9c3f307fe359a31dc1d90f6e1b2a31bc0c518fd17760ec86ca85f3297406289d481e30e3407882f885ef2eec3a28bb6854f1d1c53940cd86d60332152c2a507120d8417b423184ca09a40d38230836b1ce41df417b86da0e340bd41ab8e4a0a9c0f781ab285206d2196c843122907d61f385e683b3076403080210022008c031822f1066178419681f50a964324558819311464cb40f190710f6507d60ec8063065a3ff411785dd0c6e153429c81f50ea21d144ca4637906607644dd81d9106623622eec1d9065a20cc8ab8e0a865b2ea42a580fb03b1096e2a580fa83eb230c4c689ab12da24bc47d85c1052a17744be87c512b20f9c89241d983b214cc182883315ae076412d81f51562152c2a48833045e0cb42f0800d17c6235431b81bf0c762c6c870432d8bc200346478c831916300434a832c83eb14cc0f98e850a963cd40fa86351ba608520fac5e103e63a1437e81f506910df680689b88693169c54f808e83eb064c2ff81f31d0a1c4c154837d1056047c558822f0e4e22849808dd310fa1a2c33e8b5f06921ce4482880b0d4a07d447046fd8e2607cc1548e8506fa152c0c985ff156208bc415811f0dfa21f674288699ba6083237ec5e104be10040db8787204211d446a8b1b14050cb66418ad314ba0cb4632463794aa299c5ec8a8686372c0c31b8afa84b70c6c0eccba903b2096a1bec1f306fa3a146e9463b987632e4682863b1635096e12d85391dfd18361b681870df9096e44788690c1a1d4412d874519b118364348ba90c1a223c77f8ac1071208bc43e8cd7193e2b9c60c8ba30b82136438283e7232d21f64348ba9111e3bfca1a8635111a0c62434cad71e1118365d48ad7045e223c784854f286a18d4448886910fa096e12d860d0e8a328a434ca75193e2b9c4348c1891231d44448888d94b20f9c4464891950a32ac615886915f10cb60df832c911f2ea48ab8efe911b1d443a385c11872260465b487d982a2b8c64d8a7110d306fc58d462d89b218b242fcd15076212ba12ad1f923f610d42f1417f82fe338412a8c3683db4d4c0f68a991cb6059434c44ff89fe34121bec65706f9) (ReplayFast.packedGroup 6 0xe4e0448d512062026490c8481010a358c9058f5d040a0dc43cc87790fd216cc2c583ab0aa20e4a1b8c02f0dce1b743748e13046608dc1b84393874a485a1b8c68f2405081604c82052431098e094822f01b908167ae851904c648520e8c62322b902de137920a805f00bc8188f5d016e026490c819d154251cc3bb40b7805e3d74818819d0d5202dc0179031013248642409213010a07248d38d63241606744078205097207443d9420588f200bc8188099243202dc23e9217151606747098e15121e262c90e921f088e1a9a0e4d0311eba026490c819d03921e9c40781a72426081425e81c308f211f48ae9307242d081604c85ad2431069e2409446805f06747ae805f0132486405b802f242a3d741318093241606743b687771022069c26185a904de081490842638a0a14745c9910a834f087405b802f034e484c049920b1eba026490c92151c26385435986b9243e487422986a70c02111c34984fd2756485a0d3c09324163d7404c9219242a067401b82631cda016c30087771022069c35986a7243d069e04c92190126482c0ce8e131c2a22ec90b826f04e209ac908921f091e480a017c0b71c26385401781a72062098e0498214834f02dc45f85191eba098c90980992432120405b819d097a16a472d402f8a3211340178426816f026490c80891c26385490d80b70b56469c6a880971eba40c490581a7242a0dc41c9844d07aa0fdc213879326090f56226851f0a2e0f521c9c19d0132486490e8aa10d724fa21b8c0b7034e485404480992432486c2d591a71aa240c47098e1508f211f4240921724263e1c74a899b06e1069e04480992432486c2d591a71aa240c404b920b034e485c27083930b3d13860d392170112026490c85ab234e3544818809724161384119823b046e478c90189b10b3d13860448099243216ac8d38d5120623d740ce9440834f026490c85ab234e025c90580891aa240c47ae819d078e11f40d38b7b0efa1de43f887e912f2162423041a78132486423e819d046608ec11b91e324064c4c33084630d52200205bd21b034e02dc8184393812e482c04c921905c2376205bc0b71eb90b8623c848109c20f2c90940b7813248640ce81c9101e20c425e84c308f211f42409217242648842a880b684c7203c0e4c19d0d51069e28d92150392485c7ae80992432067413181a72425098e01b8c20834f024c9058dd9009202448d380932416026490c82e10726093413181a687273d741c991e285c3026490c819d0ee61ddc3d4881109860a040bb41c98126482c04c9219033a07243b68777043a204413582e1097a262c90183c108f2138490f41c98126482c04c9219033a384c2d184bd121e262c23c921d243e376487684e11042184c0e442e1833a026490c80932416262c90f8f5d05c210822d1c80f0fe2024c9058f5d01324864138826b243e480c33885a308e60f045bb84208b473d7404c866f2431146e04c92190a36485c1e885a32062024c7ae920b04e209ac313921f2406203c27093b50cdf124c33745a3a436168c7ae46a9a76a2a822d1c51b242e026490c819d0d521db43bb882f102212f423c848118ae168c90946df825a4572354c19d1541146e28d880f0cfb4ed40ce805f1eb919be02e92128a37067404c9219097a11f423d90312426024c90582710a35189e0ce80992432262c487921f243a185435345a38aa216442828e948a37243c90f82d92439067604c9219033a487421f8f5c833b168c04c819d0c2a146a0cec5a3013248647098e15243e189c90d866f242638341e48e95033a1414290910b0b3e482c04980972062469c2d5845b21620134354867c88b704c422d91b48d53022404282ab1ace0e5a33ec27d242119be04c85d32431189e04c92190b4622fc90985d388763d722d1c0990265167e138921e891f19c45329365088e1aa204cc09520623d7404c936e8747069c90140998132469c04d920b012a40c424790b10ee61ea4044826f04d6484490183a302e604a4096915d015a50521d1c09b241602641d191a68b370d742afc0f9221515665508f5c8a373d7490c81330876383490943f99b22363c39e424787f24f72078c31d01e105560aa8219048d13ae6168b0289c71d4c47640878e4a1b7c04393470d421e3c37186d70e5219bc508937707221c841058e70890b1bbc24244878432146c2ac446b9a0a1d1468043518dde17f439586ea86871a8418dcd11061d0bee2fa840085eb008454d42ed93c603145a042cb80420b2c56d8b47060e2f420f4c56308e106ce1e2847f27de20e403741ad86362bca0c2c4fd080d03b60108f0f19e9022e0c380ed00c6018404585a281db061c19a836d145e374a075cb6f022e2d7204ec5510b3d011e18e822f0fa2152c55880470046004403390c91126078c04e81b30d020ba4433409d912602140338061004a004403280210d4e37342e98681080a134417489371291011e0c98ab1063a1f4402381ad036a06cc35383430271011e0c980ed071a0c740238dd30369011e0c980ed071a0c740d6943716be0d4417682f505e203ac07781850b7a169c2af820d011e166c023809c830b0d4407780ed05ea0e340d6854903260c745af872505da1ec480080eb05e211ac3e88e55045e2ac42a580210992208c9358471041a18d417d84e30e2a1e1c46f81e90309)) (q (ReplayFast.packedGroup 6 0x2360a5850501b23d740169213006e016c3b787eb0eda1fa405b80bf07d6136427a8813103e034490a8d15242e067c8ae808d044616e42554223a42a14147098e1524360b0c9eb85610dea18849828e18833f1fa49b48a8f27de1c2416140d19eba00b4909803700b61db43f4814b01ca0d7490d86290aa215d44d28331242e0eac234915d01a202940cc8c32829702dc0178f5d005a484c01b80e501322c2429c80f92216052c980921511e6016c75b876d0a161e5c3f4921b099e11e42d2862902ca15448ae931b134a04b490b848d2061052e04c80b701f2442c0728539005e3d740169213006e02fc70a92190ba6017475b876d0ede1ddc9b487eb1022052c85b861f119a11e404f80e30e12067c90b8d15092a48546568bbf06bd067e3f483c50f420e941f683eb0eae170c26d9343053651620a5d213243201743bb8811034e40c205bcf5d005a484c09480b72432052c70390308297174c094814902961ecc0178e131c2a3d7401b829707320a04716920a81d300bc23c847f237e36f490b40e5972e035e0169213005e174c26a9218805b00b405bc02f09a900b60748479013202dc08091a701f2442c7ae854f005a485490c81331726142c90d80d7053a0f341e586291d2e05942d240d7a42a48642a787af01ca17d432791e31c661db43b7821d0fd24e9c06b921727560eac81892a322b9035e1e392d308c61a5c33080d681d33d7404c80b701f2442c2a7802d242a01341ee80bf1c26385459483c10796485c266921902662e4c285850d0a121ebc5fa84fb1026209407282fb0e3e478c71280351c660a443b6876f28ba08743f4819f08421d6c2e280a50aae119a072d21d0d5a487c353870b1b4502de01692150a0a3d7405b80f922162e4c2669218816f141401692151eba088c90c80f9014e442a054c101234d029e7ae849d2062122490b80b7086e0f1c23c825908364dbc3b693690fd203940748463014e02a438385c50d3a1ed212ccf5d006237a2111c505005a48545c9855e81af1a8490f402d809a02647098e1510ea00b40d480af1aa6173466f90db0e16153a058c0b1015e0f247098e150be24c1406b90da835308bc465402d813201341e4840310ea160c11180cf0059035e28f8424805b02640268875079200b46d28099009a21d409480d722ba384c70a88bf01f2040490d8f5d2216469c3ce8259163e06a44778a6d0a9e1c2c76e42598ee609469c991e281af0264026887500c602b41e484030d0a28d421140998a86026423c852d01ad026604c92190a02484c2e984f10a5a3d7401b805d0ede1fac60583eb03a348541e28d15242d035e28092130132486427880d7242a34547ae9217087600dc02e847b078a074206bc5012426026490c84f1005e10b41e180d70c3e3d74818803700ba12040e8d13b0edd067601784d2817308ec30540b7a83e2a8204cc02f0a86135204bc56d042502467098e1501220ea41d980b724210246024802f094a50b412c825101133764905407381fa442a017c08920623d74049920b00e6486c01791a7013248642d5819d00be1dcc3bb87a9102205dc1408bec811301cc90d802f234e026490c85ab033a025c25e880d274e022403780311eb9022605c90b1005e469c0488089025204b40e84097813248642408097242502e604c921900e6486c01791a70b56067401c8131088e484c04b888b00dd025e0488099243211e423e9221242d00be01780b9035202246a890311eba025c905809924320674550876f04de09c413593a72422487c9018a65069e089c338823316f6485a05cc0891aa240c47ae8031012e482c04c9219033a478c550823b0ede09c413593a7243e480c5bd807105c2485a048c551055602e48ae8091206204b409791a72162025c131804b0419098e0178551055602e48ae8091206204bc85880af00e6117c131409180e600bc3748551017215a42ba873b0e6e117c2b7915d055604a40428091234e04ac85880af008a4d2446682c1053e35dc150846f05fd02e601782ab025202e4044811f06aa0b241b8cafd24210aae0ce82ab20620e4c8d38f5d01fa442c1ea931b06e245721eac6a90f350dc604b920b1eba06741b8896887270aac8188099243201cc90d802f033a16ac1fa921107aa442c2239213072601cc90d85050a16123e74a9214888f12044458d9687eb01cc90d8099243216ac155903102ea01cc90d8099243216ac0ce87a30f5620bc4088593097a1cfc23e921f0d4a485c3388afc87ab1a6c28283938b2220d43d581748557026490c8073243602448d385ab02ea19f43d342058aa20e920e4c98322b901ce01782ab234e0724049920b04d6480c0d882050dd202241c9921104e2487c532834f0a4e02e488b807287270aac8d381c9012602da155c393242602146b1920b011235448188f5d005e067404c921907aa11e423e9217079607a48ae82ab12d204bc85880af009a00b40d88dd8855700bc0428233047608dc8f192030352013c155822687ab0674550876f274e00c401786dd0dd202147098e15288225cc0378233046e0dc48f18129240645740d4804f0d62089c09782ab07ea0a7c58490b0872702146b1920b011235448188f5d005e1b74374819d013248647098e1509020e4c8ae8e07288204bc119823b2162478c057804b136e1ac41e085e10825) (q (ReplayFast.packedGroup 6 0x122424980a92062442c09780d700dd05f69d983cb1a2a00bc62b91bd08be4eec4e8840308021cdc90c804f24f201440bf414b88564e020a4c01b216204bc051876d0f2e044a0a1c01b216245740978f5d005e484c7039219025b16ec26940b7a36a442a056cf5d015a485400d90b1005e02dc3b687730f5204b4094813120622484528856311e6486c1ae910b02c236f2096c02f09a616a40ba40b780364e1c85840ad803642c48ae80a302563d7401980b70f4e1e949da938900b6044c05688f2816f006c858915d0256361a058c01b216211e424680af922240c2056c55125d5029e2a9920e811b3a54046409988f211f420180492061025e00d90b102be025a046c5a92432484c7ae8089242e3454226808c812f05948d3915d025605d2046d21d24323d7402e8777102216a421d8a61121e11e4240920b012e40c2044c05d148a0dba026c1e101b900b65be8470803700b400d8e131c2a029c0448099011a484c0268501079206a443a8b29015e15ec342885f0846173466f408d815a006c7ae8089206200c42d4808d243216ec2d891a7243602c490b83c508fe02dc8ae855d02ee050c096880082870e6490b802d08c21544311816324220e7c162920a825b4ed49b740b7825a06ca058c01b014e026405b408d811a3d72056c0892062029c7ae8233015a4864058842b088a51042409212816302c490b80a7003602de2998d14816302b490c8233003600b47ae8089206200c405385a913920234215843f242648740268501035202c443a40ad846600bc00d802d1eba02248188031014e16a47098e150b7616dc22491a705e6392c1a58f6f025a2cac8ae8d15260202b41e98806811300bc00d802d1c26385485b861f0d1202dc90c834b04ae093c04440b7803600bc016861f0af642dc05384b3016e14ec2948501134d02de7ae80b7011a484a05bc0b7005a011405383c9088a06a42038d5301622d3205bc01b005e00b430f857b216e384c70a8870814f006c7ae85a90132029c90c8133011a484c28080b708f2049625e80d9101d02de0469213005a006c2d4802f1d222ca481883cb1542485c3bb847d0e21029e04c9215003600b47ae85bb0b6e16c48d3921b016e484c0268a510a0240c407c85330a96442c2858eb7014e10dc5948401262e2c64872921d004a17cc27682fb06c60ba409286df140502de00d85b124363d7490a8431006e016c2cd876c8133152400d408d805a006c2d4808d00ba2914530402d803616a4094802d2062050c8d38099242602dc90c8175027b1e9c9da80f580ba3d7205bc099242600b48188143234e052400d81290b5200bc7098e151eba00dc0ba87a7276a016c21584d109420d2a04cc02d2062050c8d38129003602647ae85a902ea1e9c9da825110f6183c126808881333d7401690310286469c00d85a9025205d43d393b5029200bc7098e15013238cc8f1825d11d102660169031028602dc00d402d803604a42d4802d24263d7404c91a701ea02dc09acd9f154103d607a915d027a00b4909801b005e384c70a844f21ce0d2a07ac099234e3d74018802d2426006c09485a903861e9c3d293b517ca4e9c550806f085611e405b801b0a0216c4594921b01f20f2488586e1242902de7fb88bf026502660169213009a04a400d813502fa063c8ae809901ea442a054c521026502662dd803d24323d7401887790eda4fc40378aa1242e11e4215813307964f3468a403da6d21e5c54793eb07060b3c19e838f242100b600d803d07ba04a42d4802f1eba381c90c85bb234e05d43d387a5276a4e9c55093d900de23cc90e84790f7d006e016842b016e052c909801b013204a40548479091a40c401e8dfd1eb902a60ce80b68133006c05b802f0132123430f40999eba00b405b8455206202dc0178099015a4574269802d08562a843b793a70296484c01e847900de04b405440998132084c1178786803702dc01684550036485a02ac037003200bc14b93d90eda1e5c47e9211011e0dec0b293eb22b9006e05b802d089248540a592131eba00dc90e83c5085600bc0b8876d043a1fa4969860100361a8c330805509a505c602d8f5c829702dc227802c81d3220c40740d79cfa4c7a05bd219005a10ac0178537020203e48d38f5d221602dc90a8445089a484c90e805d00321db43f4814b243603948ae80d701d2482a0a5c05d0eee20443b987a90b5605d45308129011903961d58165242e08142d040d7803201743b69369151e1ddc40887730f5200dc01780d724222cf42d58cff2435035e017837f15fa0a5c094812d2062092485b40b78202469c07c910b1eba4864016842b1726142c90d80b708a6487400c80d722ba03643d3814b2416039481885ad0385052e01780e984de33fc90840e5805a02dc229802f1c2638546a2821281b3220c7ae40d7a43a059400c80d1805e023a05bc0f9221648647ae8b930a16486c206802d0a6e10ac017921308ae00dc02e83c31cda18d43b6876f0eee4da440881a7206202dc8ae813b055e0eac85b8b230c3d02de5c985090a1a0294547875b0536172443587b50f9a09f416f408d805e11e4240861f206100b605480b7005a035c046402d805a484c01784790c3e40c424080e92431023605b814b000203e488580e50a723adc0468bf702e227ba046c02d2426141404683c303a1) (ReplayFast.packedGroup 6 0x15e0948b7d1d21015690d8057012e04cc90d8055005e35e204bd21b00aa006c858802f012e3d74019805b0ede4e9c05885b1099e11e424e80ae8163006c858921b1eba00cc02d876d0f2e4da404e9031017a442c05080e3016205940b5915d24220e0c5d840bda4360274818816901630184068409d803642c4098802c812f001c90b8057242a0f1c02a8097242602c404e876f003642c402081708163484c00392170b5216c490c80ad81123d7204ec791000e485c01780a32432133c23c809d08c1028e3c880a2812f015c90a8007242e006c05690b080ab015c90a8007242e006c858842b012e152402a80ad8a0a14744bc81372215025e215802f089e114c90c921d003203643d38cff242209d490186990b5a025a02ac42b003642c40179213015a11547ae921d0032023c0b2816922ba442c0958054815b484c003921724323d7402e876d0fd2028e04e83a480e715442d0405782de001c90b801b216200bc45f8519242601041e2801d243211ec02b842b089a3d7490e808900ba104c2d4876d0eee17943cb87e91022478c23180e5067e19848ae920b048a028c5d889250442480a02bc02f003a146404693d711a2146400d88bf0a9e15cc2918106803b16c4413400780e6015c8188007234e006c8588131005a00749098041015a11e47ae88f31bf901ce00391a700ae40c400d90b1026200b401784491236141429080b722161e3422d93a70b5202c4267405780e6123490c801d242603d4039848d2432001c8d38057243616ac23c81150249015e0749215000e469c00d90b12702146405e842b22ba3d744c18551169e015a05ec51902ca02f2074c11d01d2019c017808f02d6484413e8afd04de487c90586710492137c115411d8036001c08e80e900e6123424a801d00ce00bc4a8815106ce023c0b5921104fa2bf490f867110c90476017806701d2059404740e980e6123490c801d242610b400391a708f2486c2d5812480e701cc90c801d2426006c85880e9023a141428c851d242a442c2168dc7026f4c2c8da411d81d201cc90c8007234e006c8588115023a485462b91650aa245744c18f5c823b04747ae412d84fa487a08ec0732432007490983c3022a03a42c38007234e006c858804108b20174736876d043a1e5c08e8705025a16a41d5915d014604ac3c2811317621d5c96a84dd052a172499c412d80e6486400e921300ba1dcc3d480e900ce00bc04b808e81d3001c8d3807324320074909921b0b5604b40bb8f5d087603a43a4412d803a04f49094115803a484c215842d1a2a4852039c007234e02b42249418800f00bc09b9031000e12340964007803a484c033802f2432050c7ae805d0eda1e5c0a48073242a0f4468a844d243a03f4885808f000e05748ae942f242209f457e8383243e19c408a815b8aa20c42039c073029200749098f5d00ba1db49b4802f1aaa139490d4149803642c405080728287007490980f582861db407a41438a0a0074909821d26d2047405b9214826f006c858802f026e04bc003915c826f3d7400d90b1003a484c020802f005a16ec09b88f31bfa11e42694137805a04dc00d90b1003a484c0208ab908f201bc73e80b6826f007409b842b1a2a23ca09bc01b003a42c409b915d025e3d7490980411bfa11e40a14137805e001a06bcd550a161e543fa8dc6803b006c85881372062035c0ce9215029200b4098812f234e45747ae813304861db407e910b06ba007490d4149826e40c406b819d089e05fa09bc049005e124c03e92510aee00bc249942d009201f41e5847306e6384c86b4135a34e02a62dd8d9480af315c23c8d150856169c04b815f0f4a1eac8d393a7102202c425e92188073006c858815b02c207248d3402d8072085401c920b1eba069c02b804f003642c401680a322ba028488585f5015225a41198237074502a602780631c263854215813301520f2458f842527b613f41f040399eba015c90c8039087e081c90e40399eba069c00d90b1005a028c8ae80630142442c90c8039005e37f423c847d242e0f2c0f4813680af015c2488f5c80af006c858802d0142442c051915d02c201a4017869900ad00b690c801b216200e47ae802d242e22249f8402d9eba069c90c801b216200e403480d7033a4854099863b1bfa1db43bb9369102204d48d3819f005a486c6aa8072805b006c03480d7033a485431d877710220f2c2d9802d075605220cfd1a701ae067490a84b9033e25ac90d4135a43216b409a41a9896a12e43d941a7a432484c7038f5c829315440a4915c833f2fb41ae8073234d06762228d1482db2b5c2a740b7803642c42828521016d035e2828067005e035c2158445089e48547ae921902da442c28e8137a436067453d91a681af141400d90b1026e035c290910b236a4c243b98558826f04dc90c817f891202b41d691a6826f3d7409b92150a0a05b4885851d243606740bf91a6833b006c85881310b5604d20bfc505242a01cc0b6c16d2612006c8da90b0826f12cc09940d788564e0490d80d708563454017817f18ae154409b853d243104de282801b216200bc290910b12a616ac25a814b234e40c409b8e9082ff10ac68a850508f2124c818814b02fb1484885414b803642c401791b50f1a001c9d38911234d035e7ae814b08563454282801b216200cc8ae817d08f2))))) (q (q (q (ReplayFast.packedGroup 6 0x26ec01081590a52322c58a8cc70b3a4eec08488f506ee374c00f415980420e6c3e4881b0f824ec40ac815f031e14ec45b836d0afa26ec1bb838d047a1324084941302a5057e18e831682b332d49df8c8a82ab289c51186911455052e03c9200805b02fc01641498b2e1c72051c719045e1d340514147a6c20ef20a1c2550bc610ec0e241418d061c94714413d856e3b4a09bc7030bb632e209ad1a9202a11fc8d641338ea2334a097d0b5057504b624d84cc8257109401581f6824b1d1c50f80c5190904763a38c9e822f013c358411588d600841d084be822728e41d08a3e821f263c2cb943881eb00ac0a0822a81d300841908cbc81cb1d4400440e38526267a048c25b012103661e6818481af008436140d1804224f2065c0210f7102f6013855a816f00844df40b38bc20a8a058c0211e1d02be31e8008815b0a1c4bf81d51b4d029e0108594814700841d0859481432e440508b2516e9028629c8b8b0a9a15140518b7f00121c7c32a80a1173e20644218659173a07d45d140a397161514004854d00022ab45bf8339286a226c3918b0b173e1b6c36c80a3102630bc87e9319173a0d945c140a3974e2e2c00484d916fe207c82391730b8217145ca8b9d174207b49a388950cfe0fec25440a18a9a2dfc0048c2f0dfa2e7204ec4550cbd02666a380979d5e10c47534091a3b247542188f46811f15ec4c8408d85da2aa203ec6ef108101ce38084d922cd015e1178be28083054c3368095008101562b284e6807b1bbc29740338e32008408b895e805f00844af402d8b060dcc03c815518e90076015801703c5006e57681ac8013508463b4007803610ac7ae803d0012469c0039217005e1124226844524324874909805d08f600641e284130eda1ddc2f287e91022478c3d0833f0cc2482c1228dad06e1006e7ae8009234e00bc00e9213003610ec0879218803700b400d90b11eba00cc01e80b726121dcc0b8402d805a48640048134805b001c90b801d24263d7421d805d01121db43b785a90fd2028c1d281972435007601e83c9003a1414980401d803642c47ae8033007a00746c980b6803b00b401e801d14da19540b6402d80aa00f4046805700aa007400491a7000e006c8588e3d0a5201cc81892ff005a17cc094812f005205648ae40738a52015c2bd803d0012469c7098e150092129443a88730012469c70a907716560e7202bc055243200f400e82d9243e0f2400392172602383471e85290a62026458f840100a2180c1b48c5a80ab00bc268803d08f20154058910a80ab3854709802f00e640c47ae801b216200cc0a591b522ba1e3409793a4803b00f400491a7000e485c00d90b1005e384c70a805524324b5c02b910b00e640c400e8ab9243611e405b814b0f1a45749c480a680e71274024807c80af02c401e4055a43a3d7401e843f1d6e05f47ae921d087e006c858803315b2016a01ec009234e03f490a8007242e006c8588f5d006600f43338f5d242a00248d38133086e0d3490e403d9eba00f488592150012469c282850b243601542158d250265015600491a70b66057c00d90b10066001c90b921500b61db43f48073134900f600d90b12216028490a8009234e00bc23c803d2432015490988f301ae486c2da84d280ab442c01e921908f200248d3844f075900f623c8007242e00248d3847d08f640c4909804913da032c094814722ba006c85880a10012469c0039217007a1e349c481130aa6486c0af8d50807b12cc00d90b10142485400491a71aaa486c0af8f5d026600cc02d8091007a1db2004c02f00aa002490c809d0b5640c40479213012e11e4748812902ea1e9c059800924320274818808f242600bc04b84791d22012403f837300ae001c90b8e150792026420285810739025e047921300ae025c88580ad015e02ce004813301b102be1e48521260102b6004809d2062023c909804900c2015490c85ab0b0e001c00d90b1005e1e9c407817502ee1304094812b050201ec251915d2416092412980b31b8a13b499f8566812f002402a92190b5602b404b8be50f4e2afa04bc01b21620284047921300ae025c02a40ad803642c4050808f2426002402a92190b5613044078be5236a3554282848e812f46d46aa85050762485202bc08f00ae484a047c007242e015400492190b5602b202bc42b001202748188055243216ac01780d90f4e203c02b817480fb0104267807d123e23a2020c4a105e64eb201cc47f018100267ae801b2162025c909804100aa0024215805b0eda112490a835d2216115405e8039243a482c00c8476801302bc28280972426001c0178e131c2a023c21e88f3243a109c30a87bf0c32487c00487b104fa09dc9088a652405023e04b80af0a0a006c909805502de00bc0689215260200940478039020d034673686010d4e487c34b87b28073001c90b816115ee00e2057c01b2162025c9098041000e485c057910b1eba0344071921511e6199a071c02f0a424c042138eb7004a10f46e1921d2422185409640d1803642c404b9213008210ac02d876d043a371c2249214817b00bc137826b2422480c0328dc2815f006c05e90b0812f015400d90b1015e442c04b80bda36a4c243b993871eb9025e282850b012d02be057915d02c2018c06840b18a424b5a057cf5d003642c4003921706f2015204bd2d72429) (ReplayFast.packedGroup 6 0x7a4399873103da4b1c42f84af129a27f20bcc85f258e2162073c06500d208dc1e781e90e661bbc378873101ce3ae4757885f08023a9c21d8d4681cf0194034823703d21ccc37786ed0de21cc4379820b0402039c25881791a8234c469b848104be035c17481dd8a9e06cc7104179846e0f3c0f486d10e624a0468a83f70cea08ac015930081cf01a4008823703d21ccc37786f10e62100423c885f095a34e47008e1f07964e4c14e876f1b164e9c48882791bc6356c749406580d208dc1e787330dde1bc4398840d00ca10dc218843500ee27747528201080212b41e58407002a48cc1284077802208dc39986ef0e6a1bc4398809b01ce00947534065881a01a4032807702f2351a0ebc50b0ec105e604d8011046e1ccc37787350de21cc4073c20b051e27f423b82ef258e0ab44a68dc3071612bc74c85d7053901de2068237079e1ccc37786f10e62351c6a0842d1a6e100425683cb080e0054115867113f9019611b83cf0866350411b83cf085e18d42068d37004b026c00882370dde1b4436687350de21cc4200879f0912089c115867508ee2a9c1778d8903060ee40ff8da2804701a411b83cf03d21ccc37786f10e620194200885f004601dc21b802480ef01a40328255010a1bb437786f300ee33e43a280ec80ef0c14010808502f21ccc11b81e90e621bbc378840110be004436a87350dda039c03b81d707b60d5c1ca81dd0a9d075e11b86ef0de200a41e787330da62b9448189dd0d4a27f203bc6ef0de208dc20087330e6a1cc40eb84ad0796101c03b860d03124e720ebc2370e661b4c04d853d1af2159a073c6ed0de207a44248237079e1bb41be80e682f31ccc11b81e90e621bbc378840107ba1b4439a86ed0de6075c33d846d053a1164424817904ae039c2798819065a2f8a12bc6ef0dda1bc463e8cc3065e28542aa408580421bbc12c406580d208dc0f487330e62095c032885f010a008a032c23703d21bbc36886ed0de21cc412f80650046345433d859704aa008412cc6471601095612a82391c9e082c71c42559c0a082c6fb408584ae019611b83cf0862009669582391a45008e70082391c85004611b86ef0de21bcc0118065002200940308407010a078c12a825904ae35ba12cc2370de21bbc39887330dee0f3c376825f0e8625741f1894a84af37fc11c8e3e84ab021437882370dde1cc403286d100ce19ec00c83cf03d222c445988ab214622a2042c1e9046e009498086f10dde1cc439986f7003202141e7873504ce134410389dc84a3389c13d8eba849f1bb44e241318e661cd43988d471bce35d47438969020604c41fc424597762edc3488bb284870b5499542378a925002111c4890801088637686f31462217452642059a62001c21a8e770c2a07d613d8e8a83db1ccc37786f10e62026c23b86f709a107a637681e18a663bfa0eac6ed0de6008401983a10d2a03420e9c2b91441074621f8ea48393349c69c86091a95067e0ed819e838b33d45138a790701070e5e3931882bf46dc0af8b512085055e1b68157262906ce0458344835f09cc13b91b2819303240d7846a8193152c0648caa835f1d2c65541ad864e0aa20d3c7150df103969e480e51791067e2778050810f1f0c2c187dd06da07640c788850f9d00f62bd8087007906763a18b88832f1c6477f85330e96107c0108cc50e39061637781d282ff173437787130ca205fc00c8197030a17dc39581f3147650cc20e8714832f18e40c2c445030905fe32885cd1ff242f432880211d1217343778713083a189451d817f0cfe224c51a417f8ca2008474487130b9a1bbc85e8625147610740bf894f1f0e4a540cb9299088a19444a790f725061c5423d90bf1291065e328894f085617342f084431f3e43dc950928325820ccc82c417f8ca200844a78185083a11240bf9298830b17343288ff882ff10ac2f08021088a2a5c9418f9f08e600dc94a874b0c0d05f69d88825021a121c953417783ee34440d782da82eb194c1fd4171943a041a0b7c74702c905b63a2816482d308bc2a58ed282cb1d74665854b0c3905860b08239047638d20b0cdef046e37ca0afd1b70fe608e48f641598c2a197a0a9c7c5262503962a580e482a30acc1f382f4803f05645db88b7031e0db42be853f12ae14cc2a48c8b171a057c65a87b3003e331c42480bf1ce605440a98109207a1bbc1458cf50aae4cec61741598a7e15240ac80011719056645b818f06da15f4645801f017e39cc0a881090a66152465a87b3283213640a98159047a1f7c3f18817105a43f462d92e7214e05820acc3770f162dbc1c28d0c82a701a425984a12316316a00fcc8b116e063c1b68159062e0c140b28bb7003e0e6c58a8b6f0f82331c9d88153159e34320b2cc8b02b214cc65a88b7031e0db40af8cc72686205c0b2882916de3ff414581092651059618b8305226d057e08d815282b314cc65a84d9116e43240af8bb7071613242658c5b0f6643f4409881d104a1f2c0ac830513b2026c7628dbd0606234c0848161998e0a2c2ab4159871205620afc15f171a1524000415f82be14fc645415f803e0ac41bb815f198e4d0c58a8813103a0c149d887cb1b3a24cc7628a79152233d410f84851a0d057e19e8377116e063c1b681530212058c47a83051029054e2be81530ad61524a0c4159a89a2dba00fc18f0afa)) (q (ReplayFast.packedGroup 6 0x934033867b0d46180404280e701ad019ea0c8549165900ee0d281fd004a004401d808900ce26c406080f301eb395c1358e3881e71bbc37686f10de60acc17a83e701af27141e740c180221cd40a240a580221cd403d94611d35022600887350e622534132407b8dde1bb437886f3011100ee1ee87330dde1cd437686f10e621bcc257803b03ee180404280e700f60f3c2a48e9b01130acc17a83e901ad02166a38e6d1d5d01ee6988e771cf600dc746403b87ba1ccc39884af0dde1bb401081f31d0e35a473d847f189d009600886ef0dda008c10a8625034a4fb40108e8708920032011c6ef0dda112c0ac40118e661bbc39886f303d208dc1e78011004a021431a802300764c041d88d3703da2164963885f00f6084c129801c80f708dc0f48025079e021401d83b11a6e1ccc39881ed00222164963885f0136008c6938335051e09241398d2a80ef00bc32282b28077008c042863500ed008e042807b004a008c11b83cf03d21bbc37886f3047e07e469c80e71a4610cc20080291a8211e424e82ef0b76343c2d48d1f0076392c06081291196344a042c08904020212044c0250046004437786ed010a082c6988d2700420224143828d02260b5c1698d171b8634d2044c021004a08dc1e786ef0dda1bc4379802f05660bd41f38d3700521d2c28a8021004a07a416b82d31a2e287469a4085804a351a03dc089004a08dc1e786f1010a08040fc81ff00f6351c69880e700421e7c07b40858112009411b86ef0da21bb439880a5010a19d4079865f1a8d03ce01281e9046e345469c83cf0dde1bc421980fd04463502042c025010a165c698820b1a8d02960448025046e07a4376846b084e0722044c0250112080407a4097861228b2044c6d10d9a18ac83a807b8e621b440f482371a2a19d401287330dde1bb437881f91a96351c691859700f6217c200825f1a6d01ee2cb802503d208dc68a8d3d0dde1bb445691311a6e34ac2f2866519e10096012828700d31bb49fd4025804a08dc0f487311a2a1ccc044885f115a129c98080690dde1bcc00e807a811307a411b80250dde1bc4200808904020fdc04b86ef0de208dc012808923de07a410386ed04be0ba40ee93f8812f386c13d8ea881131bbc3788237080207a40128d15079e1bb42a785a912ea022421f81ed1d49022675a8eb901123a9a012c023002208dc04b82070402009470f80f308ee4b1c23c860b014a35c412482731c8503ce04b8207004a38041008e1f03361bcc1058e77004200d40118237079e07a437786ed0de21cc494084010052016423c854f0eda1dbc30593690f5a35c413c937911923a4c6c58971143a2c2409d8dab1b6a3722012c0970402082c1038023046e0f3c0f486ef0dda1bc439886f3086a10c40a18e031d4a39fc7138035080200a4010854f08f2182c2d48025119225c40bc80f31b5e0b5c0c08a83020206241598d8d0c8602320c0c6f10de6379408381991ad905e62d486f31cfe008439986f1030237942de908b02f206660948b08828708dc1e78431086a025c10582070c6a008c008827f0dde1bb437886f313fa1a3423b92c708f2182c052828701620acc01782f50d7a4e6443140b19cea12746b44097804608dc1e786ef0de201942008479012e277424e860b1ae9025e37786f1046e100423c8023079e10fc21b8ead093a182c6b8406581ce025a011c237079e07a437786d10d9a1bc4379823300460074844820703f242e42128098804708cc11b81e9004601940528d1525ae01ec6918d37016208041fb80f59a4e09ec6a540b1846e0f3c0f486ef0da21b3436a86ed0de21bcc3698d470bca153c2d886871a862a9c19a8d31065e1924058407b846e07a40529301002e4b5c04d83cf0dda1bc40c180f50a9e16ec0a1843d1aea01ec6f341438de207a411b86ed0a9e16ec04d8d6f1bc201ee03d81291be22a9a07ac1e9046e4c0400b809b0e661cc410083f723de0bbc07a885f00f604a42d48d6d154e063c0a14183806e00d46ff4143835e376a052c09b002208dc1e786ef0e6a1bc40a1820b13fa11dc55382ef03064b1c1dc85a90d4a370c0b58d8902c6041c120829d014a35c468784311add029637786f1258e090414e83cf0da250649b38315025206640528d391c02422c6f140a583a2348c69b8d431a2e346c1e18043014a075a0e8c4311bfe422c6f0414381b621ec04cc09901cf039c07ec42f086e34da06dcd751ae210dc6874077846e1bbc36886cd0dda2f02032c0db004600941198237079e01946a08ead086e3ae4105820100ee39fa06dc023004a08cc11b83cf00ca226411b83cf0dde1bb4105820100ee081432f40778de207a411b86ed0a9e08cc011802500ca024c1e787330dde1bcc0108077215e01ec0058013028605e464b85bd056603f432180db083105e62d991ae80ef08cc0118025012638840d9828e80cb024c11b81e90e661cc468a88ad094e01fc00b9300804b08dc1e781e90e661bbc37887311ae600946b7840110be35c421a8d0e804b08dc1e7843b1a1d008e0118069046608dc1e781e90e661bbc378873100ca01dc012817910be10040f681d11a6d07b621e84391a8105e61e788971d59009631a8237079e05e401280e79d4610f469c407780ca01a407381791d5e01dc1ee81ec82f3004411b81e90e661cc40bc41ed846e) (q (ReplayFast.packedGroup 6 0x9631a86010046004437786f10de6019404c86af0d723aec3128ead086e0f3c22b81f1004a085c933823300be1db43b7821d274e4b4c75983cb1192237c99a8d72804b0c1401186351d5a10dc1e7845700221bbc39a873103f6027401a8e331d1a1dbc75993a7079623246b9826912e62e6c23c812922b2009486040998c020194011809903e610ac05280a78c9a184432540a58fce283204ece0303f639fa04cc3cf086e10fc7568625012b09c475d40658046350403283cf086634e431282711a9501960f986010dde01943088b0080cb10ac0118d410d72004437787350dda1cc4379864d19ea2dbc42887fd043a1ef404a8d3103f6348c0328a79088a09a469c88c925a634f204ac6ed0de62e3414986f119160044377802f060e14dc1a28285196a08cc0e240858da21cc420f831b0b2d009617486350dde1b3437686f10de609ac11d82f900a64ea46bf4023804618d40128011042e01b619a806880cb348c2f28d36807700440b08d651ab208d46b04039927639bc70482351ca5008e012802308561124227845500723a9c6a38eaf00b61db410e803b0a0a371a01dc023085611546a38025089e00e40088e6b1c0a016c3b6821d1d4e00ec036816b0b622a946908cff098e02540328131047635d2036c44908aa3abc2278ea7078610ac75e8417082a18042858db30d4e059c30086d5010a0bc41868d1105b5019618280a48047008c01d806d0022019404c8e5704e23a2a04cc011040602649e28e0e813309b403dc2711c6101960088adc808709c4761402380f600ec021802500221a9c09c802305c60192011c6a70b0e1b3437686f10da6008c30b85df064603fc353860100221b5439a8c0707220cf42148353129a026404e826d1c3d027604e826d1b3502761368e23109636e204cc0111cbe36846e0884b1cc501961e780110dde1bc47358e05042202640328401093a11e405c8d74813318949f6802b084501ee01d806d00f6009400882e315920c8c106407b8152004403d80991d7a399c101826d1c5502660b58335072901ee0088b5f125a3a0a036c0a9004a004437786ed0de60c1410b8b5f041a197c01786170c3601b43a880a70b62399c1388ebe80db008439986ed0de61b4c2c3806d072a03440858163059615a42c780b6808702a401d86ef0dda351c32f80430b62350c03d8ac90c36080c69c8d3100221cd437686f30a66301c165806d0a16345a03dc0110f01010e0088d2f0112004437686f304062d7c698802f0ea2029a01dc03b1a8e115405480110e6a0eec034403b8086180403d803b0856112422784551d5e3a9c1e18e330eda087420b403b807601ec0128011042e04140088e6b1d3a00d439987350dda1bc439886f30776379c1cf8103161a03941fc8129018a26a4476403b80f6010c0128099013a02a401d85a9020e080c05893930ee61ea41368dd70512385a058c0111cb209e4707403b81521bb437884cd0a9e11e40838505040600ec26a80350022025402c876d0ede4da49d380b1236a3682058c26d12e6357204ec101017e004404e861b0076073204ec0110e6a0eec1e786ef0dda1bc437981030272027421881511ced0276008809d1cb209f4737409d813a09bc747409d8dde1bc4379840100521274465812927261dbc9d38035173635ac7228d56813303fc39a8011076e01a203dc025002237cc1378dfa80ef0ca464440438022010c735826f1d39019e0df8ac280871bb4377809c8073060c69b80431a45009636886cd0e62009401c804f00ce01ec10481fb0c5e24d4012803903f61b3410486d1009e019c31786ed00ee11ac35080859172238a03bc025007207ec36682090da2013c033862f00f601dc2cb86a11d5e38bc761860927fd01de3688731126900e601c80250dda0cd44e2403b820635ec13c8d84807300941e782090132009401c8209002239ac0fd826d1c5d00e601d802504120f3c008843d03f6349c19191f7020a0cd46898d1f04f234d401c81a1072900e637786f30b5214cc9808d15003a34f413980391a560934687403b804a07ec00880b11cb900960db84b30dde1bb43798025007601dc69b8085079e030420680db005e0acc32280d681b7004439a83bf28c2365206bc3cf0dde1bb437982b30ff617ba060c3cf0022397403281fd016309b470d4085804a01dc01d808508aa00840088215034a00fa042c6ed0cae3a9c00c85490182337203bc44f010a0044697803b0e661bbc3788731079e100437b807703fa02261368d2680ef1bbc37686f31a8e030403b40858dde1bc4042844f0801021637786f3010a0074119804f00ce004423c849d07de182c1e78d6501b607f41368d5c810b013c37786f1089e101a03dc6ef0de20f2c2448408807700946988e75009e00ec0fe8e8700ce39dc21b844f079d019e37786f1088621d201dc0251cea34c400886ef0de21bcc10a845105f6422423c80b1003a08cc30540258dde1bb437886f300760094033807a804b00946988e8b010a3a1c9ec843d0eda0f3c10e88e7089239da042c02503fa07d4003403b80221cd4a309400804b0f743998731004a02940428ac501810096008803b042a00946988e77086211541e740858dde1bb437886f3014a019e15982f507ce13141e7403b804a0f7437786d10dda1cc437981fd034a00ec03088e10182) (ReplayFast.packedGroup 6 0x55c59893d3001a08a42de406585ca1aaa02fc22f0a0d017629f858480b70db419a857d032a06cc2688c96803700140c78ef306d61a2400d814b043601e46ee91a12782434c58e405384960c3a024c36d029e1b5c37e40438d22263a01dc63f079d00e60028aca806714ec1e7402f87ce19144364025896e0f3a011c3e7079d006e002808e80330c740bf80f0801b05b4006401187d217b4185400d8022003466340118a9605bc89f400d8e860592002c019000a0cd40174005804a0044011801b00320f3c0068005041a085431a8657079e017c01980110e6a301ca0040338ee61f540db86ef0dda1bcc3a98033056612fc9e188470f9600e401d831305260aec14986f30dda1bbc15986f101ca2e9406340398de61bb45618745019500ce35d8e7e804b0094036801116be01a2017c24f079d009608286ed0de6004400c83cf001a00141068215036e18d432b8025005e00ca012c025006709b400340258dda1bcc5c680110dde1bc401080ed01d60e841a28115052630b4097401b801a00140444019801a0014044800d000a008c00c826d1c4d00660068005087610d421f80191c5e386c70f82d900f50066136800d800a008c0088e651a5e383c006843b086a10fc72e8e5f1cd60b649e2400d804a006401180111cca34bc0028e0f001a1db49b486f10de6006c182820d00961e1c57780ab1b8236d46d0401b8022040c72b40198022360c37686f10de6006400d8025011a00e40198e57066a23b43aa83cf0de21524004403980721bc400c86f30dda023427580230022001470783cf00860c1406382d1041a085426c81b70cae24e423540438de21bcc37680111cae0cd427140398dde1bb43788a1518f900ce00883cf000a383c3768305042a195c0f5846a804b004401283ce803700441e7801b004b15241a2939c80371bc400c86ef0de61d0c32186368033004401083231cad003602f801100ba397437786f1085610d472f83c9115a0a742814005800a008c00886ef0dda1bcc0068e6500323ae400d8085004a0c1404e8033037e08d467a8e490506344418e8be0806700440118005001a006475c802503f61cd4398804300920982012c023000a003400c8011042e39fc01080248033004473282031cfe0084688826b1c9100360028033003200e4024820300221bbc3768053001a021402d8df30d720cd45f785491d41016e04286ed0dde1bcc00d81bf19ea0cd43a9805a80a700447358e05046a393a01cc019000a00e4024c3231a2100e600c82030022001439a87310066098401c80438dde1bb404280528073004473582710d4e3b0a00cc0330022006400282170086344401c80f500221cd439882610dde1bb410b865f0092518438d86ed0dde044c37983a1012d012637786ed0de60acc110803b8a92028a01cc0110066001400c82170086344401d80491a22004436886ed0e620d0c33b80388093004439a8731000a344413093f912560edc5af801502ba45a40bb40438dde1bb432f842b0022008472b8df70086012411982351c7234743e893fa809338cc3ba87650022395c024874f0509010e37786ed0086197a02dc6ef0dda1bcc0324043804237dc0088e570856016c021406580ce2f8202dc0210093004435d8e56808738cc3bb88110eea1d9437786ed0de62e3467a81bf267a0a12019c019000a008c00881fb004a008472b81fb03fa00847438085113a069435c804304661bcc37786ed003606dc3688731016a00cc1878225043209345db8d6921422f1455040438dda1bbc67a87330de21cc4379926711c239d425881c680671bb4350893b1d1500960fd81a503fa0014008803e803300140088019004a06940fd8d31004200fa012c0050032351c04286ed0dde004469780231a821ae467a86f30e6a1cc46918a7904c23444171826f1a6900660118d41002234bc00287350e62080c0fe8d311a4600846888d2b04c208d400c86a71a95006637786ed0d662a4453e81d51509001601180110dde1cd437686f10e621bcc00c8025006600146a38d410c36185c32b820303fa34e46a583cf1a6209a4691842d0d6634dc5c6802f0052012415a8345116900160128023000a186c30b8657079e025421a82711d61001600880230066009400c86010e6a1cc475c82711d86189475789dd014a00140fd8098800b180402f876d0ede08749d392d308423ad41e08005119201946ba4033804a0064019861b0c4a010a019c023014e07c401280190c021bbc37980331d5e41d44ee80a524ce381401a805b0eda08749698eb500e209ac72740338c2e195c10181fd079e02c40198eb1086a3aea058c8c71c0500ce1e786ef0da21bc439880331d5a10c4752939308021db43b784790fd24e9c4b98d73119219d4759911d078e118c3328e4880671bbc37686f3086a1acc0198e76814f009400c80230dde1bb43798d471a82185c10181fd1a9634c469186b3006703b40198a78814b277422b83ce813309a470288c9006a016c75a8a6b0d25009600c8023002239ac7328d2f0c36397c21a8657079d006605280990022009400c87350dda1bcc0fd8e57005e15e41928b5e814b026400880251a5e008c732843f079e18046f98aab0eea07cc42a80a68133004401280230d6a3992038c6712239019600886ef0de21bcc0f8821724ce237c119847900e1)))) (q (q (ReplayFast.packedGroup 6 0x5e62a5822f17c605e40bf80c5024501e604580c500f105fe29f8f3482f314cc0d98179063a05ec33c4179817e15f411641779fa60634798416f82da475c8ef813d1e8905b60b6814502963d1a0b6cf41028247620b5cf03028a43ea0b2d2970aa645e20b0c1bf26b505760a2929882b31524033406980d2045c08c415788820f3a0aac40f079d054621683ce829710cc1e7414988620f3a0a2c435079d050e21d83ce828310fc1e7413d886e0f3a09dc439079d04e621783ce826f10f41e7413189760f3a097c411079d049e32283ce823715449bf400d8ad2003208cc56b0019045e236800c822b1664006411382360032088c5770019043e2b8800c821713a400640818e4e0032030c0610101013638781ac8097012c026410586d608c2040c5af0101040e18f83fe8123235c4dc408d81220f3a01cc29505260232016c02d007103fe01689c681fb00b40e2401f805a007a07ac02d026d03ce016846a81e300b41ef40ef805a13fa076c02d05ed03ae0168a7881cf00b461640e5805a071a071c02d25ed036e016831281af00b465a40d1805a316a065c02d144d031e0168a90818700b454a40b7805a3432059c02d18bd02c60168bba815f00b465c40a1805a2dca04cc02d176d02360168b10811700b45834089805a2dba03cc02d145501de01682dd11ba271a028c3350559010e4dc905f07ce15241e7402f805a08bc0218287011201444e381bf1dfe01dc2a483cf07ce02cc422881b12f60554045803905ba007c017824480a300b44dc80510d3e3432028c745005a3bfc03b805112761a3485e8653045e010c685802d0d222dcc14985330a9204dc65c83cf09b24efc40c8813103a20243b387cb0cc60aec03c81b7166e317a044c02d15222a343488a9480e300b40884051805a24ec34690bd0b9a194c1178043050e0a3405f80c502aa0db40c3805103b607e4773871680a3194ca3789470e6e1a143204043805a2c1c0218b8c80670264147402d8c660fc44678743005a165c028872f00661c643a593fb0bf601c45b88cb3036e1d62016c0511df600b439780330e3219fc3a593fb011a02242fd80c50ae22dc489b800c811b1c643a593fb090a28a2028c74b00a201c40db872f006632cc5b890110f9621fc0a4802d17723bec397803327f212145148f131e55014677d802d0e5e00cc0cb887910ee1f0c1da881f0e962ee414a923f27ba28a40db81270df20c8c1e78d03011a11941ee8533018632dc3168050811b2a4c3ee87191a12470c1bb831727f501b62bd80ae805b00b458040518232229433f85cf033e0b1c01581cf034e213c028405f8af6022202ecabd13f500ce010805e805b00b40108646805b00b406b80a105d201743ec803280bb01740464033811a00b405082e90b02035c1b9819710f220fc058806d011a32544678dcb006502860db80a101ae02340a081b700da0234321841f032e21e441f85ef07ca0f3c29d8643083e065c43c883f0bd21b1c3e1822f0279028611785970c8e065c43c883f0f86032a046c6471df6065c43c883f083e00b406b93f900da17440db87d905d101b64d9802d8e324fec016872901b500b601685750e4e035c34480c7011a01b4071874b19610236036802d0aea1c9c39782b10c8e065c43c885b107e107c06b86890b86400ca1c83dd036e19ac3a7808706d60dd405b406d8e8600b406b806d0aea1c9c34482330e9e1d340508087011a293a036c647032e21e41da82fd079e30bc37d802d0aea1c9c39787c3107e21dc20f80d70d120a541cd80bf00da170c801874f0ece0f7426b81e7010e0dac072406d8c8e065c43c82fd079e0ed4617802d0aea038c06b86890e4e1c643a7808706d6039429f8bb4805b038c3978647032e21e43ee87c310ee035c00680e7005a01b406885c30e86289408692a704ea08f2036c72f0c8e065c43c87c301ce1f7406b802d001a01b4296874b1402191c397819710f21f74086823d06ee035c2968b170e9e02da036c647032e21e43e1872f01ce0e6c05f83b505fa0f3c00690950bc21d0c633832301de01b408340e781ce1d3429f80a081cf191c0cb8879076a0bf41e7800d212a0672071c71927f61c9406dc0d7011a233a06cc36d0b0602ba06bd35527f20e8420f8021032e21e4485872e81a31bec24540cb920e043a036c53304b2107c01080cb0a5a08bc03640cb8e32061c367406787c60f3a01cc03906da4fea01cc067138e15249fd803900b5019e182802127f601060c48549102a0c5c2be816b02c6019c02088b6811b1a242bd808c818f2cac04340a781b2029a060cf270aa63ec205cc9ff13be038c4e540b7979e02e42a580b681731d445e6402da7ba0e6c0db802c816f2f3c3a58bd0800b001408b40b5800a06aa058c00521ad02be00282cc8157001477240a7800a1ac2052c0050d6d028e0028916813b00144c84099800a0e9a04bc00525dd02560028db6811f00148f4408d800a4c3a044c0052079021e002873c810b0014375407b800a26ba03cc3e321e101c69fc825900e2017c11780510baa1c643a1874b17c63bfc46e8cb317721c74043887880e3096402885d500be08bc38c807107fa196c05f8b670e3a21e43e187430e962f8ca268b7080e309642ea805f0e5901b638c874d138202bc4f440698aea0032033c005207a3b9418b818f0cd2) (q (ReplayFast.packedGroup 6 0x14e4212401f800214e40b8401b8a9a000200cc0010a9a00043ec8c610b060db41df83b9045e2b5c2a5860d0366012403d81a102c64c5400d8019040e078c00e8547003d006600081b306da0ee403d81630b064c5400d854b0342018c8ab8c61077e2b5c00c820103ee00ac3cf801f82b600f200dc5830102021c24b8118803300042c1836d077201ec0b1931522ae14e4213854b0342062c0d987d9077e006c2498497003200cc0c481bb19321824679401b8002160c1b683b900f6058c98a91570a72109c63081670a9606840d983bf0fb217740948399038201346be84a50032007c00d8109100a011a03dc0010a9601ec031836d1029007e04480c1003e05148fc9133230a00d4295408982860544041cfbb0aa63ca2031c00106da0efca1a8201040e05ec6a7806310d101f68ab800080f3000437e86590db215fa03bc54b000101ce0b4800080e31634061406d9de20514866405f8e8a275a02dca1313b621b44f24057940a1332021c1391f7900e601c81410276052c7d7403980723edc0a88fc080834b140a48fce807b00f40208043008e04dc028c1131e59011e9588553230d010e0a0813b01810106020814102763ed2020cfcd026e4ad201ec17718aa050c0b2403982860514957402f89aa00b6213804e803f050c0a2922280373dec1398f66803300647da8fcd02a23efa00cc019028605149564019a56a052496140119f2e057494681412511003e212804e801b1d1c5b0400195aa015c77f8349001e00043a280e327f6003479a812301da4d6c1b080110166076403680ff037e010a008c0011e6a1d141a481e1015e13649ad800d02464fec0bc8549004a13d48778174801f3bfc299800f00024fec77f874515624d6c00682b100f2048c79a8295015e0e049a181bf102600e407f400f80024fec77f80110e8a2ac49ad81930042028400682b100f2048c79a8295067a043c2998549015e03d404584d90b0e0e0427a85bd036e06fc40c8813096603fc3fc8809001e16fc0ba80b30d0a029c88985f907ba03bc31a8156802300043a2800d05623cd477f812300f248fc3e4881b0a664efc038400da7f61f649fd836d0002003477f8179090a0cd48648c0700a206cc2bc8e21137214cc2a4802f06ee12cc3528b5b0156076406a8dbd1e6a03c43a28067015e13ec051881901e6202400c848301220102006c00d1dfe016c07f93fb06da00040bc802d066a0af42a480410f8e049c0238843287226e2006c16101fd000677f80111e6a4fec0bc857b045e2e3400d803d0d0a031c02f8099000212141b6814f031e4b9497389b90ffe1b8c040821f001a1d7c3db83dd06ee434c1a8400d86da0c14010804080034fec342805f013200f4063822f171a05e479a80cb001a00842a4800100722aba000d3fb0112031c79a80b70a660002006c68500be026401e80c70af605e41cd87c12762007c06b803900fa042c08a89b91bda003201cd3b109b604340be80e0803f05e4a33401b802208bc5c6857b27f63cd407f85330036032c00f809900be027434080eb0085007e00d80d7171a0a5455880fc803703fc5c6817900360db403b802d031e036406380eb013226e410f824728921eda008c22f27f63bfc55893fb1dfe01cc36386c5171a00440bc8f3501a2007c0db82bb0f92206c0ac84f8803f2e349fd801f01e617144dc848508ca2404041808e803f4fec19a8b8d14fe444c4a38739032a014401c942d0a92007c047cb19011d01ce5c693fb1dfe064c05893fb016e034479a853302f2035c2a4806700e502c614a8293013217fc0444011a7f63bfc0bc8f3501a203fc07280b1045e2e34075801117d6102a058d3fb15623bfa053c5fd08ca16fc2e689b91076083c079407d8b9e1c9408b8db1062a24d40d8807c81474c643fb809480ef028c03b4095825e00ec0ab408786da021a027c18301cd013605885c7028a4a2c8bb8553250d001648e85f5009a1954002404d809e08bc34485450a69001648e85f5009e00841938cbd0e1e00143738094800b0c9c010891d0bea32f4002804f0e1e029a002c005123a07f402681cb165e24d2002c91d0bea07f40108327197a1c3c0c686e9000a0cac1b581050205063648e85f5009e00841938cbd0e1e02562a28094831303242c78e6882bb057409e814b1f3505760ae8f9e8307060c7ca814524f5060e0a881431f2d06060c090ca80fb042c03e401187d20aec5f587c9103600420bac067067501e603c8f0a82cb464496885532599055677c90e9027a437a089cfc50aa63f32084d1dd23b6154c8a840e7a4fe3e6c0a4928881c30d1c4dc40c3825e4522047c0d10196039c5ab80c680b73bfc04780c300b64fea061c0c30d0201da043c111010d030e3ec93fa8163059494840918226044408c406983a6286202dc54900b500e65fe8d89166100060768385000205e407a810f0122161c5f18039030613c426c84f501da1d1440980fd27621d9c9e3834105ce16fc08482191372046433f806911ae05d4353409181ea01c43a28be309b21dac04c84f501fa204c44393b10e820d04173868d04320242045c0f5018602c4785829909b24fec0bc822f0a92022c27a8381102620740df81bd03724ec440f87670f961444287944d01c204bc0aa82430ec6470c2e541838e8a035a0c0cef1029243320bfc4272199) (ReplayFast.packedGroup 6 0x25ec409881f10321fe400480cd0a7218d432c8034803f0004039897b1026207c40c87f9018a06dc00480cd0a7203e400786350cb2007c01ac157005a00c63a88120805b01f403984d90a2204bc2c68a89037e33b200fc00100e625ec409881f018a002429c807d0262048401684d90f05003e00080f90a72001403e8ad7042603dc018812b0f3e00e2004c001019a14e40028ad700ee01f4008807300320024505800f0cb21bf437a8035006e13ec409881f007a041c06f804115d606dc00f4041800a01dc03e80730d920a4c5a182bf0a2500f6000801915ae01dc0048539019a003c32c8035006e13ec409881f000a1bf436e80650dea00441cc8a0b00fa01cc1178b09002a109407b816d036e012c575809f0d920a4c5a182bf0fda144a01bc07d002208bc56b83dd0276050c01c87711df900d600080cd001e196403b8ad70012006429c800500fa004411780311612005421280f7036e00cc1ee806700f213346238c4900760102019c001002201dc5058ad70012006429c800500fa01cc27d8aeb10320a4c3fc8b4316a602545aa400f800201dc56b80090a7201f400740318002041c29c807d004205548748ef914da04dc86c40218002001406687230dba019429c93db000e0d841ac85791b85003e0078020805f0a4c342903715d500b6016812f063100b68a485ab213500860028077002201cc56b800914162d546688c9f0fae29d2007c74519b2334c6518023038500160008011073200841528631000e003c018802d000a47147cd810711022cea002c001000a18c4010853900ee01f40c8802e800b000431882a5000e00840168e811262004456b840100660dac65682870d1215e4251800504d100ce01980310ea20062019c0010c620a940038021005a14e403e8a6d25120f7401894350c6a24c40088073045e2b5c30280c5006500b60008031003218c4098802c8067016c4e940318002003c29c8631054a001c010807d219e00c4865815102fd00c60008631054a001c010800f219e14e403e8a6d00d9003e0008631054a001c4988021002208bc56b8b09053a00042a6853900fa00441178ad71612003a016c747004f00440398ad7191a0314514401982f200440398ad7001203145054007815201dc0038018803b406413c835a800f00042668007025a126455a8489093a068400880210e1e50d40748cad05de007485f85f107e624d40428865004e02ec08f401d80222b5c0148547023e089c00e4027802208bc56b801d0bea17c40af818511e200ca00ec011045e2b5c014854711964bd4478815f0065001e0009157000e0bbc9d99437036a015a003c001000e1c3c00cc4d50136051a003c00705de50da003c00705de06d2003c0010022033426680790e4618d401881a1095e135422c802d01361a9c6f5845d072e008400c811710ca001c106815f03ca0bac0f7877b07b202140858107017e009c00e82a6804f01cc56b8a4714be519c534401d8e8a0e1c5424007819a00441178ad703fa03ec0038787004e0074019c05f13a500763f7896300d218245b48a1a80330e5c01083bf08ba03341178033012e006401a801d02b500d600080210e4607f400380cd002201cc1178ad7016a20dc0138181141600d43f789630c12049201ac74713ad006600080cd0e460044106815f0ef6041c05f80350e8e0064537403580e62b5c5238b1514bd00ce37283d702b6014c3394031899a127c2508b2d00ad00b608d8055022e0292013c4750a8205244a14015845e2b5c00a802701b9006e0df8a85275e28f200cc00115ae002403989cd14ea03148ab865d14e2008c2924011830e004200bc6ff0e020322009c29505262c4a008c019003601dc266800106da0efc00d8017003215b403b8011002614e41178021077204a456b839922ae062c143820703661c5c39180cf0db200b44c493d11d3e01d476084270f12023401c80311f66010c7e74031806200ca016c129045e1cdc088813f005a054c2fb803d0d4e19dc00e8472805b2b5c1cc90e5165e36040b7802d006200cc0a0830120d100ce18090668063051409e830120d900b60bb802d02960142016c0831f7d0046000836d077e006400b856d00362b5c8ab82070e4605743868013005a3604008401786da0efc1438016805700045c78722802f000400d8ad722ae005c32c8931003f03dc3cf80bc802f00040d98539003e006c00c8077099a455c1b683b9077e005c0948ad707321004015804f24da24dc0198031209e47043f28b0c8063050c01840339e9a3cf44de86bf1da900c67cd8805238900ae00081b30a7201dc8ab812900e60e64010871701f200ac0188033006e2c3480f919f092206fc365403380423b7c7aa8f151e8a1f940b98dbb0f4e08e43e98f7b01b6344416b8f668063008403b822f0732050c09d80311b2e3b2c7668ee31dc23b1c10085ab1d9e0b5c3f040318efa1dfc3e987a901b605cc7a38f0304021eea015c073073200ac0188ed91ea23ed479f87e50b5636ec6df81bf0d1500c60198035006240aa019c145004201643b78773274e1f5406d8b0d21f2473c80d82d724da04ac09a806e80573ecc8e88c0d23f5007e00d801906da0ee41df801700270004009836d077214e40698107029a0a9450e40178002024c03f942d0026005c022915700ee133400f8021009e))) (q (ReplayFast.packedGroup 5 0x236a006c0770239002e000853900ee002c0d1800b001213643a3800500ee01f4039801919a22d5466b84f5275e204a005c7450013000429c80770012002c0078013001a008c099401380ee077a006d319001a2062007c07700fa1d4466c400d8ff2210c2f380950262334a005c001001214e4002807d00e62dc46818cf7196e0a4c3838023179500260008005002201cc32c86fd0db200241ee800b001a28a45b8802f18b90036000853900fa00245368659000e040403b875100323364651803b025e438a005c0010a7201f40048a6d07ba19640028ad708f2439407b81b7001600943a88032801701dc23c84cd000e0404671802703520552004c0010dfa1b6436e80ad0cb2001c29c800500ee01f40088073017a00ac0068a970bee06dc033822b0e7200fc1d7835700262bac2ec4007800214e4004800707ba002c0338023001e1d1c0068cf6801f1d44004400d8002001400880730cb201e401589f918862ce40db8f1c80172b5c03b8f08800f2b5c03b8f090002002429c807d0022001c00587230dea00343a88a1b140201c4514400d80020024003800b0e461bd429c800500fa01cc57582930ea22dc45b180711689002e000800500e618d432c800b018a2bac5f586c7052617ac006400b8002196431a853915ae01f400887511436003c02e4007800200240668539000a2b5c03e801100e608bc003800b0c6a19644e7800f09f64c6402e82b50171003e40c881310861fe440f800f09b21c1409781570a1e04c4401400f9402179c4ff400b836e01cc00582b5001e00d2005c0010a72001403e8ad7006a084c07b802102561e7c0274007800201cc4bd8813018a00240668539000a01f4016801f0d821bd400b87230dfa001c098801b19ed001e0db800500ee01f4008800b000e041c89a801505de24aa003c0010a72001403b80f927b6436423a8007099a128424f9032801700040668539000a01f4008822f15ae00a42a388cb1256041c146820127b62874005801c805b06dc06f802d006200d6002807d0022041c00a80f68063000406f807312f620643b48843036e00240668539000a01f400886350cb2041c00a892b04fe00c406481210bce1af434a8ca88063204c002807700fa01cc26c86cb0ea2006a016c00100e606dc00480cd000a01f40088131020e005407b86590e8e2a4c0df8cf6803f0004039897b1026207c004853915ae01f4008822f003e00b40988107161210940b585ab09ee0482016c00100e603140db8077002208bc56b80350e461b6401685f900561a140968b1920f100b6000807312f6204c40f8009019a14e401884d9005a144a01ac00100e6) (q (ReplayFast.packedGroup 1 0x2b5c78480090e8a000400586fd0db219640568007032200440308009020214e4002807700e600343a3801914162d5453a8003052601ac1c08c49036e) (ReplayFast.packedGroup 0 0x60cac000400380020cdc000854d00ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37468 : (runProg 6 (evenMask 217) (s37468,get4 s37468 0) p37468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h15 h23 h64 h68 h76 h84 h103 h108 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u44 := (R u108 Z2242 108)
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
  have good : Claims4 f s37468 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,Z6912,(R u1 Z5 1)⟩,⟨(R u84 Z1003 84),(R Z5026 u120 120),Z7559,(R u84 Z1003 84)⟩,⟨Z1759,Z5670,Z1759,Z1759⟩,⟨Z2613,Z6374,Z2613,Z2613⟩⟩,⟨⟨Z297,Z3866,Z7058,Z297⟩,⟨(R u23 Z1191 23),(R Z5302 u127 127),Z7745,(R u23 Z1191 23)⟩,⟨Z1937,(R Z5780 u120 120),Z1937,Z1937⟩,⟨(R u126 Z2806 126),Z6552,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4422,Z7203,(R u108 (R u76 Z585 76) 108)⟩,⟨Z1392,(R Z5414 u127 127),Z1392,Z1392⟩,⟨(R u108 Z2177 108),(R Z5866 u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z3030 57),(R Z6748 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z791 76),(R Z4648 u127 127),Z7363,(R u76 Z791 76)⟩,⟨Z1560,(R Z5531 u127 127),Z1560,Z1560⟩,⟨(R u126 Z2393 126),Z6124,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3380,(R Z6828 u68 68),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3718,Z6943,(R u65 Z28 65)⟩,⟨(R u23 Z1034 23),(R Z5051 u120 120),Z7602,(R u23 Z1034 23)⟩,⟨(R Z1813 u103 103),Z5694,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2656,Z6424,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z389 1),Z4114,Z7080,(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),Z5320,Z7768,(R u121 Z1270 121)⟩,⟨Z1966,Z5800,Z1966,Z1966⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),Z6600,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z647,Z4486,Z7249,Z647⟩,⟨Z1427,Z5438,Z1427,Z1427⟩,⟨(R u108 Z2224 108),(R Z5972 u68 68),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3117 108),(R Z6768 u68 68),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u1 Z823 1),Z4688,Z7409,(R u1 Z823 1)⟩,⟨Z1623,Z5568,Z1623,Z1623⟩,⟨(R Z2449 u103 103),Z6190,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3451,(R Z6847 u68 68),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3778,Z6975,(R u1 Z44 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5221 u127 127),Z7634,(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1839 u44 44),Z5723,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2674,Z6464,Z2674,Z2674⟩⟩,⟨⟨Z457,Z4296,Z7121,Z457⟩,⟨Z1322,(R Z5349 u120 120),Z7822,Z1322⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z5822 u127 127),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u57 Z2940 57),Z6708,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z686,Z4532,Z7284,Z686⟩,⟨(R (R Z1469 u30 30) u61 61),Z5471,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2282 108),(R Z6010 u68 68),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R Z3237 u61 61),(R Z6786 u68 68),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z884,(R Z4730 u127 127),Z7445,Z884⟩,⟨Z1659,(R Z5595 u120 120),Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z6250,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,(R Z6867 u68 68),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3823,Z7011,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1124,Z5278,Z7692,Z1124⟩,⟨(R (R Z1893 u5 5) u39 39),Z5754,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨Z2719,Z6508,Z2719,Z2719⟩⟩,⟨⟨Z509,(R Z4358 u120 120),Z7155,Z509⟩,⟨Z1368,Z5395,Z1368,Z1368⟩,⟨(R u57 Z2099 57),(R Z5850 u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2959 121),(R Z6728 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4594,Z7325,(R u71 Z742 71)⟩,⟨(R u126 Z1530 126),(R Z5498 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2334,Z6054,Z2334,Z2334⟩,⟨Z3323,(R Z6810 u68 68),Z3323,Z3323⟩⟩,⟨⟨Z910,(R Z4963 u120 120),Z7488,Z910⟩,⟨Z1714,Z5641,Z1714,Z1714⟩,⟨Z2560,Z6318,Z2560,Z2560⟩,⟨Z3594,Z6889,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3675,Z6919,(R u1 Z16 1)⟩,⟨(R u84 Z1011 84),Z5037,Z7577,(R u84 Z1011 84)⟩,⟨Z1763,(R Z5677 u120 120),Z1763,Z1763⟩,⟨Z2632,Z6398,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z320 71),Z3881,Z7063,(R u71 Z320 71)⟩,⟨(R u84 Z1220 84),(R Z5306 u127 127),Z7749,(R u84 Z1220 84)⟩,⟨Z1951,Z5784,Z1951,Z1951⟩,⟨(R u126 Z2818 126),Z6564,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z599,Z4442,Z7214,Z599⟩,⟨Z1398,Z5423,Z1398,Z1398⟩,⟨Z2204,(R (R Z5870 u120 120) u127 127),Z2204,Z2204⟩,⟨(R u57 Z3034 57),(R Z6753 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z797 76),Z4660,Z7375,(R u76 Z797 76)⟩,⟨Z1580,(R Z5550 u127 127),Z1580,Z1580⟩,⟨Z2402,Z6138,Z2402,Z2402⟩,⟨Z3417,(R Z6832 u68 68),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,Z6949,(R u65 Z32 65)⟩,⟨(R Z1071 u87 87),(R (R Z5055 u120 120) u127 127),Z7612,(R Z1071 u87 87)⟩,⟨(R Z1817 u103 103),Z5698,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2660,Z6432,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z402 1),Z4216,Z7088,(R u1 Z402 1)⟩,⟨(R u121 Z1277 121),Z5325,Z7797,(R u121 Z1277 121)⟩,⟨Z1972,(R Z5806 u127 127),Z1972,Z1972⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z6626,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z652,Z4494,Z7254,Z652⟩,⟨(R u84 Z1431 84),(R Z5442 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2269 108),(R Z5980 u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6772 u68 68),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4698 u120 120),Z7415,(R u65 Z845 65)⟩,⟨Z1635,Z5573,Z1635,Z1635⟩,⟨Z2454,Z6202,Z2454,Z2454⟩,⟨Z3472,(R Z6851 u68 68),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,Z6987,(R u65 Z68 65)⟩,⟨Z1105,Z5243,Z7647,Z1105⟩,⟨(R u108 Z1849 108),(R Z5735 u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2683,Z6474,Z2683,Z2683⟩⟩,⟨⟨(R Z461 u12 12),(R Z4312 u127 127),Z7128,(R Z461 u12 12)⟩,⟨Z1338,Z5358,Z7831,Z1338⟩,⟨Z2071,(R (R Z5836 u120 120) u127 127),Z2071,Z2071⟩,⟨(R u57 Z2947 57),(R Z6715 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z695,Z4548,Z7297,Z695⟩,⟨Z1475,(R Z5480 u127 127),Z1475,Z1475⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z6024 u68 68),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6792 u68 68),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z890 u20 20),Z4924,Z7452,(R Z890 u20 20)⟩,⟨(R u65 Z1689 65),(R Z5614 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2522 57),Z6266,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3569,(R Z6872 u68 68),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z247,Z3833,Z7020,Z247⟩,⟨Z1128,(R Z5284 u127 127),Z7707,Z1128⟩,⟨Z1902,(R Z5765 u120 120),Z1902,Z1902⟩,⟨(R (R Z2741 u54 54) u61 61),Z6524,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R Z4366 u127 127),Z7165,(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1375,Z5401,Z1375,Z1375⟩,⟨(R u121 Z2121 121),(R Z5854 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2963 121),(R Z6733 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4602,Z7333,(R u71 Z749 71)⟩,⟨(R u126 Z1539 126),(R Z5503 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2344,Z6062,Z2344,Z2344⟩,⟨Z3335,(R Z6815 u68 68),Z3335,Z3335⟩⟩,⟨⟨Z932,Z4983,Z7498,Z932⟩,⟨Z1729,(R Z5647 u120 120),Z1729,Z1729⟩,⟨(R (R Z2582 u54 54) u58 58),Z6348,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3620,Z6893,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,Z6925,(R u65 Z20 65)⟩,⟨(R u84 (R Z1019 u68 68) 84),Z5042,Z7588,(R u84 (R Z1019 u68 68) 84)⟩,⟨Z1773,(R Z5686 u127 127),Z1773,Z1773⟩,⟨Z2642,Z6408,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z362 71),Z4074,Z7068,(R u71 Z362 71)⟩,⟨Z1235,(R Z5310 u120 120),Z7754,Z1235⟩,⟨Z1956,Z5789,Z1956,Z1956⟩,⟨Z2827,Z6572,Z2827,Z2827⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z4462,Z7222,(R (R Z620 u5 5) u15 15)⟩,⟨(R Z1416 u20 20),Z5429,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R Z2212 u44 44),(R Z5956 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z3058 121),(R Z6757 u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z801 76),Z4668,Z7390,(R u76 Z801 76)⟩,⟨(R (R Z1601 u87 87) u127 127),Z5557,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R (R Z2423 u15 15) u39 39),Z6164,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3427,(R Z6838 u68 68),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3753,Z6961,(R u1 Z36 1)⟩,⟨(R Z1075 u87 87),Z5206,Z7618,(R Z1075 u87 87)⟩,⟨Z1822,(R Z5702 u120 120),Z1822,Z1822⟩,⟨Z2664,Z6446,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z422 65),Z4232,Z7097,(R u65 Z422 65)⟩,⟨Z1288,(R Z5337 u120 120),Z7803,Z1288⟩,⟨Z1976,(R Z5811 u120 120),Z1976,Z1976⟩,⟨(R u64 Z2887 64),Z6650,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z663,Z4508,Z7262,Z663⟩,⟨(R u84 Z1435 84),Z5447,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2274 108),(R Z5990 u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u126 Z3204 126),(R Z6777 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4706 u127 127),Z7421,(R u65 Z854 65)⟩,⟨Z1643,(R Z5581 u120 120),Z1643,Z1643⟩,⟨(R u108 Z2485 108),Z6224,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3498,(R Z6857 u68 68),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3793,Z6994,(R Z87 u68 68)⟩,⟨Z1112,Z5251,Z7659,Z1112⟩,⟨Z1856,(R Z5740 u120 120),Z1856,Z1856⟩,⟨Z2695,Z6488,Z2695,Z2695⟩⟩,⟨⟨(R u76 Z469 76),Z4330,Z7136,(R u76 Z469 76)⟩,⟨Z1343,(R Z5379 u120 120),Z7846,Z1343⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5840 u120 120),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 Z2951 121),(R Z6719 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z701,Z4566,Z7302,Z701⟩,⟨Z1485,Z5488,Z1485,Z1485⟩,⟨Z2295,Z6032,Z2295,Z2295⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6798 u68 68),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z899,Z4933,Z7463,Z899⟩,⟨(R u65 Z1698 65),Z5623,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),Z6288,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3582,(R Z6877 u68 68),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z3840,Z7040,(R (R Z270 u5 5) u8 8)⟩,⟨(R u23 (R u7 Z1139 7) 23),Z5293,Z7735,(R u23 (R u7 Z1139 7) 23)⟩,⟨(R Z1919 u103 103),Z5770,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2761,Z6532,Z2761,Z2761⟩⟩,⟨⟨Z538,Z4392,Z7181,Z538⟩,⟨Z1384,(R Z5405 u120 120),Z1384,Z1384⟩,⟨Z2136,Z5858,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6738 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z774,Z4616,Z7342,Z774⟩,⟨(R u126 Z1545 126),(R (R Z5507 u120 120) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2377 126),Z6074,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3353,(R Z6819 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u84 Z947 84),Z4993,Z7524,(R u84 Z947 84)⟩,⟨Z1741,(R (R Z5651 u120 120) u127 127),Z1741,Z1741⟩,⟨Z2589,Z6356,Z2589,Z2589⟩,⟨Z3645,Z6898,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,Z6937,(R u65 Z24 65)⟩,⟨Z1023,Z5047,Z7592,Z1023⟩,⟨(R (R Z1790 u3 3) u39 39),(R Z5690 u120 120),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨Z2647,Z6416,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z369 71),Z4094,Z7074,(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),Z5316,Z7761,(R u57 Z1248 57)⟩,⟨Z1961,(R Z5795 u127 127),Z1961,Z1961⟩,⟨(R u23 Z2834 23),Z6584,(R u23 Z2834 23),(R u23 Z2834 23)⟩⟩,⟨⟨Z632,Z4470,Z7240,Z632⟩,⟨(R u84 Z1422 84),Z5433,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2220 108),(R Z5964 u68 68),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3071,(R Z6762 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z811,Z4676,Z7402,Z811⟩,⟨Z1606,(R Z5563 u120 120),Z1606,Z1606⟩,⟨Z2428,Z6178,Z2428,Z2428⟩,⟨Z3443,(R Z6842 u68 68),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,Z6968,(R u1 Z40 1)⟩,⟨Z1082,Z5216,Z7625,Z1082⟩,⟨Z1830,(R (R Z5706 u120 120) u127 127),Z1830,Z1830⟩,⟨Z2668,Z6454,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z430 65),Z4248,Z7105,(R u65 Z430 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5344,Z7815,(R (R Z1311 u30 30) u58 58)⟩,⟨Z2044,(R Z5816 u127 127),Z2044,Z2044⟩,⟨Z2897,Z6682,Z2897,Z2897⟩⟩,⟨⟨Z681,Z4518,Z7273,Z681⟩,⟨(R u76 Z1439 76),(R Z5463 u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6002 u68 68),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u126 Z3208 126),(R Z6781 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z869,(R Z4722 u120 120),Z7437,Z869⟩,⟨(R Z1655 u128 128),(R (R Z5585 u120 120) u127 127),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u108 Z2493 108),Z6242,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3530,(R Z6862 u68 68),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),Z3801,Z6999,(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1118,Z5270,Z7671,Z1118⟩,⟨Z1871,Z5748,Z1871,Z1871⟩,⟨(R u84 Z2707 84),Z6498,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u76 Z480 76),Z4344,Z7147,(R u76 Z480 76)⟩,⟨Z1355,(R Z5387 u120 120),Z1355,Z1355⟩,⟨(R u57 Z2086 57),(R Z5846 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),(R Z6723 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4580 u120 120),Z7318,(R u71 Z733 71)⟩,⟨Z1496,(R Z5493 u127 127),Z1496,Z1496⟩,⟨(R (R Z2320 u46 46) u61 61),Z6046,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3318,(R Z6806 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u84 Z905 84),Z4947,Z7472,(R u84 Z905 84)⟩,⟨(R u65 Z1704 65),Z5636,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z6300,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3587,Z6885,Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z293,Z3859,Z7048,Z293⟩,⟨(R u23 (R u7 Z1146 7) 23),(R Z5297 u127 127),Z7740,(R u23 (R u7 Z1146 7) 23)⟩,⟨Z1924,Z5774,Z1924,Z1924⟩,⟨Z2769,Z6544,Z2769,Z2769⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4408,Z7194,(R u108 (R u76 Z576 76) 108)⟩,⟨Z1388,(R Z5409 u120 120),Z1388,Z1388⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5862 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),(R Z6743 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z785 76),Z4630,Z7357,(R u76 Z785 76)⟩,⟨Z1554,(R Z5518 u120 120),Z1554,Z1554⟩,⟨(R u126 Z2386 126),Z6108,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3372,(R Z6823 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u84 Z997 84),(R Z5011 u127 127),Z7539,(R u84 Z997 84)⟩,⟨Z1752,(R Z5660 u120 120),Z1752,Z1752⟩,⟨Z2608,Z6364,Z2608,Z2608⟩,⟨Z3656,Z6904,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3666,Z6914,(R u1 Z6 1)⟩,⟨(R u84 Z1005 84),Z5027,Z7568,(R u84 Z1005 84)⟩,⟨Z1760,(R Z5671 u127 127),Z1760,Z1760⟩,⟨Z2619,Z6382,Z2619,Z2619⟩⟩,⟨⟨Z298,Z3868,Z7059,Z298⟩,⟨Z1197,Z5303,Z7746,Z1197⟩,⟨(R (R Z1945 u46 46) u54 54),Z5781,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),Z6558,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4424,Z7209,(R u108 (R u76 Z588 76) 108)⟩,⟨Z1393,(R Z5415 u120 120),Z1393,Z1393⟩,⟨Z2187,(R (R Z5867 u120 120) u127 127),Z2187,Z2187⟩,⟨(R u57 Z3031 57),(R Z6749 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z794,Z4650,Z7369,Z794⟩,⟨(R u23 Z1564 23),Z5535,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u126 Z2394 126),Z6126,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3412,(R Z6829 u68 68),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,Z6944,(R u65 Z29 65)⟩,⟨(R u23 Z1038 23),Z5052,Z7605,(R u23 Z1038 23)⟩,⟨(R Z1814 u103 103),(R Z5695 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2657,Z6426,Z2657,Z2657⟩⟩,⟨⟨(R u1 Z392 1),Z4116,Z7081,(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),Z5322,Z7777,(R u121 Z1271 121)⟩,⟨Z1968,(R Z5801 u127 127),Z1968,Z1968⟩,⟨(R (R (R Z2874 u87 87) u103 103) u120 120),Z6602,(R (R (R Z2874 u87 87) u103 103) u120 120),(R (R (R Z2874 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z649,Z4488,Z7250,Z649⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5439,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2233,(R Z5974 u68 68),Z2233,Z2233⟩,⟨(R Z3119 u128 128),(R Z6769 u68 68),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u1 Z827 1),(R Z4692 u127 127),Z7411,(R u1 Z827 1)⟩,⟨(R u64 Z1626 64),(R Z5569 u120 120),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R Z2451 u103 103) u127 127),Z6192,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3469,(R Z6848 u68 68),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3780,Z6982,(R u1 Z45 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5227,Z7636,(R (R Z1102 u30 30) u54 54)⟩,⟨Z1845,(R Z5724 u127 127),Z1845,Z1845⟩,⟨Z2677,Z6466,Z2677,Z2677⟩⟩,⟨⟨Z458,(R Z4304 u120 120),Z7122,Z458⟩,⟨Z1331,Z5350,Z7824,Z1331⟩,⟨(R (R Z2055 u8 8) u39 39),Z5826,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u57 Z2941 57),Z6710,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z689,Z4534,Z7285,Z689⟩,⟨(R (R Z1470 u30 30) u61 61),Z5474,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z6018 u68 68),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6787 u68 68),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R Z885 u20 20),(R Z4732 u127 127),Z7446,(R Z885 u20 20)⟩,⟨(R u1 Z1663 1),Z5596,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z6252,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,(R Z6868 u68 68),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3827,Z7014,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1125,Z5281,Z7694,Z1125⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z5758 u120 120),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨Z2731,Z6510,Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R Z4360 u120 120),Z7156,(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1372,Z5398,Z1372,Z1372⟩,⟨(R u121 Z2115 121),(R (R Z5851 u120 120) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2960 121),(R Z6729 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4596,Z7327,(R u71 Z745 71)⟩,⟨(R u126 Z1533 126),(R Z5500 u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2336,Z6056,Z2336,Z2336⟩,⟨Z3325,(R Z6811 u68 68),Z3325,Z3325⟩⟩,⟨⟨Z915,Z4964,Z7491,Z915⟩,⟨Z1723,Z5643,Z1723,Z1723⟩,⟨Z2563,Z6322,Z2563,Z2563⟩,⟨Z3595,Z6890,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,Z6922,(R u1 Z17 1)⟩,⟨(R u84 Z1014 84),(R Z5039 u120 120),Z7578,(R u84 Z1014 84)⟩,⟨Z1764,Z5678,Z1764,Z1764⟩,⟨Z2634,Z6400,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z324 71),Z3883,Z7065,(R u71 Z324 71)⟩,⟨Z1222,(R Z5307 u120 120),Z7751,Z1222⟩,⟨Z1953,(R Z5786 u120 120),Z1953,Z1953⟩,⟨(R Z2821 u120 120),Z6566,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z606,Z4452,Z7217,Z606⟩,⟨Z1401,Z5424,Z1401,Z1401⟩,⟨Z2207,(R Z5871 u127 127),Z2207,Z2207⟩,⟨(R u121 Z3046 121),(R Z6754 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z798,(R Z4662 u120 120),Z7377,Z798⟩,⟨Z1582,Z5552,Z1582,Z1582⟩,⟨Z2404,Z6142,Z2404,Z2404⟩,⟨Z3422,(R Z6833 u68 68),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3738,Z6951,(R u65 Z33 65)⟩,⟨(R Z1072 u87 87),(R Z5056 u127 127),Z7613,(R Z1072 u87 87)⟩,⟨Z1818,(R Z5699 u120 120),Z1818,Z1818⟩,⟨Z2661,Z6438,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z415 65),Z4220,Z7090,(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z5326 u127 127),Z7798,(R u121 Z1279 121)⟩,⟨Z1973,(R Z5808 u120 120),Z1973,Z1973⟩,⟨(R u64 Z2883 64),Z6632,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z653,Z4496,Z7255,Z653⟩,⟨(R u76 Z1432 76),Z5444,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u108 Z2271 108),(R Z5982 u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u126 Z3197 126),(R Z6773 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4700 u120 120),Z7416,(R u65 Z847 65)⟩,⟨Z1637,Z5577,Z1637,Z1637⟩,⟨Z2463,Z6206,Z2463,Z2463⟩,⟨Z3475,(R Z6853 u68 68),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,Z6989,(R u65 Z69 65)⟩,⟨Z1107,(R Z5244 u120 120),Z7649,Z1107⟩,⟨Z1850,Z5736,Z1850,Z1850⟩,⟨(R Z2689 u20 20),Z6476,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R Z462 u12 12),Z4316,Z7129,(R Z462 u12 12)⟩,⟨Z1339,Z5361,Z7832,Z1339⟩,⟨Z2074,(R Z5837 u127 127),Z2074,Z2074⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6716 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z696,(R Z4552 u127 127),Z7298,Z696⟩,⟨Z1476,Z5484,Z1476,Z1476⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6026 u68 68),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6795 u68 68),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u84 Z891 84),Z4928,Z7454,(R u84 Z891 84)⟩,⟨(R u65 Z1692 65),Z5615,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2530,Z6268,Z2530,Z2530⟩,⟨Z3570,(R Z6873 u68 68),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z267,Z3835,Z7028,Z267⟩,⟨(R u23 (R u7 Z1132 7) 23),Z5288,Z7709,(R u23 (R u7 Z1132 7) 23)⟩,⟨Z1903,Z5766,Z1903,Z1903⟩,⟨(R (R Z2744 u54 54) u61 61),Z6526,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4368 u127 127),Z7170,(R u76 Z522 76)⟩,⟨Z1378,(R Z5402 u127 127),Z1378,Z1378⟩,⟨(R u121 Z2125 121),Z5855,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2964 121),(R Z6735 u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4610 u120 120),Z7334,(R u71 Z751 71)⟩,⟨(R u126 Z1541 126),Z5504,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2345,Z6066,Z2345,Z2345⟩,⟨Z3337,(R Z6816 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u23 Z935 23),(R Z4988 u120 120),Z7502,(R u23 Z935 23)⟩,⟨Z1734,Z5648,Z1734,Z1734⟩,⟨(R Z2584 u58 58),Z6350,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3633,Z6894,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,Z6932,(R u65 Z21 65)⟩,⟨(R u84 (R Z1020 u68 68) 84),(R Z5044 u120 120),Z7589,(R u84 (R Z1020 u68 68) 84)⟩,⟨Z1779,Z5687,Z1779,Z1779⟩,⟨Z2644,Z6410,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z363 71),Z4078,Z7069,(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),(R (R Z5311 u120 120) u127 127),Z7756,(R u57 Z1239 57)⟩,⟨Z1957,Z5792,Z1957,Z1957⟩,⟨(R u23 Z2829 23),Z6574,(R u23 Z2829 23),(R u23 Z2829 23)⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z4464,Z7225,(R (R Z621 u5 5) u15 15)⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5430 u127 127),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R Z2213 u44 44),(R Z5958 u68 68),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 Z3059 121),(R Z6758 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z803 76),(R Z4670 u127 127),Z7398,(R u76 Z803 76)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5558 u127 127),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R (R Z2425 u15 15) u39 39),Z6168,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3428,(R Z6839 u68 68),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3754,Z6963,(R u1 Z37 1)⟩,⟨Z1076,Z5212,Z7621,Z1076⟩,⟨Z1824,Z5703,Z1824,Z1824⟩,⟨Z2665,Z6448,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z424 65),Z4240,Z7099,(R u65 Z424 65)⟩,⟨Z1290,Z5341,Z7806,Z1290⟩,⟨Z2030,Z5812,Z2030,Z2030⟩,⟨Z2888,Z6654,Z2888,Z2888⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4510 u127 127),Z7265,(R (R Z677 u30 30) u46 46)⟩,⟨(R u76 Z1436 76),Z5452,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5992 u68 68),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u126 Z3205 126),(R Z6778 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z856 65),(R Z4708 u127 127),Z7422,(R u65 Z856 65)⟩,⟨Z1646,Z5582,Z1646,Z1646⟩,⟨(R u108 Z2487 108),Z6226,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3503,(R Z6858 u68 68),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3795,Z6995,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R Z5255 u120 120),Z7662,Z1114⟩,⟨(R u108 Z1858 108),Z5741,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u84 Z2696 84),Z6490,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u76 Z477 76),Z4334,Z7138,(R u76 Z477 76)⟩,⟨Z1346,Z5380,Z7852,Z1346⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5842 u127 127),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u121 Z2952 121),(R Z6720 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z702,Z4570,Z7305,Z702⟩,⟨Z1487,Z5489,Z1487,Z1487⟩,⟨Z2310,Z6036,Z2310,Z2310⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6799 u68 68),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u84 Z901 84),(R Z4934 u120 120),Z7465,(R u84 Z901 84)⟩,⟨(R u65 Z1700 65),Z5630,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),Z6292,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3583,(R Z6881 u68 68),Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z287,Z3841,Z7042,Z287⟩,⟨(R u23 (R u7 Z1141 7) 23),Z5294,Z7736,(R u23 (R u7 Z1141 7) 23)⟩,⟨(R Z1920 u103 103),(R Z5771 u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2764,Z6536,Z2764,Z2764⟩⟩,⟨⟨Z545,Z4396,Z7185,Z545⟩,⟨Z1385,Z5406,Z1385,Z1385⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5859 u127 127),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6740 u68 68),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R Z4618 u127 127),Z7346,(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨(R u126 Z1546 126),(R Z5508 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2380 126),Z6082,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3355,(R Z6820 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u84 Z952 84),(R Z4999 u120 120),Z7526,(R u84 Z952 84)⟩,⟨Z1744,(R Z5652 u127 127),Z1744,Z1744⟩,⟨Z2598,Z6358,Z2598,Z2598⟩,⟨Z3647,Z6899,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,Z6938,(R u65 Z25 65)⟩,⟨(R u23 Z1025 23),(R Z5048 u120 120),Z7594,(R u23 Z1025 23)⟩,⟨(R (R Z1791 u3 3) u39 39),Z5691,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2649,Z6418,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z370 71),Z4096,Z7075,(R u71 Z370 71)⟩,⟨(R u57 Z1250 57),Z5317,Z7762,(R u57 Z1250 57)⟩,⟨Z1962,Z5797,Z1962,Z1962⟩,⟨Z2836,Z6592,Z2836,Z2836⟩⟩,⟨⟨Z635,Z4472,Z7243,Z635⟩,⟨Z1424,Z5434,Z1424,Z1424⟩,⟨(R u108 Z2221 108),(R Z5966 u68 68),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u64 Z3089 64),(R Z6764 u68 68),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4682 u120 120),Z7403,(R u1 Z814 1)⟩,⟨Z1611,(R Z5565 u127 127),Z1611,Z1611⟩,⟨Z2431,Z6182,Z2431,Z2431⟩,⟨Z3445,(R Z6843 u68 68),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,Z6972,(R u1 Z41 1)⟩,⟨Z1088,Z5218,Z7630,Z1088⟩,⟨Z1831,(R Z5707 u127 127),Z1831,Z1831⟩,⟨Z2669,Z6456,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z431 65),(R Z4252 u127 127),Z7111,(R u65 Z431 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5345,Z7817,(R (R Z1313 u30 30) u58 58)⟩,⟨Z2047,Z5817,Z2047,Z2047⟩,⟨(R u64 Z2898 64),Z6686,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z683,Z4526,Z7275,Z683⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5464,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u108 Z2279 108),(R Z6004 u68 68),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z3209 126),(R Z6782 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z873,(R Z4724 u120 120),Z7439,Z873⟩,⟨(R Z1656 u128 128),(R Z5586 u127 127),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u108 Z2498 108),Z6244,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3531,(R Z6863 u68 68),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z3803,Z7000,(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1119,(R Z5274 u120 120),Z7672,Z1119⟩,⟨Z1876,(R Z5750 u120 120),Z1876,Z1876⟩,⟨(R u84 Z2708 84),Z6500,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u76 Z482 76),Z4346,Z7149,(R u76 Z482 76)⟩,⟨Z1358,Z5388,Z1358,Z1358⟩,⟨(R u57 Z2089 57),(R Z5847 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),(R Z6724 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4584,Z7320,(R u71 Z736 71)⟩,⟨Z1497,Z5495,Z1497,Z1497⟩,⟨Z2325,Z6048,Z2325,Z2325⟩,⟨Z3319,(R Z6807 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u84 Z906 84),(R Z4949 u120 120),Z7474,(R u84 Z906 84)⟩,⟨Z1706,(R Z5637 u127 127),Z1706,Z1706⟩,⟨(R u121 Z2550 121),Z6302,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3589,Z6886,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z294,Z3861,Z7051,Z294⟩,⟨(R u23 (R u7 Z1148 7) 23),Z5299,Z7741,(R u23 (R u7 Z1148 7) 23)⟩,⟨Z1925,(R Z5776 u120 120),Z1925,Z1925⟩,⟨Z2770,Z6546,Z2770,Z2770⟩⟩,⟨⟨(R u76 Z578 76),(R Z4412 u120 120),Z7195,(R u76 Z578 76)⟩,⟨Z1389,Z5410,Z1389,Z1389⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5863 u120 120),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3021 57),(R Z6745 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z787,Z4636,Z7359,Z787⟩,⟨(R u23 Z1555 23),Z5519,(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨(R u126 Z2388 126),Z6118,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3373,(R Z6824 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u84 Z998 84),(R Z5018 u120 120),Z7541,(R u84 Z998 84)⟩,⟨Z1754,Z5661,Z1754,Z1754⟩,⟨Z2610,Z6366,Z2610,Z2610⟩,⟨Z3658,Z6905,Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3668,Z6915,(R u1 Z7 1)⟩,⟨(R u84 Z1007 84),(R Z5035 u127 127),Z7571,(R u84 Z1007 84)⟩,⟨Z1761,Z5672,Z1761,Z1761⟩,⟨Z2620,Z6394,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z318 71),Z3875,Z7060,(R u71 Z318 71)⟩,⟨(R (R Z1208 u8 8) u20 20),(R Z5304 u120 120),Z7747,(R (R Z1208 u8 8) u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5782 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),Z6560,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4436,Z7210,(R u108 (R u76 Z591 76) 108)⟩,⟨Z1394,(R (R Z5416 u120 120) u127 127),Z1394,Z1394⟩,⟨Z2189,(R Z5868 u127 127),Z2189,Z2189⟩,⟨(R u57 Z3032 57),(R Z6751 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z795 76),Z4652,Z7370,(R u76 Z795 76)⟩,⟨Z1566,Z5544,Z1566,Z1566⟩,⟨Z2396,Z6134,Z2396,Z2396⟩,⟨Z3413,(R Z6830 u68 68),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,Z6946,(R u65 Z30 65)⟩,⟨Z1058,(R Z5053 u127 127),Z7607,Z1058⟩,⟨Z1815,Z5696,Z1815,Z1815⟩,⟨Z2658,Z6428,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z398 1),(R Z4120 u127 127),Z7082,(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),Z5323,Z7779,(R u121 Z1274 121)⟩,⟨Z1969,(R Z5804 u120 120),Z1969,Z1969⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127),Z6610,(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z650,Z4490,Z7251,Z650⟩,⟨(R u84 Z1429 84),(R Z5440 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2234,(R Z5976 u68 68),Z2234,Z2234⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6770 u68 68),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z840 65),Z4694,Z7412,(R u65 Z840 65)⟩,⟨Z1633,Z5570,Z1633,Z1633⟩,⟨(R (R Z2452 u103 103) u127 127),Z6198,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3470,(R Z6849 u68 68),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,Z6984,(R u65 Z66 65)⟩,⟨Z1103,Z5231,Z7643,Z1103⟩,⟨(R u108 Z1846 108),Z5730,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2678,Z6468,Z2678,Z2678⟩⟩,⟨⟨Z459,Z4308,Z7123,Z459⟩,⟨Z1336,(R Z5351 u127 127),Z7825,Z1336⟩,⟨Z2067,Z5833,Z2067,Z2067⟩,⟨(R u57 Z2945 57),(R Z6713 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z692,(R Z4542 u120 120),Z7293,Z692⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5478 u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6020 u68 68),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6788 u68 68),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R Z887 u20 20),Z4922,Z7448,(R Z887 u20 20)⟩,⟨(R u1 Z1666 1),(R Z5605 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z6256,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,(R Z6869 u68 68),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3829,Z7016,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1126,(R Z5282 u120 120),Z7696,Z1126⟩,⟨(R (R Z1895 u5 5) u39 39),Z5759,(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨Z2735,Z6514,Z2735,Z2735⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z4362,Z7160,(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1373,Z5399,Z1373,Z1373⟩,⟨(R u121 Z2117 121),(R Z5852 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),(R Z6731 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4598,Z7329,(R u71 Z746 71)⟩,⟨(R u126 Z1535 126),Z5501,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2339,Z6058,Z2339,Z2339⟩,⟨Z3326,(R Z6812 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z917,(R Z4976 u120 120),Z7494,Z917⟩,⟨Z1724,(R Z5644 u120 120),Z1724,Z1724⟩,⟨Z2576,Z6330,Z2576,Z2576⟩,⟨Z3606,Z6891,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3690,Z6923,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z5040,Z7583,(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1765,(R Z5679 u127 127),Z1765,Z1765⟩,⟨Z2635,Z6404,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z327 71),Z4056,Z7066,(R u71 Z327 71)⟩,⟨(R u84 Z1225 84),Z5308,Z7752,(R u84 Z1225 84)⟩,⟨Z1954,(R (R Z5787 u120 120) u127 127),Z1954,Z1954⟩,⟨Z2825,Z6568,Z2825,Z2825⟩⟩,⟨⟨Z609,(R Z4458 u120 120),Z7219,Z609⟩,⟨Z1407,Z5427,Z1407,Z1407⟩,⟨Z2209,(R (R Z5872 u120 120) u127 127),Z2209,Z2209⟩,⟨(R u121 Z3047 121),(R Z6755 u68 68),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z799,(R Z4664 u120 120),Z7378,Z799⟩,⟨Z1585,Z5555,Z1585,Z1585⟩,⟨Z2407,Z6150,Z2407,Z2407⟩,⟨Z3424,(R Z6834 u68 68),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,Z6952,(R u65 Z34 65)⟩,⟨(R Z1073 u87 87),Z5202,Z7615,(R Z1073 u87 87)⟩,⟨Z1819,Z5700,Z1819,Z1819⟩,⟨Z2662,Z6440,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z418 65),Z4224,Z7092,(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),Z5333,Z7800,(R u121 Z1280 121)⟩,⟨Z1974,Z5809,Z1974,Z1974⟩,⟨Z2884,Z6634,Z2884,Z2884⟩⟩,⟨⟨Z654,(R Z4502 u120 120),Z7256,Z654⟩,⟨Z1433,Z5445,Z1433,Z1433⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5984 u68 68),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u126 Z3198 126),(R Z6774 u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z849 65),Z4702,Z7417,(R u65 Z849 65)⟩,⟨Z1638,(R Z5578 u120 120),Z1638,Z1638⟩,⟨(R u64 Z2474 64),Z6212,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3489,(R Z6855 u68 68),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,Z6992,(R u65 Z70 65)⟩,⟨Z1108,Z5245,Z7650,Z1108⟩,⟨(R u108 Z1852 108),(R Z5737 u127 127),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2691 u20 20),Z6484,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R Z464 u12 12),Z4320,Z7130,(R Z464 u12 12)⟩,⟨Z1340,(R Z5370 u120 120),Z7835,Z1340⟩,⟨(R (R Z2077 u103 103) u120 120),Z5838,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u121 Z2949 121),(R Z6717 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z699,Z4562,Z7299,Z699⟩,⟨Z1481,Z5486,Z1481,Z1481⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z6028 u68 68),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6796 u68 68),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u84 Z892 84),Z4930,Z7459,(R u84 Z892 84)⟩,⟨(R u65 Z1694 65),Z5618,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),Z6272,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,(R Z6875 u68 68),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z3837,Z7029,(R (R Z268 u5 5) u8 8)⟩,⟨(R u23 (R u7 Z1135 7) 23),Z5290,Z7725,(R u23 (R u7 Z1135 7) 23)⟩,⟨Z1905,Z5768,Z1905,Z1905⟩,⟨Z2757,Z6528,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z525 76),Z4372,Z7176,(R u76 Z525 76)⟩,⟨Z1379,Z5403,Z1379,Z1379⟩,⟨(R u121 Z2126 121),(R Z5856 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6736 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z754,(R Z4612 u120 120),Z7336,Z754⟩,⟨(R u126 Z1542 126),(R Z5505 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2346,Z6068,Z2346,Z2346⟩,⟨Z3351,(R Z6817 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z4989,Z7512,(R (R Z941 u3 3) u20 20)⟩,⟨Z1735,(R Z5649 u127 127),Z1735,Z1735⟩,⟨(R (R Z2585 u54 54) u58 58),Z6352,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3642,Z6895,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,Z6933,(R u65 Z22 65)⟩,⟨(R u84 (R Z1021 u68 68) 84),Z5045,Z7590,(R u84 (R Z1021 u68 68) 84)⟩,⟨(R (R Z1787 u3 3) u39 39),Z5688,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2645,Z6412,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z364 71),Z4082,Z7072,(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R Z5312 u127 127),Z7757,(R u57 Z1242 57)⟩,⟨Z1959,(R Z5793 u120 120),Z1959,Z1959⟩,⟨Z2830,Z6576,Z2830,Z2830⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z4466 u127 127),Z7233,(R (R Z625 u5 5) u15 15)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5431,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R u108 Z2216 108),(R Z5960 u68 68),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u121 Z3060 121),(R Z6759 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z804,(R Z4672 u127 127),Z7399,Z804⟩,⟨(R (R Z1604 u87 87) u127 127),Z5559,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R (R Z2426 u15 15) u39 39),Z6172,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3430,(R Z6840 u68 68),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,Z6964,(R u1 Z38 1)⟩,⟨Z1077,Z5214,Z7622,Z1077⟩,⟨Z1825,(R Z5704 u127 127),Z1825,Z1825⟩,⟨Z2666,Z6450,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z427 65),(R Z4244 u120 120),Z7100,(R u65 Z427 65)⟩,⟨Z1302,Z5342,Z7809,Z1302⟩,⟨Z2041,(R Z5814 u120 120),Z2041,Z2041⟩,⟨(R u64 Z2895 64),Z6666,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z679,(R Z4512 u127 127),Z7267,Z679⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5461 u120 120),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u108 Z2276 108),(R Z5994 u68 68),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u126 Z3206 126),(R Z6779 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z859,Z4716,Z7427,Z859⟩,⟨Z1649,(R Z5583 u127 127),Z1649,Z1649⟩,⟨Z2489,Z6232,Z2489,Z2489⟩,⟨Z3505,(R Z6860 u68 68),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3799,Z6996,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,Z5256,Z7665,Z1115⟩,⟨(R u108 Z1861 108),(R Z5744 u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u84 Z2701 84),Z6492,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u76 Z478 76),Z4340,Z7143,(R u76 Z478 76)⟩,⟨Z1347,Z5383,Z1347,Z1347⟩,⟨(R (R Z2081 u103 103) u120 120),Z5843,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u121 Z2953 121),(R Z6721 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z703,Z4572,Z7307,Z703⟩,⟨Z1490,(R Z5491 u120 120),Z1490,Z1490⟩,⟨(R (R Z2316 u46 46) u61 61),Z6040,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6801 u68 68),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u84 Z903 84),Z4935,Z7466,(R u84 Z903 84)⟩,⟨(R u65 Z1701 65),Z5634,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2544 121),Z6294,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3585,(R Z6883 u68 68),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z288,Z3854,Z7045,Z288⟩,⟨(R u23 (R u7 Z1143 7) 23),(R Z5295 u120 120),Z7738,(R u23 (R u7 Z1143 7) 23)⟩,⟨(R Z1921 u103 103),Z5772,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨Z2766,Z6538,Z2766,Z2766⟩⟩,⟨⟨(R u76 Z573 76),Z4400,Z7189,(R u76 Z573 76)⟩,⟨Z1386,(R Z5407 u127 127),Z1386,Z1386⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5860 u120 120),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3018,(R Z6741 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),Z4622,Z7353,(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨Z1547,Z5514,Z1547,Z1547⟩,⟨(R u126 Z2382 126),Z6094,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3357,(R Z6821 u68 68),Z3357,Z3357⟩⟩,⟨⟨Z958,Z5000,Z7528,Z958⟩,⟨Z1746,Z5653,Z1746,Z1746⟩,⟨Z2602,Z6360,Z2602,Z2602⟩,⟨Z3651,Z6900,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,Z6939,(R u65 Z26 65)⟩,⟨(R u23 Z1027 23),Z5049,Z7595,(R u23 Z1027 23)⟩,⟨Z1794,(R Z5692 u127 127),Z1794,Z1794⟩,⟨Z2651,Z6420,Z2651,Z2651⟩⟩,⟨⟨(R Z386 u68 68),Z4104,Z7077,(R Z386 u68 68)⟩,⟨(R u121 Z1265 121),Z5318,Z7766,(R u121 Z1265 121)⟩,⟨Z1963,Z5798,Z1963,Z1963⟩,⟨(R u23 Z2838 23),Z6594,(R u23 Z2838 23),(R u23 Z2838 23)⟩⟩,⟨⟨Z641,Z4474,Z7245,Z641⟩,⟨(R u84 Z1425 84),Z5435,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 Z2222 108),(R Z5968 u68 68),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z6766 u68 68),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4684 u120 120),Z7404,(R u1 Z817 1)⟩,⟨Z1612,Z5566,Z1612,Z1612⟩,⟨Z2440,Z6184,Z2440,Z2440⟩,⟨Z3446,(R Z6845 u68 68),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3775,Z6973,(R u1 Z42 1)⟩,⟨(R Z1097 u30 30),(R Z5219 u120 120),Z7631,(R Z1097 u30 30)⟩,⟨Z1834,(R Z5714 u120 120),Z1834,Z1834⟩,⟨Z2671,Z6460,Z2671,Z2671⟩⟩,⟨⟨Z436,Z4266,Z7113,Z436⟩,⟨(R (R Z1314 u30 30) u58 58),Z5347,Z7818,(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5819,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R Z2901 u54 54),Z6702,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨Z684,Z4528,Z7276,Z684⟩,⟨Z1447,Z5469,Z1447,Z1447⟩,⟨(R u108 Z2280 108),(R Z6006 u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6783 u68 68),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z881,(R (R Z4726 u120 120) u127 127),Z7442,Z881⟩,⟨(R Z1657 u128 128),Z5587,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2504 u128 128),Z6246,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3547,(R Z6864 u68 68),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z3805,Z7001,(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1121,Z5275,Z7680,Z1121⟩,⟨Z1879,(R (R Z5751 u120 120) u127 127),Z1879,Z1879⟩,⟨(R u84 Z2712 84),Z6502,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z491,Z4350,Z7150,Z491⟩,⟨Z1361,(R Z5389 u127 127),Z1361,Z1361⟩,⟨(R u57 Z2095 57),Z5848,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),(R Z6725 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4588 u127 127),Z7322,(R u71 Z739 71)⟩,⟨Z1498,(R Z5496 u120 120),Z1498,Z1498⟩,⟨Z2330,Z6050,Z2330,Z2330⟩,⟨Z3320,(R Z6808 u68 68),Z3320,Z3320⟩⟩,⟨⟨Z908,Z4954,Z7480,Z908⟩,⟨Z1712,Z5639,Z1712,Z1712⟩,⟨(R u121 Z2551 121),Z6304,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3591,Z6887,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z295,Z3863,Z7054,Z295⟩,⟨(R u23 (R u7 Z1149 7) 23),(R Z5300 u120 120),Z7742,(R u23 (R u7 Z1149 7) 23)⟩,⟨Z1928,Z5777,Z1928,Z1928⟩,⟨Z2771,Z6548,Z2771,Z2771⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4416,Z7197,(R u108 (R u76 Z579 76) 108)⟩,⟨Z1390,(R Z5412 u120 120),Z1390,Z1390⟩,⟨(R u108 Z2164 108),Z5864,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z3022 57),(R Z6746 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z788,(R Z4640 u120 120),Z7360,Z788⟩,⟨Z1557,(R Z5520 u127 127),Z1557,Z1557⟩,⟨(R u126 Z2390 126),Z6120,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3375,(R Z6826 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u84 Z1000 84),Z5022,Z7547,(R u84 Z1000 84)⟩,⟨Z1755,Z5665,Z1755,Z1755⟩,⟨Z2611,Z6368,Z2611,Z2611⟩,⟨Z3661,Z6906,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3670,Z6918,(R u1 Z15 1)⟩,⟨(R u84 Z1009 84),Z5036,Z7575,(R u84 Z1009 84)⟩,⟨Z1762,Z5673,Z1762,Z1762⟩,⟨Z2623,Z6396,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z319 71),Z3880,Z7061,(R u71 Z319 71)⟩,⟨(R u84 Z1219 84),Z5305,Z7748,(R u84 Z1219 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5783 u120 120),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2816 126),Z6562,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4440,Z7212,(R u76 (R Z593 u68 68) 76)⟩,⟨Z1395,(R Z5417 u127 127),Z1395,Z1395⟩,⟨Z2202,(R Z5869 u120 120),Z2202,Z2202⟩,⟨(R u57 Z3033 57),(R Z6752 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z796 76),Z4654,Z7372,(R u76 Z796 76)⟩,⟨(R Z1576 u15 15),(R Z5548 u120 120),(R Z1576 u15 15),(R Z1576 u15 15)⟩,⟨Z2401,Z6136,Z2401,Z2401⟩,⟨Z3415,(R Z6831 u68 68),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,Z6947,(R u65 Z31 65)⟩,⟨(R Z1070 u87 87),(R Z5054 u120 120),Z7609,(R Z1070 u87 87)⟩,⟨(R Z1816 u103 103),(R Z5697 u127 127),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2659,Z6430,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z401 1),Z4200,Z7084,(R u1 Z401 1)⟩,⟨(R u121 Z1276 121),(R Z5324 u120 120),Z7795,(R u121 Z1276 121)⟩,⟨Z1971,Z5805,Z1971,Z1971⟩,⟨(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),Z6622,(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z651,Z4492,Z7252,Z651⟩,⟨(R u76 Z1430 76),Z5441,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2241,(R Z5978 u68 68),Z2241,Z2241⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6771 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z843 65),Z4696,Z7413,(R u65 Z843 65)⟩,⟨Z1634,(R Z5571 u127 127),Z1634,Z1634⟩,⟨(R (R Z2453 u103 103) u127 127),Z6200,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3471,(R Z6850 u68 68),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,Z6985,(R u65 Z67 65)⟩,⟨Z1104,(R Z5234 u127 127),Z7645,Z1104⟩,⟨Z1847,Z5733,Z1847,Z1847⟩,⟨Z2680,Z6472,Z2680,Z2680⟩⟩,⟨⟨Z460,(R Z4310 u127 127),Z7126,Z460⟩,⟨Z1337,Z5357,Z7830,Z1337⟩,⟨Z2069,(R Z5835 u120 120),Z2069,Z2069⟩,⟨(R u57 Z2946 57),(R Z6714 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z693,(R Z4544 u120 120),Z7294,Z693⟩,⟨(R (R Z1472 u30 30) u61 61),Z5479,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2285 108),(R Z6022 u68 68),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6791 u68 68),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z888 u20 20),Z4923,Z7450,(R Z888 u20 20)⟩,⟨(R u1 Z1672 1),Z5606,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),Z6260,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3568,(R Z6871 u68 68),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3830,Z7017,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1127,Z5283,Z7698,Z1127⟩,⟨(R (R Z1897 u5 5) u39 39),(R Z5760 u127 127),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6522,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z4364,Z7164,(R (R Z517 u3 3) u12 12)⟩,⟨Z1374,(R Z5400 u120 120),Z1374,Z1374⟩,⟨(R u121 Z2119 121),Z5853,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2962 121),(R Z6732 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4600,Z7332,(R u71 Z748 71)⟩,⟨(R u126 Z1536 126),(R Z5502 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2342,Z6060,Z2342,Z2342⟩,⟨Z3327,(R Z6813 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u23 Z928 23),(R Z4978 u127 127),Z7496,(R u23 Z928 23)⟩,⟨Z1726,Z5645,Z1726,Z1726⟩,⟨(R (R Z2581 u54 54) u58 58),Z6342,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3613,Z6892,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,Z6924,(R u65 Z19 65)⟩,⟨(R u84 Z1018 84),(R Z5041 u127 127),Z7585,(R u84 Z1018 84)⟩,⟨Z1767,Z5680,Z1767,Z1767⟩,⟨Z2640,Z6406,Z2640,Z2640⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),Z4072,Z7067,(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5309 u127 127),Z7753,(R (R Z1232 u87 87) u120 120)⟩,⟨Z1955,(R Z5788 u127 127),Z1955,Z1955⟩,⟨Z2826,Z6570,Z2826,Z2826⟩⟩,⟨⟨Z618,(R Z4460 u120 120),Z7220,Z618⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5428 u120 120),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R Z2210 u44 44),(R Z5954 u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z3048 121),(R Z6756 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z800,Z4666,Z7381,Z800⟩,⟨(R Z1600 u87 87),(R Z5556 u120 120),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2413,Z6162,Z2413,Z2413⟩,⟨Z3425,(R Z6837 u68 68),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z35,Z3750,Z6954,Z35⟩,⟨Z1074,(R Z5205 u120 120),Z7616,Z1074⟩,⟨Z1821,(R Z5701 u127 127),Z1821,Z1821⟩,⟨Z2663,Z6442,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z421 65),Z4228,Z7096,(R u65 Z421 65)⟩,⟨Z1282,Z5336,Z7801,Z1282⟩,⟨Z1975,(R Z5810 u127 127),Z1975,Z1975⟩,⟨Z2885,Z6646,Z2885,Z2885⟩⟩,⟨⟨Z657,(R Z4504 u120 120),Z7258,Z657⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5446,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u108 Z2273 108),(R Z5986 u68 68),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u126 Z3199 126),(R Z6776 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z851 65),Z4704,Z7418,(R u65 Z851 65)⟩,⟨Z1640,(R Z5580 u127 127),Z1640,Z1640⟩,⟨(R u108 Z2481 108),Z6214,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3495,(R Z6856 u68 68),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,Z6993,(R u65 Z71 65)⟩,⟨Z1110,(R Z5246 u127 127),Z7651,Z1110⟩,⟨(R u108 Z1855 108),Z5738,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2694,Z6486,Z2694,Z2694⟩⟩,⟨⟨(R u76 Z467 76),Z4322,Z7132,(R u76 Z467 76)⟩,⟨Z1341,Z5371,Z7842,Z1341⟩,⟨(R Z2078 u103 103),Z5839,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2950 121),(R Z6718 u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z700,Z4564,Z7300,Z700⟩,⟨Z1484,(R Z5487 u127 127),Z1484,Z1484⟩,⟨(R u108 Z2289 108),Z6030,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6797 u68 68),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u84 Z894 84),Z4932,Z7461,(R u84 Z894 84)⟩,⟨(R u65 Z1695 65),(R Z5622 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2538 121),Z6284,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3581,(R Z6876 u68 68),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z3839,Z7034,(R (R Z269 u5 5) u8 8)⟩,⟨(R u23 (R u7 Z1137 7) 23),Z5292,Z7734,(R u23 (R u7 Z1137 7) 23)⟩,⟨Z1914,Z5769,Z1914,Z1914⟩,⟨Z2758,Z6530,Z2758,Z2758⟩⟩,⟨⟨(R u76 Z529 76),Z4376,Z7178,(R u76 Z529 76)⟩,⟨Z1381,Z5404,Z1381,Z1381⟩,⟨(R u121 Z2128 121),(R Z5857 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6737 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z758,Z4614,Z7341,Z758⟩,⟨(R u126 Z1544 126),(R Z5506 u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2347,Z6070,Z2347,Z2347⟩,⟨Z3352,(R Z6818 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u84 Z945 84),Z4991,Z7517,(R u84 Z945 84)⟩,⟨Z1739,(R Z5650 u120 120),Z1739,Z1739⟩,⟨(R (R Z2586 u54 54) u58 58),Z6354,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3644,Z6896,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,Z6936,(R u65 Z23 65)⟩,⟨(R u84 (R Z1022 u68 68) 84),(R Z5046 u127 127),Z7591,(R u84 (R Z1022 u68 68) 84)⟩,⟨(R (R Z1788 u3 3) u39 39),Z5689,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2646,Z6414,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z368 71),Z4086,Z7073,(R u71 Z368 71)⟩,⟨(R u57 Z1244 57),Z5315,Z7760,(R u57 Z1244 57)⟩,⟨Z1960,Z5794,Z1960,Z1960⟩,⟨(R u23 Z2832 23),Z6580,(R u23 Z2832 23),(R u23 Z2832 23)⟩⟩,⟨⟨Z629,(R Z4468 u127 127),Z7235,Z629⟩,⟨Z1421,Z5432,Z1421,Z1421⟩,⟨(R u108 Z2217 108),(R Z5962 u68 68),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3069 u127 127),(R Z6761 u68 68),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z808,Z4674,Z7400,Z808⟩,⟨(R (R Z1605 u87 87) u127 127),Z5562,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R (R Z2427 u15 15) u39 39),Z6176,(R (R Z2427 u15 15) u39 39),(R (R Z2427 u15 15) u39 39)⟩,⟨Z3441,(R Z6841 u68 68),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3757,Z6966,(R u1 Z39 1)⟩,⟨Z1079,Z5215,Z7624,Z1079⟩,⟨Z1828,(R Z5705 u120 120),Z1828,Z1828⟩,⟨Z2667,Z6452,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z428 65),Z4246,Z7102,(R u65 Z428 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5343,Z7810,(R (R Z1310 u30 30) u58 58)⟩,⟨Z2042,(R (R Z5815 u120 120) u127 127),Z2042,Z2042⟩,⟨(R u64 Z2896 64),Z6672,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z680,Z4514,Z7270,Z680⟩,⟨(R u84 Z1438 84),Z5462,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z5998 u68 68),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u126 Z3207 126),(R Z6780 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z864,(R Z4720 u127 127),Z7432,Z864⟩,⟨(R Z1654 u128 128),(R Z5584 u120 120),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u108 Z2491 108),Z6240,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3527,(R Z6861 u68 68),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3800,Z6998,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1116,Z5264,Z7668,Z1116⟩,⟨(R Z1867 u68 68),Z5745,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u84 Z2702 84),Z6494,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u76 Z479 76),Z4342,Z7145,(R u76 Z479 76)⟩,⟨Z1349,Z5384,Z1349,Z1349⟩,⟨Z2083,(R Z5844 u120 120),Z2083,Z2083⟩,⟨(R u121 Z2954 121),(R Z6722 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z704,(R Z4578 u120 120),Z7313,Z704⟩,⟨Z1495,Z5492,Z1495,Z1495⟩,⟨(R (R Z2318 u46 46) u61 61),Z6042,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3317,(R Z6803 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u84 Z904 84),(R Z4936 u127 127),Z7469,(R u84 Z904 84)⟩,⟨(R u65 Z1703 65),(R Z5635 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z6298,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3586,Z6884,Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z291,Z3858,Z7046,Z291⟩,⟨(R u23 (R u7 Z1145 7) 23),Z5296,Z7739,(R u23 (R u7 Z1145 7) 23)⟩,⟨(R Z1923 u103 103),(R Z5773 u127 127),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2767,Z6542,Z2767,Z2767⟩⟩,⟨⟨(R u76 Z575 76),Z4404,Z7191,(R u76 Z575 76)⟩,⟨Z1387,Z5408,Z1387,Z1387⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5861 u120 120) u127 127),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u57 Z3019 57),(R Z6742 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),Z4624,Z7355,(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨Z1553,Z5517,Z1553,Z1553⟩,⟨(R u126 Z2384 126),Z6100,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3359,(R Z6822 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R Z969 u87 87),(R Z5001 u127 127),Z7529,(R Z969 u87 87)⟩,⟨Z1750,Z5656,Z1750,Z1750⟩,⟨Z2607,Z6362,Z2607,Z2607⟩,⟨Z3653,Z6901,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,Z6941,(R u65 Z27 65)⟩,⟨Z1032,(R Z5050 u127 127),Z7596,Z1032⟩,⟨Z1805,Z5693,Z1805,Z1805⟩,⟨Z2652,Z6422,Z2652,Z2652⟩⟩,⟨⟨Z387,(R Z4110 u120 120),Z7079,Z387⟩,⟨(R u121 Z1268 121),Z5319,Z7767,(R u121 Z1268 121)⟩,⟨Z1965,(R Z5799 u120 120),Z1965,Z1965⟩,⟨(R u23 Z2840 23),Z6596,(R u23 Z2840 23),(R u23 Z2840 23)⟩⟩,⟨⟨Z646,Z4478,Z7248,Z646⟩,⟨(R u76 Z1426 76),Z5436,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u108 Z2223 108),(R Z5970 u68 68),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3105 108),(R Z6767 u68 68),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u1 Z821 1),Z4686,Z7406,(R u1 Z821 1)⟩,⟨Z1614,Z5567,Z1614,Z1614⟩,⟨(R (R Z2448 u103 103) u127 127),Z6188,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3449,(R Z6846 u68 68),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,Z6974,(R u1 Z43 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5220,Z7633,(R (R Z1098 u30 30) u54 54)⟩,⟨Z1837,Z5715,Z1837,Z1837⟩,⟨Z2672,Z6462,Z2672,Z2672⟩⟩,⟨⟨Z440,Z4274,Z7120,Z440⟩,⟨Z1319,Z5348,Z7821,Z1319⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5820 u120 120),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u57 Z2939 57),Z6706,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z685,Z4530,Z7278,Z685⟩,⟨Z1461,(R Z5470 u120 120),Z1461,Z1461⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6008 u68 68),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3231,(R Z6785 u68 68),Z3231,Z3231⟩⟩,⟨⟨Z882,(R (R Z4728 u120 120) u127 127),Z7444,Z882⟩,⟨(R Z1658 u128 128),Z5591,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2507,Z6248,Z2507,Z2507⟩,⟨Z3550,(R Z6866 u68 68),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),Z3806,Z7009,(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1123,(R Z5276 u127 127),Z7690,Z1123⟩,⟨Z1888,(R Z5752 u127 127),Z1888,Z1888⟩,⟨(R Z2713 u120 120),Z6506,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z493,Z4352,Z7153,Z493⟩,⟨Z1363,(R Z5394 u120 120),Z1363,Z1363⟩,⟨(R u57 Z2097 57),(R Z5849 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2958 121),(R Z6726 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z740 71),Z4590,Z7323,(R u71 Z740 71)⟩,⟨Z1499,Z5497,Z1499,Z1499⟩,⟨Z2332,Z6052,Z2332,Z2332⟩,⟨Z3321,(R Z6809 u68 68),Z3321,Z3321⟩⟩,⟨⟨Z909,Z4957,Z7481,Z909⟩,⟨Z1713,(R Z5640 u120 120),Z1713,Z1713⟩,⟨Z2556,Z6316,Z2556,Z2556⟩,⟨Z3593,Z6888,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z296,Z3864,Z7055,Z296⟩,⟨Z1182,Z5301,Z7743,Z1182⟩,⟨Z1931,(R Z5778 u127 127),Z1931,Z1931⟩,⟨(R u126 Z2803 126),Z6550,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4420 u127 127),Z7200,(R u108 (R u76 Z582 76) 108)⟩,⟨Z1391,Z5413,Z1391,Z1391⟩,⟨(R u108 Z2173 108),(R Z5865 u127 127),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u57 Z3029 57),(R Z6747 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z790 76),Z4644,Z7361,(R u76 Z790 76)⟩,⟨(R u23 Z1558 23),Z5525,(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨(R u126 Z2391 126),Z6122,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3376,(R Z6827 u68 68),Z3376,Z3376⟩⟩,⟨⟨(R u84 Z1001 84),Z5023,Z7550,(R u84 Z1001 84)⟩,⟨Z1757,(R Z5669 u120 120),Z1757,Z1757⟩,⟨Z2612,Z6370,Z2612,Z2612⟩,⟨Z3663,Z6910,Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37468 ok37468)
