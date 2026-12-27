import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s29002 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162443) (lf 8191327223218675843084) (lf 155653)) (node (lf 8265006124671624773776) (lf 1117015861950873696) (lf 999906876395864132) (lf 8265006124671624773776)) (node (lf 127007486173379) (lf 1008906378532012084) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798918) (lf 8412724220483030745172) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1269899) (lf 3424627) (lf 6125039693076896153626) (lf 1269899)) (node (lf 783720904639398026) (lf 963856087936090140) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 1035951066443415604) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929871) (lf 9150666049822886068324) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14161191059) (lf 131948911853575) (lf 7969786163542802956324) (lf 14161191059)) (node (lf 8855301943827497320592) (lf 119852807700520) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 135804250415303) (lf 918839882200645690) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114800375) (lf 738665112659066888) (lf 17114800375) (lf 17114800375))) (node (node (lf 711654513434574986) (lf 1144014369970962486) (lf 999892582073499690) (lf 711654513434574986)) (node (lf 140200686117047) (lf 1080958476085526572) (lf 140200686117047) (lf 140200686117047)) (node (lf 105784551419033653416149022) (lf 7822338327135587500096) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227925) (lf 5682263784414951669772) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597575) (lf 3391829) (lf 738671709728833556) (lf 1597575)) (node (lf 1351717) (lf 1080992562489983082) (lf 118754235842640) (lf 1351717)) (node (lf 7047012361) (lf 131948912001076) (lf 7047012361) (lf 7047012361)) (node (lf 62129454243941) (lf 9150566962934502342742) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7526974222789667537028) (lf 3408255) (lf 882806692369694746) (lf 7526974222789667537028)) (node (lf 11879686309) (lf 9371810766343270563868) (lf 11879686309) (lf 11879686309)) (node (lf 62128917192781) (lf 1144042956669141044) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735727) (lf 6124985639985762959368) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295408773) (lf 1053936880133685292) (lf 909817291662245924) (lf 14295408773)) (node (lf 34638307581975) (lf 954875276826345512) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 1035940071326974010) (lf 1777753) (lf 1777753)) (node (lf 16712122584) (lf 7453250292487068925960) (lf 16712122584) (lf 16712122584))) (node (node (lf 86321998758028) (lf 136348770959418) (lf 8781623053369664536624) (lf 86321998758028)) (node (lf 106115288670369) (lf 1053936877918699564) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202699579599) (lf 8412679173491640680512) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244321) (lf 5682272791614206427148) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630683653) (lf 3342687) (lf 972858889278717972) (lf 4630683653)) (node (lf 30239321546787) (lf 774704901707366428) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829979639883) (lf 981896874993221684) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121098345) (lf 8412724223781565628506) (lf 8121098345) (lf 8121098345))) (node (node (lf 1695883) (lf 864776899690758172) (lf 6494001599448057430048) (lf 1695883)) (node (lf 11879702695) (lf 918828887084204072) (lf 11879702695) (lf 11879702695)) (node (lf 14430134467) (lf 8412580088802280210486) (lf 14430134467) (lf 14430134467)) (node (lf 62129454063665) (lf 7969669054559328321544) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12416376981) (lf 125353654517812) (lf 891813892429758502) (lf 12416376981)) (node (lf 9076653868811560468630) (lf 981902372551442472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885015) (lf 1035945568885194810) (lf 16711885015) (lf 16711885015)) (node (lf 140204243140798) (lf 1071957875511640072) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14966595743) (lf 1026932871938015243) (lf 111063023091786) (lf 14966595743)) (node (lf 15235342531) (lf 9371864818334892130348) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179297) (lf 9371972915721065496640) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309867) (lf 7010501415318493364236) (lf 3309867) (lf 3309867)))) (node (node (node (lf 319495) (lf 3391851) (lf 747680008495218710) (lf 319495)) (node (lf 26940786663461) (lf 981870486713958428) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 1144030862041055284) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411765419) (lf 8634103170363527299168) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288604689) (lf 9328607272) (lf 1071944679627227168) (lf 3288604689)) (node (lf 62125695672337) (lf 119852807651368) (lf 62125695672337) (lf 62125695672337)) (node (lf 117112082825364) (lf 8265123229802647207990) (lf 117112082825364) (lf 117112082825364)) (node (lf 2023603) (lf 6493974564656153624584) (lf 2023603) (lf 2023603))) (node (node (lf 14564139169) (lf 864791193073483830) (lf 1071947978161913894) (lf 14564139169)) (node (lf 532509) (lf 1144039658134208552) (lf 532509) (lf 532509)) (node (lf 122060489244826) (lf 1117015860944044090) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227913) (lf 8191246156226359771144) (lf 3227913) (lf 3227913))) (node (node (lf 10625756967207516225552) (lf 1026938372113596502) (lf 972881979022901310) (lf 10625756967207516225552)) (node (lf 117111747289221) (lf 8486511174787770613804) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 9371954907919625748556) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 101164465651724) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286731) (lf 3293515) (lf 675621314945531924) (lf 286731)) (node (lf 2886000675) (lf 1053967666459263076) (lf 972886377069412422) (lf 2886000675)) (node (lf 1035945575395639430) (lf 1080963973643681844) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407143526599) (lf 9371954912317672259668) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 42334217707533) (lf 3375481) (lf 7969714100451206758426) (lf 42334217707533)) (node (lf 1053937981793255562) (lf 1035913683047759900) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7449862223) (lf 1144037459110920244) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574767) (lf 9150666053121420951658) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013756563) (lf 136348502523944) (lf 909828290805055524) (lf 12013756563)) (node (lf 3691421747) (lf 128649974464552) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631447) (lf 1008911876090232890) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783975) (lf 7010510420318724866056) (lf 17114783975) (lf 17114783975))) (node (node (lf 1286173) (lf 117657073008698) (lf 855785096081817648) (lf 1286173)) (node (lf 864796144030826654) (lf 7084369473998944649260) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025195727) (lf 8412634137495366893632) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211543) (lf 6272559594774731063308) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3359063) (lf 8191120062033862934548) (lf 1335443)) (node (lf 55528357437477) (lf 1117021359777448042) (lf 130849266532432) (lf 55528357437477)) (node (lf 7047159877) (lf 954868679756480564) (lf 7047159877) (lf 7047159877)) (node (lf 66528037642343) (lf 8855446079352376918102) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 385041) (lf 85770966892555) (lf 8191210137324945391642) (lf 385041)) (node (lf 1433647) (lf 8412670146501176623132) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 864791188308705334) (lf 1728595) (lf 1728595)) (node (lf 140203773452495) (lf 666607517010395144) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10256632915856606773254) (lf 3892740103) (lf 8781623046772594769956) (lf 10256632915856606773254)) (node (lf 101717107957927) (lf 1026932871938015272) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288983) (lf 1144026463994478650) (lf 6510288983) (lf 6510288983)) (node (lf 16711876792) (lf 7453277314084833198088) (lf 16711876792) (lf 16711876792))) (node (node (lf 2214846487) (lf 963875882433953856) (lf 999903583229689918) (lf 2214846487)) (node (lf 106115624206496) (lf 7527136367765052981292) (lf 106115624206496) (lf 106115624206496)) (node (lf 9371954918371161194654) (lf 8486484164185122619456) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3309861) (lf 675616916899020812) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 972858890352525332) (lf 11074084997)) (node (lf 56628540137507) (lf 8264916049926136627228) (lf 56628540137507) (lf 56628540137507)) (node (lf 99740291233317385788735498) (lf 1053954470104891444) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 9150593986731289870426) (lf 1925227) (lf 1925227))) (node (node (lf 1433759) (lf 1008892087498440732) (lf 101165807829024) (lf 1433759)) (node (lf 12819226795) (lf 1008900880973791272) (lf 12819226795) (lf 12819226795)) (node (lf 8043744303020015894674) (lf 8855355989767643299894) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1657386792661942320) (lf 6125012661583527231496) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14563942551) (lf 128651921014836) (lf 999900283486847014) (lf 14563942551)) (node (lf 16711688377) (lf 1080981565829988392) (lf 16711688377) (lf 16711688377)) (node (lf 16711950553) (lf 1144031961552699450) (lf 16711950553) (lf 16711950553)) (node (lf 3195139) (lf 8191210127429340741640) (lf 3195139) (lf 3195139))) (node (node (lf 12819095703) (lf 1080976069815566412) (lf 12348883024) (lf 12819095703)) (node (lf 6778560579) (lf 8855392013067104190508) (lf 6778560579) (lf 6778560579)) (node (lf 123709958062240) (lf 8043744298613848326220) (lf 123709958062240) (lf 123709958062240)) (node (lf 3178801) (lf 8781388846397831544844) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1368199) (lf 3539307) (lf 999900282413105174) (lf 1368199)) (node (lf 57727649128487) (lf 1053928081825628188) (lf 57727649128487) (lf 57727649128487)) (node (lf 1495239061920055308) (lf 1035945568885194804) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1925325) (lf 8855473106447699329120) (lf 1925325) (lf 1925325))) (node (node (lf 10805715085) (lf 112159246352424) (lf 7969741127546529169444) (lf 10805715085)) (node (lf 91882494582086001678942224) (lf 128649974415400) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232775720983) (lf 9150566945342316298294) (lf 52232775720983) (lf 52232775720983)) (node (lf 135255098540210) (lf 8191075019440519381000) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 972878685320429716) (lf 954863185889493046) (lf 8781650069469870669862) (lf 972878685320429716)) (node (lf 1564735) (lf 1117024657037197352) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1080989262411497530) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 8191264170624869285896) (lf 3195149) (lf 3195149))) (node (node (lf 123705863954589) (lf 1080981567373705302) (lf 999903577860980798) (lf 123705863954589)) (node (lf 1026932878448541828) (lf 8486529189186280128556) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1603338648727339076) (lf 9371999943915899535436) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3309887) (lf 7453340366678639755276) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 8781343814799604269076) (lf 1106053)) (node (lf 12013838499) (lf 1144039659006836836) (lf 972886378143219782) (lf 12013838499)) (node (lf 5973270597) (lf 112155286782004) (lf 5973270597) (lf 5973270597)) (node (lf 131407143297191) (lf 9371999948313946046548) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017446539126980612) (lf 3473785) (lf 6493992588950267789338) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 1144000075715264540) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 1117018059967332404) (lf 14966972615) (lf 14966972615)) (node (lf 110620845065368920025317422) (lf 5534653800828964536328) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46732801187861) (lf 94567328546860) (lf 7969849213937586257956) (lf 46732801187861)) (node (lf 12282388643) (lf 918839882200645672) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068439) (lf 1080969471201902650) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781943) (lf 747672310303211528) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888187405) (lf 125351036928011) (lf 1071957878195994672) (lf 18143888187405)) (node (lf 9371810785588483047582) (lf 864785690750566444) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140202833862871) (lf 7896161332227578953792) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326231) (lf 7231790286609372577804) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1089541) (lf 3359067) (lf 101165002719252) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 1144046256076603504) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973352457) (lf 1026926274868150324) (lf 5973352457) (lf 5973352457)) (node (lf 66527500754985) (lf 8855464093750886432854) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81605370723245044590002182) (lf 123154362793995) (lf 999883785980477466) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 8412724189696705167388) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 1026920777309962294) (lf 6107619411) (lf 6107619411)) (node (lf 8855513644349823500462) (lf 5682272789415183171592) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12282159251) (lf 105562444922932) (lf 7453250308979743342630) (lf 12282159251)) (node (lf 105015642841255) (lf 963886874261880872) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769429) (lf 1035944469373550650) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884563640382) (lf 855785093397463048) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 4228112411) (lf 1026926274868150279) (lf 107764488208452) (lf 4228112411)) (node (lf 5033746499) (lf 8412580083304722071596) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 8412724209487914467392) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 7231817308207136849932) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3424613) (lf 8191048005539336503318) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 9150359765465805717532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634004080183119200394) (lf 963886874261880884) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 58830516477995) (lf 9371972930014716657754) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187857) (lf 1116978478555529244) (lf 8191210140623480274976) (lf 1187857)) (node (lf 16040583343) (lf 1080958476085461032) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522515988) (lf 8634031089679745056822) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 974931) (lf 7231817306008113594376) (lf 974931) (lf 974931))) (node (node (lf 10805747849) (lf 131948911951883) (lf 8191210143922015158310) (lf 10805747849)) (node (lf 34638576050203) (lf 1080983764853276712) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 1053962166686400570) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 7453367386077380771848) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 1008922873824018516) (lf 122058139566174) (lf 1318945)) (node (lf 6778626117) (lf 8412679162496524402732) (lf 6778626117) (lf 6778626117)) (node (lf 7181475939) (lf 9371909871923351961676) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 828755799320117260) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9731907717) (lf 3375473) (lf 891795194960723990) (lf 9731907717)) (node (lf 57727112224777) (lf 819740897981153308) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758931085) (lf 1144031961552699444) (lf 13758931085) (lf 13758931085)) (node (lf 1974445) (lf 9371999954911015813216) (lf 1974445) (lf 1974445))) (node (node (lf 11879587985) (lf 117657073008680) (lf 7231889378995314442276) (lf 11879587985)) (node (lf 132504104607919) (lf 963870381587218472) (lf 132504104607919) (lf 132504104607919)) (node (lf 65427317907479) (lf 9150593966940080570422) (lf 65427317907479) (lf 65427317907479)) (node (lf 8121147479) (lf 6493992579054663139336) (lf 8121147479) (lf 8121147479))) (node (node (lf 50029725442067) (lf 1008906381149601846) (lf 7969786166841337839658) (lf 50029725442067)) (node (lf 69823350956087) (lf 918828887084269612) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701911) (lf 1117019159478976570) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162383) (lf 74773770665992) (lf 3162383) (lf 3162383))) (node (node (lf 15100813469) (lf 1144031962425442390) (lf 8191246189211708604484) (lf 15100813469)) (node (lf 1630279) (lf 9150666019036560490540) (lf 1630279) (lf 1630279)) (node (lf 15369789637) (lf 8265105231896812109908) (lf 15369789637) (lf 15369789637)) (node (lf 3227975) (lf 8191246158425383026700) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3260753) (lf 7969714097152671875092) (lf 1597573)) (node (lf 15235080355) (lf 1117019160485757030) (lf 999910174259544138) (lf 15235080355)) (node (lf 7047094343) (lf 123151745237044) (lf 7047094343) (lf 7047094343)) (node (lf 1071983720075411622) (lf 8412697199984778100822) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 95118293049477) (lf 3219847) (lf 7305658335394219212826) (lf 95118293049477)) (node (lf 97318390292621) (lf 8265006121918684200988) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223439) (lf 1117019159478976564) (lf 6510223439) (lf 6510223439)) (node (lf 140203907735787) (lf 7453115184498247565320) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10537312403) (lf 1026915279751708683) (lf 891802891542118436) (lf 10537312403)) (node (lf 3557072917) (lf 1008911876090232872) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061571222) (lf 963882476215304250) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 206716307161192) (lf 8781397851398063046664) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 86322065875085) (lf 128649974464523) (lf 891809490222497840) (lf 86322065875085)) (node (lf 4362477601) (lf 981879282807029804) (lf 4362477601) (lf 4362477601)) (node (lf 122610245099727) (lf 9150539929242110165056) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277083) (lf 7969660049559096819724) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1409392645) (lf 3162463) (lf 891794095449096212) (lf 1409392645)) (node (lf 125355399856260) (lf 85765799608348) (lf 125355399856260) (lf 125355399856260)) (node (lf 12101532535097922191368) (lf 1116998268757737524) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 62129454227497) (lf 9150639020528540401750) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1433745) (lf 85771235524636) (lf 7010501426313609642016) (lf 1433745)) (node (lf 4228243495) (lf 94561490010152) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 1116992771199549494) (lf 14698586323) (lf 14698586323)) (node (lf 1974385) (lf 7231799291609604079624) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145171) (lf 123154362794036) (lf 7969786164642314584102) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 1035944469373550632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762043093) (lf 1144030862041055290) (lf 136903762043093) (lf 136903762043093)) (node (lf 140204310257855) (lf 101164197216264) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375858207) (lf 1080969472745799744) (lf 972886383511928902) (lf 6375858207)) (node (lf 14161584323) (lf 7822338316140471222316) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 9371954901322555981888) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162411) (lf 7231844329804901122060) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7231862348606289805445) (lf 3408231) (lf 6493992586751244533782) (lf 7231862348606289805445)) (node (lf 1035923583015338118) (lf 864776894657495068) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 1035944469373550644) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 9371999951612480929882) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435957261) (lf 3489988619) (lf 891800694129475616) (lf 5435957261)) (node (lf 35737416605737) (lf 105557411659816) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307415701) (lf 8412679167994082541622) (lf 119311307415701) (lf 119311307415701)) (node (lf 679987) (lf 8191047997842755108872) (lf 679987) (lf 679987))) (node (node (lf 14563844233) (lf 139646432870407) (lf 8191246172719034187814) (lf 14563844233)) (node (lf 483373) (lf 1035953265466703912) (lf 483373) (lf 483373)) (node (lf 1558295504352788506) (lf 1026943867054456890) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3547567) (lf 882780300735184904) (lf 3547567) (lf 3547567))) (node (node (lf 10625612834976808796176) (lf 1117009265149542484) (lf 891817185193279550) (lf 10625612834976808796176)) (node (lf 55530505150469) (lf 8265123224305089069100) (lf 55530505150469) (lf 55530505150469)) (node (lf 15504023779) (lf 9150566957436944203852) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 765688909446594572) (lf 3359031) (lf 3359031)))) (node (node (node (lf 221195) (lf 3482023) (lf 82470352060438) (lf 221195)) (node (lf 58827831877675) (lf 9371765730346996776988) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 1080983764853276724) (lf 5436465223) (lf 5436465223)) (node (lf 1080992568731861164) (lf 8855473108646722584676) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 1812111379) (lf 125353654517800) (lf 828759099465662500) (lf 1812111379)) (node (lf 132504104607889) (lf 105557411708968) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311441748167) (lf 9150611981338590085174) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800631) (lf 7453223270889304653832) (lf 8523800631) (lf 8523800631))) (node (node (lf 85232590831888008332066826) (lf 1053942377691824182) (lf 101166479114282) (lf 85232590831888008332066826)) (node (lf 96114251527134608856825886) (lf 1008900880973856812) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 52232909938767) (lf 1144042956669141050) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293455) (lf 999873891047030792) (lf 3293455) (lf 3293455))) (node (node (lf 12953329809) (lf 1144034161448697946) (lf 107759119499332) (lf 12953329809)) (node (lf 5839118407) (lf 918834384642424884) (lf 5839118407) (lf 5839118407)) (node (lf 61029942616135) (lf 8412697198885266473044) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408201) (lf 8781559983183671934988) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 972854492306014220) (lf 286725)) (node (lf 1335331) (lf 1117015862219309152) (lf 8781650085962545086532) (lf 1335331)) (node (lf 127008023109831) (lf 1026920777309929524) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798886) (lf 8634085149367948017748) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1400971) (lf 3473779) (lf 828750302701420570) (lf 1400971)) (node (lf 8633859947400709554314) (lf 981870486714007580) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 1053965465221333044) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929839) (lf 9150639029324633423974) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10403111059) (lf 131950455947304) (lf 792723701350400036) (lf 10403111059)) (node (lf 1080969475564880016) (lf 123151745237032) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 119311441649815) (lf 954868679756480570) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130791) (lf 6272640657369000624136) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043492070650799079562) (lf 105562444922938) (lf 972870984980430890) (lf 8043492070650799079562)) (node (lf 140200686117039) (lf 1116987273641361452) (lf 140200686117039) (lf 140200686117039)) (node (lf 105785658228184424664121374) (lf 7896125303430559924288) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277077) (lf 5903624713299868942348) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3424597) (lf 6272640663966070390804) (lf 1204363)) (node (lf 55528088969251) (lf 1080992562758418538) (lf 1071975465952673872) (lf 55528088969251)) (node (lf 5973352517) (lf 136347495383092) (lf 5973352517) (lf 5973352517)) (node (lf 66527500755045) (lf 9371927891819419615318) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7527046280383705464964) (lf 3441023) (lf 101165405175834) (lf 7527046280383705464964)) (node (lf 11879686285) (lf 7822338307344378200092) (lf 11879686285) (lf 11879686285)) (node (lf 7584096337) (lf 1117024657037197364) (lf 7584096337) (lf 7584096337)) (node (lf 140203773485287) (lf 828743704423596040) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1237015) (lf 1080958476085461003) (lf 90166933454884) (lf 1237015)) (node (lf 11437512784544503578662) (lf 963882476215304232) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348821) (lf 1053954470104891450) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712122552) (lf 8191120055436793167880) (lf 16712122552) (lf 16712122552))) (node (node (lf 87971467526284) (lf 139647305891898) (lf 999895881279586352) (lf 87971467526284)) (node (lf 869299194036617376) (lf 1080958476085575724) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140202699579551) (lf 8855401031261475225664) (lf 140202699579551) (lf 140202699579551)) (node (lf 3277089) (lf 6051207673089068548108) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 999880487445594132) (lf 4630814725)) (node (lf 30239724216359) (lf 7084324429206577840156) (lf 30239724216359) (lf 30239724216359)) (node (lf 99739700883462732043010058) (lf 1008918473160097844) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642281) (lf 8486511200076538052698) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1302663) (lf 918820095219302428) (lf 828753601639006240) (lf 1302663)) (node (lf 12819243183) (lf 954857684640038952) (lf 12819243183) (lf 12819243183)) (node (lf 14430134419) (lf 9150449851752004452406) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792662138960) (lf 8191029983444245594120) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14563860629) (lf 126452897726516) (lf 909828290939273254) (lf 14563860629)) (node (lf 12953526455) (lf 1008923970718318632) (lf 12953526455) (lf 12953526455)) (node (lf 136904298930389) (lf 1053959967663112250) (lf 136904298930389) (lf 136904298930389)) (node (lf 140203706269886) (lf 7305766411889671651336) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10671579287) (lf 1035940073541779532) (lf 111063023288394) (lf 10671579287)) (node (lf 14161633475) (lf 7896161321232462676012) (lf 14161633475) (lf 14161633475)) (node (lf 15101313240) (lf 9150639008433912496192) (lf 15101313240) (lf 15101313240)) (node (lf 3326251) (lf 738667310071709708) (lf 3326251) (lf 3326251)))) (node (node (node (lf 581639) (lf 3441003) (lf 6494019608349008805910) (lf 581639)) (node (lf 22542605918217) (lf 1008892084880834588) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495239061920104516) (lf 981902372551442484) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1071985919098699946) (lf 9150612004428334268512) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5436088337) (lf 105562176487464) (lf 6494001601647080685604) (lf 5436088337)) (node (lf 62126769446953) (lf 123151745187880) (lf 62126769446953) (lf 62126769446953)) (node (lf 118761551593620) (lf 8412697182392592056374) (lf 118761551593620) (lf 118761551593620)) (node (lf 1859795) (lf 7305631303900850290696) (lf 1859795) (lf 1859795))) (node (node (lf 14564139145) (lf 918834388602028086) (lf 8191327237512327004198) (lf 14564139145)) (node (lf 434221) (lf 1053968763756265512) (lf 434221) (lf 434221)) (node (lf 122060489179290) (lf 1144037459110920250) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260681) (lf 891787499989942280) (lf 3260681) (lf 3260681))) (node (node (lf 10625756967207516209168) (lf 1035945571099918422) (lf 999903577189777470) (lf 10625756967207516209168)) (node (lf 125908377182341) (lf 8855446056262632734764) (lf 125908377182341) (lf 125908377182341)) (node (lf 8634112179769926238370) (lf 9150611993433217990732) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211583) (lf 972878683977744396) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 286739) (lf 3342667) (lf 6125012668180596998164) (lf 286739)) (node (lf 3422904355) (lf 1080989263955099748) (lf 108858631127110) (lf 3422904355)) (node (lf 1035945575865442438) (lf 1116992771199516724) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 127008828350631) (lf 9150611997831264501844) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 42334217805837) (lf 3408249) (lf 720660609754202138) (lf 42334217805837)) (node (lf 1417261) (lf 1053928081825677340) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 1035953265466703924) (lf 13893198023) (lf 13893198023)) (node (lf 69826438324327) (lf 9372063010803357253738) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161240211) (lf 136348770959400) (lf 101166076264484) (lf 14161240211)) (node (lf 3557187619) (lf 131948912001064) (lf 3557187619) (lf 3557187619)) (node (lf 118211661586583) (lf 1026926274868150330) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783959) (lf 7231871349203642138632) (lf 17114783959) (lf 17114783959))) (node (node (lf 18143888236565) (lf 119856096297018) (lf 101166881570864) (lf 18143888236565)) (node (lf 1144019871287656622) (lf 8264961094718503436332) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140202833862875) (lf 8855355995265201438784) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227927) (lf 6493920523659648335884) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3408215) (lf 891813891221798932) (lf 1597587)) (node (lf 55528894308389) (lf 1144042957541720170) (lf 999917871512141912) (lf 55528894308389)) (node (lf 5973254153) (lf 963875879145439284) (lf 5973254153) (lf 5973254153)) (node (lf 7584161895) (lf 9150593984532266614870) (lf 7584161895) (lf 7584161895))) (node (node (lf 385055) (lf 9060024331) (lf 891797393983979546) (lf 385055)) (node (lf 3288719403) (lf 9150539909450900865052) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 918834384642457654) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 7969660047360073564168) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10256777031044682629126) (lf 3892740107) (lf 999889284209819684) (lf 10256777031044682629126)) (node (lf 105015777091751) (lf 1053954470104891432) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769431) (lf 963886874261880890) (lf 66526963769431) (lf 66526963769431)) (node (lf 2089087) (lf 792708306576998408) (lf 2089087) (lf 2089087))) (node (node (lf 4228128799) (lf 981890280943468608) (lf 104465953521726) (lf 4228128799)) (node (lf 106115221553312) (lf 7822284272944942678060) (lf 106115221553312) (lf 106115221553312)) (node (lf 9371954918371161129118) (lf 8855419045659984740416) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162407) (lf 6125012663782550487052) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 999880488116797460) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 8412490002516081475612) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314800843) (lf 1080976068271767604) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030076801099) (lf 9371954915616207143002) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695903) (lf 1026906486276390940) (lf 101165808025632) (lf 1695903)) (node (lf 16040452267) (lf 1026915279751708712) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 9371864823832450269238) (lf 1744981) (lf 1744981)) (node (lf 1657386792259289136) (lf 6272586614173472079880) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 12416376969) (lf 128649974415371) (lf 101166210678822) (lf 12416376969)) (node (lf 136352328261814) (lf 1008926169741606952) (lf 136352328261814) (lf 136352328261814)) (node (lf 1117015867454570708) (lf 1008926169741606970) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3227907) (lf 855758702970912776) (lf 3227907) (lf 3227907))) (node (node (lf 14966579351) (lf 1080976068271767563) (lf 130854232637520) (lf 14966579351)) (node (lf 46734412128323) (lf 9150539918246993887276) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101264032) (lf 8265105227498765598796) (lf 15101264032) (lf 15101264032)) (node (lf 3211569) (lf 6272640659568023879692) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1630343) (lf 3285391) (lf 101165136936982) (lf 1630343)) (node (lf 57727112241161) (lf 1080949679992504348) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980293) (lf 1053959967663112244) (lf 13758980293) (lf 13758980293)) (node (lf 1925293) (lf 9371981940512506298464) (lf 1925293) (lf 1925293))) (node (node (lf 11879456909) (lf 112155286634507) (lf 8191102056431446442020) (lf 11879456909)) (node (lf 91882494649641645491159056) (lf 131948911951912) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 48934106488855) (lf 8412724203990356328502) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 720650714149552136) (lf 2023543) (lf 2023543))) (node (node (lf 972878685320429704) (lf 963870384875814966) (lf 828759099868315690) (lf 972878685320429704)) (node (lf 35738356244535) (lf 819749693805723692) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034775) (lf 1117018059967332410) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244301) (lf 909801898499457032) (lf 3244301) (lf 3244301))) (node (node (lf 12953329823) (lf 1117010364392734806) (lf 8781650082664010203198) (lf 12953329823)) (node (lf 1026937276495052932) (lf 9150611975841031946284) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1603338648727339044) (lf 9150666036628746534988) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3350935) (lf 855760900383555596) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 6125039689778361270292) (lf 1138821)) (node (lf 15235063971) (lf 1053968765970890854) (lf 8781623065464292442182) (lf 15235063971)) (node (lf 7047012421) (lf 116553870164020) (lf 7047012421) (lf 7047012421)) (node (lf 135805189808295) (lf 9150666041026793046100) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 86321394720901) (lf 3506553) (lf 7969732114849716273178) (lf 86321394720901)) (node (lf 26941055082509) (lf 7527136358968959959068) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 1144039658134208564) (lf 16040714439) (lf 16040714439)) (node (lf 110621361578709332567638062) (lf 5682227753418909384712) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 46732801122309) (lf 94561892663307) (lf 8191210142822503530532) (lf 46732801122309)) (node (lf 12282388627) (lf 954868679756480552) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 1116998268757737530) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 7969741112153366380552) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214830101) (lf 125353654517818) (lf 882802290967740464) (lf 2214830101)) (node (lf 1144019320927797406) (lf 918828887084318764) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123710025162911) (lf 8265096213702441074752) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162395) (lf 7305577262904345001996) (lf 3162395) (lf 3162395)))) (node (node (node (lf 872488965) (lf 3391835) (lf 855765300040679444) (lf 872488965)) (node (lf 94569074278532) (lf 1144050654123114616) (lf 94569074278532) (lf 94569074278532)) (node (lf 7047094281) (lf 1035933474257109044) (lf 7047094281) (lf 7047094281)) (node (lf 7047274537) (lf 9150611998930776129622) (lf 7047274537) (lf 7047274537))) (node (node (lf 1187979) (lf 131950455947275) (lf 8191327230915257237530) (lf 1187979)) (node (lf 3154468903) (lf 9371954881531346681884) (lf 3154468903) (lf 3154468903)) (node (lf 5839151171) (lf 1035927976698921014) (lf 5839151171) (lf 5839151171)) (node (lf 9372026984762365821102) (lf 6124994647185017716744) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14429642899) (lf 112155286732807) (lf 8191120071929467584550) (lf 14429642899)) (node (lf 105015642742935) (lf 981901273039798312) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901717) (lf 1053958868151468090) (lf 8120901717) (lf 8120901717)) (node (lf 1720444884563509310) (lf 882806691161735176) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6375596059) (lf 1026926277485690944) (lf 972885284000301124) (lf 6375596059)) (node (lf 6644392003) (lf 8855301941074556616748) (lf 6644392003) (lf 6644392003)) (node (lf 53332690018385) (lf 8486511185782886891584) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309863) (lf 7969687071156861091852) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3457381) (lf 693636812966674454) (lf 11074183301)) (node (lf 127005875298467) (lf 9371720694350722990108) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058124478226456714) (lf 981901273039798324) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1630363545429098570) (lf 8855473103149164445786) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1140957193) (lf 1116978478823964700) (lf 882793494874718240) (lf 1140957193)) (node (lf 1450033) (lf 1116987273641295912) (lf 1450033) (lf 1450033)) (node (lf 1531270608053633044) (lf 9150539923744552026166) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 974899) (lf 7305604282303086018568) (lf 974899) (lf 974899))) (node (node (lf 12416458901) (lf 131950724382772) (lf 7453376409769309945894) (lf 12416458901)) (node (lf 11584834533905444192282) (lf 1117012562409111592) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1558297154224275530) (lf 1080983764853276730) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3350935) (lf 882780299124572168) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293663) (lf 1035944471588290644) (lf 1071978769453793374) (lf 53330676293663)) (node (lf 5167947781) (lf 8855401020266358947884) (lf 5167947781) (lf 5167947781)) (node (lf 6778806307) (lf 8265123241897275113548) (lf 6778806307) (lf 6778806307)) (node (lf 3473717) (lf 7453250294686092181516) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79174032212100) (lf 3408241) (lf 8191246163922941165590) (lf 79174032212100)) (node (lf 57727649128457) (lf 7084369465202851627036) (lf 57727649128457) (lf 57727649128457)) (node (lf 112713499443340) (lf 1008926169741606964) (lf 112713499443340) (lf 112713499443340)) (node (lf 1876173) (lf 9150666047623862812768) (lf 1876173) (lf 1876173))) (node (node (lf 792721505079361672) (lf 119856096297000) (lf 765702101975515172) (lf 792721505079361672)) (node (lf 106114751766673) (lf 1008906378532012072) (lf 106114751766673) (lf 106114751766673)) (node (lf 65426780905495) (lf 9371954895824997842998) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147447) (lf 828752500516749320) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738724379) (lf 1026920779927552054) (lf 792726999885283370) (lf 50031738724379)) (node (lf 34638576148527) (lf 954857684640104492) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690001951) (lf 1144040757645852730) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211535) (lf 8191327221019652587528) (lf 3211535) (lf 3211535))) (node (node (lf 106113677893777) (lf 1008926172627337306) (lf 891820485338775620) (lf 106113677893777)) (node (lf 5302181955) (lf 9372062976718496792620) (lf 5302181955) (lf 5302181955)) (node (lf 15369543845) (lf 8412679184486756958292) (lf 15369543845) (lf 15369543845)) (node (lf 3260743) (lf 891789699013197836) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138823) (lf 3293521) (lf 720657311219318804) (lf 1138823)) (node (lf 12013887651) (lf 1117019160754192486) (lf 111057654382666) (lf 12013887651)) (node (lf 5436399625) (lf 125351036928052) (lf 5436399625) (lf 5436399625)) (node (lf 1108012517094375590) (lf 8486484176279750525014) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 112710479093893) (lf 3416479) (lf 8191102050933888303130) (lf 112710479093893)) (node (lf 11879686315) (lf 8412580074508629049372) (lf 11879686315) (lf 11879686315)) (node (lf 7583965263) (lf 1144040757645852724) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735783) (lf 630578719991365640) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295408787) (lf 1026915282369413164) (lf 8191246171619522560036) (lf 14295408787)) (node (lf 1387137825643986964) (lf 1026926274868150312) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076770979996205891734) (lf 981896874993221690) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 206716307161176) (lf 828755799051681800) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 720662262378037388) (lf 128652189450298) (lf 972874282441506864) (lf 720662262378037388)) (node (lf 106115691389105) (lf 1008900880973905964) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202699612375) (lf 9371900858127027437632) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293467) (lf 8191020978444014092300) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2483134469) (lf 3211615) (lf 7969885233938512265236) (lf 2483134469)) (node (lf 1026915284114751620) (lf 864776894657396764) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101532535098593280008) (lf 1144019866924613684) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 8121032805) (lf 9371999949413457674326) (lf 8121032805) (lf 8121032805))) (node (node (lf 1695889) (lf 85765799510023) (lf 7231862355198526914592) (lf 1695889)) (node (lf 7449468967) (lf 819749693805658152) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 7527136373262611120182) (lf 14295916739) (lf 14295916739)) (node (lf 62129856913489) (lf 7305586267904576503816) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7896026205551422750854) (lf 123154631229492) (lf 792724800862027814) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 1053958868151468072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 981902372551442490) (lf 14564384981) (lf 14564384981)) (node (lf 140203773386943) (lf 972878683709308936) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805829787) (lf 1144019867529101376) (lf 999907981276201030) (lf 10805829787)) (node (lf 15235326147) (lf 7896125292435443646508) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315920) (lf 8634103152771341254720) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195179) (lf 7453205258689818394636) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1105927) (lf 3424615) (lf 738672809240461334) (lf 1105927)) (node (lf 1035927981061849222) (lf 918820090991247388) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921925) (lf 1053958868151468084) (lf 44535388921925) (lf 44535388921925)) (node (lf 15772246187) (lf 9150666044325327929434) (lf 15772246187) (lf 15772246187))) (node (node (lf 2214731785) (lf 9328558120) (lf 87967910199328) (lf 2214731785)) (node (lf 26941055115281) (lf 112155286732840) (lf 26941055115281) (lf 26941055115281)) (node (lf 118761551708356) (lf 8486466144289054965814) (lf 118761551708356) (lf 118761551708356)) (node (lf 1666396739890462770) (lf 693629116385280008) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14564139157) (lf 139647037456436) (lf 891803992664358950) (lf 14564139157)) (node (lf 483357) (lf 1053967664244621352) (lf 483357) (lf 483357)) (node (lf 122610245066907) (lf 1035951066443415610) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 7453376393276635529224) (lf 3383707) (lf 3383707))) (node (node (lf 10625756950164884652048) (lf 981902375839809622) (lf 8191246185913173721150) (lf 10625756950164884652048)) (node (lf 55531042021381) (lf 8634058105779951190060) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789635) (lf 9371927886321861476428) (lf 15369789635) (lf 15369789635)) (node (lf 3408183) (lf 828759097855049740) (lf 3408183) (lf 3408183)))) (node (node (node (lf 352267) (lf 3506545) (lf 8191327228716233981974) (lf 352267)) (node (lf 90067113590792198824411146) (lf 864776894657544220) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 1117012562409111604) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 9150621013826612281444) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 126452897726504) (lf 7231916400593078714404) (lf 1812127763)) (node (lf 864788446912544912) (lf 112155286781992) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311441748119) (lf 9371972910223507357750) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 738665111048454152) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590957989897410068490) (lf 1080963975456096310) (lf 1071957877793341482) (lf 85232590957989897410068490)) (node (lf 96114251522628260181950494) (lf 1026915279751774252) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825364451415) (lf 1117024657037197370) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326223) (lf 8781650052977196253192) (lf 3326223) (lf 3326223))) (node (node (lf 15100813457) (lf 1026943869403299936) (lf 8191327254005001420868) (lf 15100813457)) (node (lf 6912860231) (lf 954863182198259764) (lf 6912860231) (lf 6912860231)) (node (lf 61029942616103) (lf 8486484175180238897236) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424585) (lf 999876089399083020) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 548869) (lf 3244363) (lf 999876090070286348) (lf 548869)) (node (lf 2617548835) (lf 1144037459983581280) (lf 1071964470836527172) (lf 2617548835)) (node (lf 963883583311200390) (lf 1035927976698888244) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108203214755541699262988326) (lf 8855446078252865290324) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1663115) (lf 3506547) (lf 7010483408616565243930) (lf 1663115)) (node (lf 1053937981860438154) (lf 1008892084880883740) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 6375989319) (lf 1080987063388209204) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574823) (lf 9150666050922397696102) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013723795) (lf 131948911853579) (lf 855785095276511268) (lf 12013723795)) (node (lf 1080969475564863632) (lf 125351036928040) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 135804250415255) (lf 963875879145439290) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130775) (lf 6494001586253917896712) (lf 16712130775) (lf 16712130775))) (node (node (lf 981871590655615114) (lf 112159514787898) (lf 999892582744703018) (lf 981871590655615114)) (node (lf 140200686117023) (lf 1144008871808237612) (lf 140200686117023) (lf 140200686117023)) (node (lf 105785658223678075989245982) (lf 8043699256020504772672) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293461) (lf 6051198665889813790732) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335435) (lf 3473749) (lf 828753600833699860) (lf 1335435)) (node (lf 55528894275619) (lf 1117021358502264839) (lf 122052770775120) (lf 55528894275619)) (node (lf 7047094341) (lf 139646432919604) (lf 7047094341) (lf 7047094341)) (node (lf 7047274597) (lf 8412724221582542372950) (lf 7047274597) (lf 7047274597))) (node (node (lf 7527046286980976582794) (lf 3473791) (lf 972878684917268506) (lf 7527046286980976582794)) (node (lf 11611185293) (lf 8265060165114212745244) (lf 11611185293) (lf 11611185293)) (node (lf 6510223377) (lf 1144046255204073524) (lf 6510223377) (lf 6510223377)) (node (lf 140203773485263) (lf 7231790284410349322248) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 47832446984211) (lf 1080958477897957420) (lf 8191327236412815376420) (lf 47832446984211)) (node (lf 11437512784544503578646) (lf 981896874993221672) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973401685) (lf 1080976068271767610) (lf 5973401685) (lf 5973401685)) (node (lf 136905708208312) (lf 828759097586614280) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1302559) (lf 918839882200645639) (lf 909831590682116158) (lf 1302559)) (node (lf 106115624272048) (lf 1116987273641410604) (lf 106115624272048) (lf 106115624272048)) (node (lf 9371954918371161194702) (lf 8265123235300205346880) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3326241) (lf 6272568601973985820684) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 81370840432660) (lf 9463472261)) (node (lf 56628540153895) (lf 7527046286976412385308) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291179273090748661770) (lf 1026932871938015284) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584161833) (lf 8634085152666482901082) (lf 7584161833) (lf 7584161833))) (node (node (lf 1433735) (lf 954848891969896476) (lf 747685506053357600) (lf 1433735)) (node (lf 16040468655) (lf 963864884028997672) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 8265060179407863906358) (lf 14698569923) (lf 14698569923)) (node (lf 1657386792662138928) (lf 675614717875765256) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10805764233) (lf 126450682724363) (lf 101166210482214) (lf 10805764233)) (node (lf 136902151184567) (lf 1026938369496236072) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272277) (lf 1080981565829988410) (lf 15101272277) (lf 15101272277)) (node (lf 1148553160883421374) (lf 7453340364479616499720) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12819095707) (lf 1035940073810214988) (lf 118759604551760) (lf 12819095707)) (node (lf 15235375299) (lf 8265096202707324796972) (lf 15235375299) (lf 15235375299)) (node (lf 123709958062240) (lf 9150666030031676768320) (lf 123709958062240) (lf 123709958062240)) (node (lf 3440941) (lf 7969732107153134878732) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1122439) (lf 3457387) (lf 909828289865531414) (lf 1122439)) (node (lf 57727112241189) (lf 1026906483658752028) (lf 57727112241189) (lf 57727112241189)) (node (lf 1495239061920104460) (lf 1008923970718318644) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1974507) (lf 9371972933313251541088) (lf 1974507) (lf 1974507))) (node (node (lf 5436219409) (lf 105562444922920) (lf 828753601907441700) (lf 5436219409)) (node (lf 62125695639569) (lf 125351036878888) (lf 62125695639569) (lf 62125695639569)) (node (lf 1761367) (lf 8486484158687564480566) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 7453205256490795139080) (lf 1859763) (lf 1859763))) (node (node (lf 828750302433935496) (lf 918834388870463542) (lf 972868785957175334) (lf 828750302433935496)) (node (lf 434205) (lf 1080990361923141672) (lf 434205) (lf 434205)) (node (lf 120410617757850) (lf 1035953265466703930) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293449) (lf 8781541966586139164680) (lf 3293449) (lf 3293449))) (node (node (lf 10805829789) (lf 1053959967663112199) (lf 8191327250706466537534) (lf 10805829789)) (node (lf 1026937276964839618) (lf 9150593961442522431532) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1876069) (lf 8855473095452583051340) (lf 1876069) (lf 1876069)) (node (lf 3244351) (lf 101164465848332) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548899) (lf 3375437) (lf 7010456383720266088468) (lf 548899)) (node (lf 11208532131) (lf 1080989264223535204) (lf 1071965570347958342) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 1144014369366392884) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805726941383) (lf 9371972926716181774420) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 80999653353768227677749252) (lf 3424633) (lf 8781370839695903424538) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 1080949679992553500) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 1053967664244621364) (lf 14966972619) (lf 14966972619)) (node (lf 69826438324303) (lf 9372063014101892137072) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7748434236364146507923) (lf 139647305891880) (lf 101166076461092) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 136347495383080) (lf 3959873587) (lf 3959873587)) (node (lf 135804653068487) (lf 1035933474257109050) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783927) (lf 7305658325498614562824) (lf 17114783927) (lf 17114783927))) (node (node (lf 18143888236557) (lf 123154362794042) (lf 999900284157935664) (lf 18143888236557)) (node (lf 1144019871287656606) (lf 9150404810258172526636) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123710025195679) (lf 9150503900445091135552) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277079) (lf 828743704692031500) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 3424599) (lf 101165002522644) (lf 1597603)) (node (lf 55528894341157) (lf 1117024658043895920) (lf 1071975465952804952) (lf 55528894341157)) (node (lf 7046995977) (lf 981890277923356724) (lf 7046995977) (lf 7046995977)) (node (lf 62129454243881) (lf 9371954913417183887446) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 647199) (lf 112159246352395) (lf 8191246166121964421146) (lf 647199)) (node (lf 3288719399) (lf 8412679153700431380508) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 954863182198292534) (lf 6107603027) (lf 6107603027)) (node (lf 9372026984762366017742) (lf 8191020976244990836744) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10256777044239291965446) (lf 9328607284) (lf 828755801064947750) (lf 10256777044239291965446)) (node (lf 105015777091735) (lf 1080976068271767592) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901719) (lf 981901273039798330) (lf 8120901719) (lf 8120901719)) (node (lf 69826438225983) (lf 7969786148149640167432) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375612447) (lf 981890281211904064) (lf 1071961177267748926) (lf 6375612447)) (node (lf 4765294659) (lf 7896071249239915102252) (lf 4765294659) (lf 4765294659)) (node (lf 9371954918370892693662) (lf 9150566950839874437184) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3211559) (lf 828747003226963980) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3375461) (lf 1071938082557460500) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 8633850931400998748188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314768067) (lf 1117004865827602484) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076801067) (lf 8486529214475047567450) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1695919) (lf 1035913685262712860) (lf 855771895499833376) (lf 1695919)) (node (lf 12819226791) (lf 1035922479140667432) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 8265096208204882935862) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175186096) (lf 828747002958528520) (lf 16175186096) (lf 16175186096))) (node (node (lf 14563860617) (lf 128652189450292) (lf 1071957877524906022) (lf 14563860617)) (node (lf 4228341787) (lf 1026940568519524392) (lf 4228341787) (lf 4228341787)) (node (lf 1794139) (lf 1026940568519524410) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 8781505937789120135176) (lf 3260675) (lf 3260675))) (node (node (lf 14966841503) (lf 1117004867103031372) (lf 999917876880851032) (lf 14966841503)) (node (lf 55530505150531) (lf 9371900847131911159852) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859683) (lf 8412679180088710447180) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 828753600296828940) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122313) (lf 3309935) (lf 8191210135125922136086) (lf 1122313)) (node (lf 26940786647049) (lf 1116978477548339228) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 1080981565829988404) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974501) (lf 8855491120846208843872) (lf 1974501) (lf 1974501))) (node (node (lf 10805715081) (lf 116557292929064) (lf 747687705076613156) (lf 10805715081)) (node (lf 106114751783085) (lf 136347495333928) (lf 106114751783085) (lf 106114751783085)) (node (lf 47834326425623) (lf 8634085132875273601078) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523817079) (lf 6125057697579801018376) (lf 8523817079) (lf 8523817079))) (node (node (lf 972878685320413320) (lf 981884783385329718) (lf 7231916403891613597738) (lf 972878685320413320)) (node (lf 69823350956091) (lf 94561892728876) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701915) (lf 1144039658134208570) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260685) (lf 972852292208951304) (lf 3260685) (lf 3260685))) (node (node (lf 10805813393) (lf 1117010364661170262) (lf 891820483728162884) (lf 10805813393)) (node (lf 8412670172895966150788) (lf 9371972904725949218860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603336999258325028) (lf 9372062994310682837068) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3547567) (lf 882782499758440460) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 828750302298767380) (lf 1204357)) (node (lf 11476983971) (lf 1080990363466727526) (lf 999907975907491910) (lf 11476983971)) (node (lf 4765294601) (lf 117653516009524) (lf 4765294601) (lf 4765294601)) (node (lf 1108016365720846534) (lf 9372062998708729348180) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 95118293082253) (lf 3539321) (lf 6272640667264605274138) (lf 95118293082253)) (node (lf 11068262641749675245580) (lf 7822284264148849655836) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040845519) (lf 1053968763756265524) (lf 16040845519) (lf 16040845519)) (node (lf 110621361578709332299202606) (lf 6124949611188743929864) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10182836931262867980292) (lf 94567328596012) (lf 8191237164420267802660) (lf 10182836931262867980292)) (node (lf 100067571941522) (lf 963875879145439272) (lf 100067571941522) (lf 100067571941522)) (node (lf 9076798002144061571270) (lf 1144019866924613690) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 8191102041038283653128) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397525) (lf 126450682773515) (lf 891809488611885104) (lf 88521223397525)) (node (lf 1581121) (lf 954857684640153644) (lf 1581121) (lf 1581121)) (node (lf 140202833862863) (lf 8412670166292385923136) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195163) (lf 7453151215494289850380) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 7305793440084505690132) (lf 1409359877)) (node (lf 125355869642914) (lf 774704900767809564) (lf 125355869642914) (lf 125355869642914)) (node (lf 7047159817) (lf 1053947873035026484) (lf 7047159817) (lf 7047159817)) (node (lf 66528037642341) (lf 9371972927815693402198) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187975) (lf 85771235426332) (lf 6125057710773940551712) (lf 1187975)) (node (lf 4228243499) (lf 8855464061865049227292) (lf 4228243499) (lf 4228243499)) (node (lf 6107586579) (lf 1053942375476838454) (lf 6107586579) (lf 6107586579)) (node (lf 9372026984762097385646) (lf 6272568599774962565128) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14429708439) (lf 112155286732811) (lf 828759099599880230) (lf 14429708439)) (node (lf 135802505322647) (lf 1008922871206674472) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120967257) (lf 1080980466318344250) (lf 8120967257) (lf 8120967257)) (node (lf 140204310388959) (lf 891813890416492552) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 4228112407) (lf 1035933476472012864) (lf 107764488405060) (lf 4228112407)) (node (lf 13356277955) (lf 9150449846254446313516) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018337) (lf 8634085138372831739968) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326247) (lf 828750301761896460) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3506533) (lf 720658410730946582) (lf 13221666949)) (node (lf 127005875364007) (lf 819740897712701468) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058123378647646346) (lf 1008922871206674484) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1630363545429098538) (lf 8855491117547673960538) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 2214731789) (lf 94560953106443) (lf 891800692518862880) (lf 2214731789)) (node (lf 62125695688745) (lf 1144008871808172072) (lf 62125695688745) (lf 62125695688745)) (node (lf 1531272257522401300) (lf 9371900852629469298742) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 811091) (lf 7453178234893030866952) (lf 811091) (lf 811091))) (node (node (lf 14563942549) (lf 136348502523956) (lf 891803991053746214) (lf 14563942549)) (node (lf 532539) (lf 1144034160575987752) (lf 532539) (lf 532539)) (node (lf 1558297154224275482) (lf 1117012562409111610) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3482023) (lf 7969876220142187741192) (lf 3482023) (lf 3482023))) (node (node (lf 53330676293661) (lf 1080980467862077524) (lf 130854232637544) (lf 53330676293661)) (node (lf 6778691653) (lf 9150548925446248644652) (lf 6778691653) (lf 6778691653)) (node (lf 7181492323) (lf 8634058123372137234508) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 7969759128750899150860) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1138699) (lf 3441009) (lf 891795196571336726) (lf 1138699)) (node (lf 10920940892388331913224) (lf 7822239228152575868956) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1695823) (lf 1026940568519524404) (lf 1695823) (lf 1695823)) (node (lf 1876141) (lf 9372026976508780085344) (lf 1876141) (lf 1876141))) (node (node (lf 1204243) (lf 123154362794024) (lf 7969759141945038684196) (lf 1204243)) (node (lf 132504104607917) (lf 1026920777309929512) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511432038939215151174) (lf 8486529194683838267446) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800679) (lf 7010501413119470108680) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738740763) (lf 1035927978913873974) (lf 855785095679164458) (lf 50031738740763)) (node (lf 69823216705591) (lf 963864884029063212) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701903) (lf 1080992560946430010) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244303) (lf 972852293282758664) (lf 3244303) (lf 3244303))) (node (node (lf 123705863938193) (lf 1080983766396960858) (lf 7969903274725300846660) (lf 123705863938193)) (node (lf 5839052867) (lf 100059450884148) (lf 5839052867) (lf 5839052867)) (node (lf 125909249589412) (lf 8855401042256591503444) (lf 125909249589412) (lf 125909249589412)) (node (lf 3293511) (lf 909804095912099852) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 8781370836397368541204) (lf 1204359)) (node (lf 15235113123) (lf 1144040758250029158) (lf 972888577166475338) (lf 15235113123)) (node (lf 7047159879) (lf 126450682773556) (lf 7047159879) (lf 7047159879)) (node (lf 1108016365720617126) (lf 8634058128869695373398) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112711552966797) (lf 3359103) (lf 6494019610548032061466) (lf 112711552966797)) (node (lf 95119232770189) (lf 8486367050803601473564) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223437) (lf 1080992560946430004) (lf 6510223437) (lf 6510223437)) (node (lf 132507192058063) (lf 8190984947447971807240) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10537312389) (lf 1035922481624170540) (lf 891802893152731172) (lf 10537312389)) (node (lf 1499191) (lf 1035933474257109032) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 1008918473160097850) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 206716307046488) (lf 7010528434717234380808) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 87971467575444) (lf 131948912001035) (lf 96764003221552) (lf 87971467575444)) (node (lf 106115691389089) (lf 1026915279751823404) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202699612367) (lf 8043744292016778559552) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178785) (lf 666609717644263436) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630618117) (lf 3277151) (lf 891794097059708948) (lf 4630618117)) (node (lf 125355869642884) (lf 1026906483658653724) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663051) (lf 954875276826345524) (lf 1663051) (lf 1663051)) (node (lf 66527500738601) (lf 9150666042126304673878) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1302667) (lf 85765799510027) (lf 738678306798600224) (lf 1302667)) (node (lf 7449600047) (lf 94561892663336) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 8043645207327418089526) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913457) (lf 7453160220494521352200) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805764245) (lf 125351036878855) (lf 855785095410728998) (lf 10805764245)) (node (lf 9076626847213796245654) (lf 1080980466318344232) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930391) (lf 1008923970718318650) (lf 136904298930391) (lf 136904298930391)) (node (lf 140204243271902) (lf 999900281473581064) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10805829783) (lf 963882479503720524) (lf 108864000032838) (lf 10805829783)) (node (lf 13624729795) (lf 8633995055385167888428) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457315872) (lf 8855464081656258527296) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244331) (lf 7969714092754625363980) (lf 3244331) (lf 3244331)))) (node (node (node (lf 73735) (lf 3457383) (lf 828753600967917590) (lf 73735)) (node (lf 1035927981531652230) (lf 954848888547082268) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921869) (lf 1080980466318344244) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962059) (lf 9372026973210245202010) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288473609) (lf 100064618266664) (lf 972865487422292000) (lf 3288473609)) (node (lf 62125695672361) (lf 116553870114856) (lf 62125695672361) (lf 62125695672361)) (node (lf 118761551708308) (lf 9150548930943806783542) (lf 118761551708308) (lf 118761551708308)) (node (lf 2023651) (lf 6051252706886319079432) (lf 2023651) (lf 2023651))) (node (node (lf 12416458889) (lf 139646432870411) (lf 8781559997477323096102) (lf 12416458889)) (node (lf 532533) (lf 1080989262411497512) (lf 532533) (lf 532533)) (node (lf 122610245001371) (lf 1053965465221333050) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 891787498379329544) (lf 3178761) (lf 3178761))) (node (node (lf 10625756967207516225564) (lf 1008923973335646294) (lf 891817186803892286) (lf 10625756967207516225564)) (node (lf 125908377182403) (lf 8855419034664868462636) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772475619) (lf 8486511192379956658252) (lf 15772475619) (lf 15772475619)) (node (lf 3424567) (lf 7969786150348663422988) (lf 3424567) (lf 3424567)))) (node (node (node (lf 614411) (lf 3359091) (lf 972859989864153110) (lf 614411)) (node (lf 90068884478223274941366282) (lf 918820090991296540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 1144034160575987764) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929895) (lf 9150639028225121796196) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10403094675) (lf 126453166161960) (lf 7453277329477995986980) (lf 10403094675)) (node (lf 1080969475564880044) (lf 116553870164008) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122610110881991) (lf 9150666024534118629430) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798647) (lf 7969732104954111623176) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407194837147) (lf 1116992772206690358) (lf 8191210146121038413866) (lf 120407194837147)) (node (lf 106115691372719) (lf 1035922479140732972) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825364451407) (lf 1144046255204073530) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178773) (lf 1071931485487693832) (lf 3178773) (lf 3178773))) (node (node (lf 15101075617) (lf 1035951068658057312) (lf 972885278631592004) (lf 15101075617)) (node (lf 6912925767) (lf 963870381587218484) (lf 6912925767) (lf 6912925767)) (node (lf 57731273252903) (lf 8855419056655101018196) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457353) (lf 76972793921548) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 155659) (lf 3260747) (lf 1071933684510949388) (lf 155659)) (node (lf 2885984291) (lf 1035953267949748324) (lf 8781560015069509140550) (lf 2885984291)) (node (lf 1035941177349128326) (lf 1053942375476805684) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108203214782563847118569510) (lf 9150593983432754987092) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1155085) (lf 3252619) (lf 7231844337501482516506) (lf 1155085)) (node (lf 1053936882281627786) (lf 1026906483658801180) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7449731143) (lf 1117015860944044084) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574799) (lf 9372063008604333998182) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14161207443) (lf 131950724382760) (lf 882806693040783396) (lf 14161207443)) (node (lf 1466419) (lf 126450682773544) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 981890277923356730) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130743) (lf 828753600028393480) (lf 16712130743) (lf 16712130743))) (node (node (lf 981871590588432522) (lf 116557561364538) (lf 8781650071668893925418) (lf 981871590588432522)) (node (lf 140200551833759) (lf 819749694074175532) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025195735) (lf 8265060184905422045248) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162391) (lf 6124985642184786214924) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3490133) (lf 747678908983590932) (lf 1597579)) (node (lf 29140078370853) (lf 1117021358502264843) (lf 1071978764487606352) (lf 29140078370853)) (node (lf 5436383241) (lf 918839882200645684) (lf 5436383241) (lf 5436383241)) (node (lf 57731273498665) (lf 8634085150467459645526) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 253969) (lf 3506559) (lf 101165405372442) (lf 253969)) (node (lf 792728653582860428) (lf 8412634117704157593628) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901350691461298487312) (lf 1144050653250650164) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140203773485231) (lf 7305577260705321746440) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47832447049751) (lf 100064886702132) (lf 972867686445547556) (lf 47832447049751)) (node (lf 11437512780695877238806) (lf 1008918473160097832) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882133) (lf 1117004865827602490) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905708208312) (lf 7305703361494888349704) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 2214846491) (lf 918839882200645643) (lf 104465953325118) (lf 2214846491)) (node (lf 106115624272032) (lf 1144008871808286764) (lf 106115624272032) (lf 106115624272032)) (node (lf 8265145767599913156766) (lf 8412697187890150195264) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3195173) (lf 6493929530858903093260) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 8191327227616722354196) (lf 10000343173)) (node (lf 30239724199971) (lf 7822194192156302082076) (lf 30239724199971) (lf 30239724199971)) (node (lf 99740291233317385855918090) (lf 1035940071326974004) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121032745) (lf 8855446081551400173658) (lf 8121032745) (lf 8121032745))) (node (node (lf 1695879) (lf 963856091224653852) (lf 828759099197227040) (lf 1695879)) (node (lf 11745452199) (lf 981879282806915112) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 8633995060882726027318) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488242360368) (lf 6051225685288554807304) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12416458903) (lf 128649974415367) (lf 972878685722574886) (lf 12416458903)) (node (lf 16711622839) (lf 1053959967663112232) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 1117010363385823290) (lf 16711885013) (lf 16711885013)) (node (lf 3162371) (lf 7969849198544423469064) (lf 3162371) (lf 3162371))) (node (node (lf 14966579355) (lf 1053954470104891403) (lf 122058139484240) (lf 14966579355)) (node (lf 1613893) (lf 8412670155297269645356) (lf 1613893) (lf 1613893)) (node (lf 15101313184) (lf 9150539935839179931724) (lf 15101313184) (lf 15101313184)) (node (lf 3522861) (lf 738667311682322444) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1237127) (lf 3506539) (lf 101165136740374) (lf 1237127)) (node (lf 26940786663433) (lf 1035913683047710748) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495237412451287052) (lf 1026938369496236084) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1925349) (lf 8634112177562782056544) (lf 1925349) (lf 1925349))) (node (node (lf 9731940489) (lf 112155286634503) (lf 747687703466000420) (lf 9731940489)) (node (lf 91880723694654925561987088) (lf 126450682724392) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232775721031) (lf 8855419040162426601526) (lf 52232775721031) (lf 52232775721031)) (node (lf 1728691) (lf 720650712538939400) (lf 1728691) (lf 1728691))) (node (node (lf 972865490509791368) (lf 954863185621057590) (lf 999890383721447462) (lf 972865490509791368)) (node (lf 368669) (lf 1117019159478976552) (lf 368669) (lf 368669)) (node (lf 999919527894007962) (lf 1053967664244621370) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178765) (lf 909801896888844296) (lf 3178765) (lf 3178765))) (node (node (lf 106113677910173) (lf 1053959967663112203) (lf 972881980096708670) (lf 106113677910173)) (node (lf 954875284410613892) (lf 9371954890327439704108) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731139018789) (lf 9150639015030982262860) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277119) (lf 1071957875780075532) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 7969687075554907602964) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 1117018061242564708) (lf 8191327255104513048646) (lf 11476967587)) (node (lf 5436399685) (lf 105557411708980) (lf 5436399685) (lf 5436399685)) (node (lf 135805726941351) (lf 9150639019429028773972) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81000833945388945089052676) (lf 3449251) (lf 6272631660065350516762) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 1116978477548388380) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 1080989262411497524) (lf 16040714443) (lf 16040714443)) (node (lf 110621361578709332567834702) (lf 5460866824533992112136) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1220629) (lf 94561490010123) (lf 7305766427282834440228) (lf 1220629)) (node (lf 3691405331) (lf 139646432919592) (lf 3691405331) (lf 3691405331)) (node (lf 122609976533143) (lf 1053947873035026490) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781975) (lf 7453232278088559411208) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944730714125) (lf 123154631229498) (lf 101166881767472) (lf 15944730714125)) (node (lf 1144019871287591070) (lf 9371765739143089799212) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 123710025162959) (lf 9371864829330008408128) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293463) (lf 7010429357724455305228) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 972878684514615316) (lf 7158066364012550996100)) (node (lf 88253503491431971867082756) (lf 1117024658312331376) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047159889) (lf 1008911876090232884) (lf 7047159889) (lf 7047159889)) (node (lf 8121032807) (lf 8634103164865969160278) (lf 8121032807) (lf 8121032807))) (node (node (lf 647215) (lf 117656804573195) (lf 8191264180520473935898) (lf 647215)) (node (lf 4228259887) (lf 8265123215508996046876) (lf 4228259887) (lf 4228259887)) (node (lf 5704933395) (lf 1008906378532044854) (lf 5704933395) (lf 5704933395)) (node (lf 9372026984762366017710) (lf 666607518621007880) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 84023517546408279781031942) (lf 105557411659783) (lf 7010528451209908797478) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 1117004865827602472) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288981) (lf 1008922871206674490) (lf 6510288981) (lf 6510288981)) (node (lf 1720444884563640414) (lf 792708308187611144) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2080595991) (lf 1008911878707740736) (lf 891820490707484740) (lf 2080595991)) (node (lf 5033730115) (lf 8265006130714777223212) (lf 5033730115) (lf 5033730115)) (node (lf 9371950412022486253726) (lf 9371927879724791709760) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3227943) (lf 7010456379322219577356) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074117765) (lf 3391845) (lf 7010456384819777716246) (lf 11074117765)) (node (lf 88859811120685952419553286) (lf 8855211860285916020764) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8043708269824413548682) (lf 1144026463994478644) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076604459) (lf 8855464095949909688410) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7600842271574581133446) (lf 1053928084040663068) (lf 7969849211738563002400) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 1053936877918584872) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522516036) (lf 8412670160794827784246) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 974947) (lf 7010456377123196321800) (lf 974947) (lf 974947))) (node (node (lf 14564139159) (lf 131950455947316) (lf 7305766428382346068006) (lf 14564139159)) (node (lf 34638576115755) (lf 1053962166686400552) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232909905995) (lf 1035947767908483130) (lf 52232909905995) (lf 52232909905995)) (node (lf 3285391) (lf 7305793433487435923464) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627843104918) (lf 963886877550231636) (lf 118759604682840) (lf 8191210140627843104918)) (node (lf 5704884293) (lf 8265105209906579554348) (lf 5704884293) (lf 5704884293)) (node (lf 6913040483) (lf 8855401037858544992332) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 747674509326467084) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740061023700435124228) (lf 3342703) (lf 882787997316579350) (lf 9740061023700435124228)) (node (lf 57727649128485) (lf 1144000075715215388) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758980237) (lf 1117010363385823284) (lf 13758980237) (lf 13758980237)) (node (lf 1974477) (lf 9150639026026098540640) (lf 1974477) (lf 1974477))) (node (node (lf 11879456905) (lf 117656804573224) (lf 828755800930730020) (lf 11879456905)) (node (lf 132503030849709) (lf 139646432870440) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641372183) (lf 8855446061760190873654) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147495) (lf 6272631650169745866760) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 981884783653765174) (lf 792726998274670634) (lf 1269787)) (node (lf 35738356211759) (lf 864785690750517292) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690001999) (lf 1053968763756265530) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293453) (lf 999873890375827464) (lf 3293453) (lf 3293453))) (node (node (lf 12953329821) (lf 1144031962157006934) (lf 7969885260326791331908) (lf 12953329821)) (node (lf 1026937276964839556) (lf 9150638997438796218412) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1603338648727093284) (lf 8043744303011894837332) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3211591) (lf 891789697402585100) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 7010483405318030360596) (lf 1335429)) (node (lf 12013854883) (lf 1080990363735162982) (lf 1071965570348154950) (lf 12013854883)) (node (lf 5973352519) (lf 119852807700532) (lf 5973352519) (lf 5973352519)) (node (lf 1108016365720846502) (lf 8265123247394833252438) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 112710479126669) (lf 3187075) (lf 828753601236353050) (lf 112710479126669)) (node (lf 97318390292645) (lf 8043645193033766928412) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071978770998051014) (lf 1080990361923141684) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 110621361574202983892762670) (lf 7305541231908302716936) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10182981046450943836164) (lf 918828887084204043) (lf 882795693897973796) (lf 10182981046450943836164)) (node (lf 29140480991253) (lf 981890277923356712) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191327264458147414166) (lf 954875276826345530) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693419988264484952) (lf 747672311913824264) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 88521223397517) (lf 126453166161978) (lf 8191246178216592326704) (lf 88521223397517)) (node (lf 35738356162593) (lf 963864884029112364) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862815) (lf 8855392024062220468288) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244315) (lf 666609716033650700) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 882786897804951572) (lf 2483101701)) (node (lf 1026915284114751620) (lf 85765396955164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101532535098593296452) (lf 1080969471201902644) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 7584161893) (lf 8855491115348650704982) (lf 7584161893) (lf 7584161893))) (node (node (lf 1302673) (lf 85765396856839) (lf 6493992592248802672672) (lf 1302673)) (node (lf 7449468971) (lf 9371972895929856196636) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 1080963973643714614) (lf 14430150867) (lf 14430150867)) (node (lf 9372022478413690945710) (lf 7010438362724686807048) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429905047) (lf 117656804573236) (lf 792724799251415078) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 1026937269984591912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509781) (lf 1117009263874179130) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310388927) (lf 909828288926007304) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6375596055) (lf 1035933476740448320) (lf 108863999836230) (lf 6375596055)) (node (lf 13624713411) (lf 9371810775139363586092) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 8855446067257749012544) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457321) (lf 7010483400919983849484) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221798021) (lf 3359079) (lf 6272631657866327261206) (lf 13221798021)) (node (lf 819750800901554310) (lf 85765799706652) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478159274122) (lf 1026937269984591924) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1630361895557480490) (lf 9150639022727563657306) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3288473613) (lf 94567328481320) (lf 8191246169420499304480) (lf 3288473613)) (node (lf 62126769446959) (lf 3892740136) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311307530437) (lf 8043744286519220420662) (lf 119311307530437) (lf 119311307530437)) (node (lf 811059) (lf 693629114774667272) (lf 811059) (lf 811059))) (node (node (lf 12416360585) (lf 136348770959412) (lf 7969885243834116915238) (lf 12416360585)) (node (lf 483381) (lf 1026943867054456872) (lf 483381) (lf 483381)) (node (lf 1558297154224209946) (lf 1144034160575987770) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3514795) (lf 8191237149027105013768) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293649) (lf 1117009264881107028) (lf 7969876249829001691198) (lf 53330676293649)) (node (lf 55531042086981) (lf 9371909854331165917228) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181459491) (lf 8855419052257054507084) (lf 7181459491) (lf 7181459491)) (node (lf 3522869) (lf 8191120057635816423436) (lf 3522869) (lf 3522869)))) (node (node (node (lf 106507) (lf 3457393) (lf 909809595080851478) (lf 106507)) (node (lf 1400875) (lf 8412535038512355262492) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 1053962166686400564) (lf 5436465227) (lf 5436465227)) (node (lf 1679533) (lf 9372063005305799114848) (lf 1679533) (lf 1679533))) (node (node (lf 1543675923) (lf 125353386082344) (lf 765702103586127908) (lf 1543675923)) (node (lf 132503030833297) (lf 1035927976698888232) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110882003) (lf 8634103147273783115830) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800663) (lf 7305649318299359805448) (lf 8523800663) (lf 8523800663))) (node (node (lf 85231410240267290920763402) (lf 1035927979182309430) (lf 101166478917674) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 981879282806980652) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825498701855) (lf 1117021358502264890) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260687) (lf 8781623031379431981064) (lf 3260687) (lf 3260687))) (node (node (lf 123708011454621) (lf 1117012563684425818) (lf 972885277557784644) (lf 123708011454621)) (node (lf 6912794691) (lf 864791188308672564) (lf 6912794691) (lf 6912794691)) (node (lf 1892455) (lf 9150548947436481200212) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 8191264172823892541452) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335431) (lf 3375445) (lf 7969732111551181389844) (lf 1335431)) (node (lf 8338730055520019054755) (lf 1144040758518464614) (lf 999910174930747466) (lf 8338730055520019054755)) (node (lf 5973270537) (lf 128649974464564) (lf 5973270537) (lf 5973270537)) (node (lf 9076870067985174806694) (lf 8855419057754612645974) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 6346382602072256233604) (lf 3383707) (lf 8191120065332397817882) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 8633941003393546321948) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965261) (lf 1117021358502264884) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735759) (lf 5534689829625983565832) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295474325) (lf 1053936877918584843) (lf 909817290051633188) (lf 14295474325)) (node (lf 30239992635415) (lf 1116998268757737512) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 1026932871938015290) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775325369) (lf 7305676339897124077576) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 87971467575436) (lf 131950724382778) (lf 972874283515314224) (lf 87971467575436)) (node (lf 106115691323553) (lf 1035922479140782124) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202699612319) (lf 8265105220901695832128) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211553) (lf 8781316788803793485836) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 8191264177221939052564) (lf 2483200005)) (node (lf 1368103) (lf 774704901304713244) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 963882476215304244) (lf 58829979623499) (lf 58829979623499)) (node (lf 7047258153) (lf 9372026971011221946454) (lf 7047258153) (lf 7047258153))) (node (node (lf 1433739) (lf 85771235573788) (lf 6272640670563140157472) (lf 1433739)) (node (lf 11879702699) (lf 864785690750451752) (lf 11879702699) (lf 11879702699)) (node (lf 14698602707) (lf 8265006136212335362102) (lf 14698602707) (lf 14698602707)) (node (lf 62129856716849) (lf 675614716265152520) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10134659209) (lf 125351036878859) (lf 882806693175001126) (lf 10134659209)) (node (lf 9076653869361651826838) (lf 1117009263874179112) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272279) (lf 1026938369496236090) (lf 15101272279) (lf 15101272279)) (node (lf 140204243271870) (lf 101164197412872) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12819112095) (lf 1008918475777507404) (lf 1071965575314260038) (lf 12819112095)) (node (lf 14161600707) (lf 9150503889449974857772) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401054597152) (lf 9150611986836148224064) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260715) (lf 828752500785184780) (lf 3260715) (lf 3260715)))) (node (node (node (lf 188423) (lf 3359083) (lf 8191102048734865047574) (lf 188423)) (node (lf 8486322024707295297670) (lf 963856087936040988) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 1117009263874179124) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411962027) (lf 9372063002007264231514) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5435957257) (lf 100064886702120) (lf 999887085186564128) (lf 5435957257)) (node (lf 62126769446957) (lf 117653515960360) (lf 62126769446957) (lf 62126769446957)) (node (lf 972894631594852500) (lf 9371909859828724056118) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023635) (lf 6125039683181291503624) (lf 2023635) (lf 2023635))) (node (node (lf 14563942537) (lf 100064886734902) (lf 91266445082662) (lf 14563942537)) (node (lf 532525) (lf 1117018059967332392) (lf 532525) (lf 532525)) (node (lf 122060489244874) (lf 1080987063388209210) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211529) (lf 7969885227341442498568) (lf 3211529) (lf 3211529))) (node (node (lf 87046201075363972919820304) (lf 1008923973604081750) (lf 8191264200311683235902) (lf 87046201075363972919820304)) (node (lf 125908377247941) (lf 8412724198492798189612) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 9150593979034708475980) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 792710507210866700) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1155211) (lf 3391859) (lf 999881587628425238) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 954848888547131420) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 1026943867054456884) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574827) (lf 9371999957110039068772) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013707411) (lf 128652189450280) (lf 792723699739787300) (lf 12013707411)) (node (lf 1080961229026328720) (lf 117653516009512) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610110881943) (lf 9372062982216054931510) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 8191093033839028895752) (lf 7986667575) (lf 7986667575))) (node (node (lf 120407060603027) (lf 1116992772475125814) (lf 891806190077001770) (lf 120407060603027)) (node (lf 106115691372703) (lf 1053936877918650412) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825364418639) (lf 1144050653250650170) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195157) (lf 5534689831825006821388) (lf 3195157) (lf 3195157))) (node (node (lf 123708011454609) (lf 1080987064931844192) (lf 8781623064364780814404) (lf 123708011454609)) (node (lf 98531217821735768159698950) (lf 981884780365135924) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808136231) (lf 9150566961834990714964) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490121) (lf 1071933684510752780) (lf 3490121) (lf 3490121)))))))
set_option maxRecDepth 524288 in
private def p29002 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48e297ec28b04654b9e06e92fc8f971c1439047bb8f961eea2bec1b10afa4c8c0ec457d8362018419093388af315e497f812f0afa1e3c3f4837a8af315ec2bc934b06f51036035840ca58716ac2d684bf0ac91fa641f87e88f5f0ae403081b125ce1ebc96147b3a6861eca9bec2b903620d44961837b0f5f1ebc44387e4a0cb450c190906490171fac405537b8ece1e4e44b8792a6f303dc09453778326076a9bac22b24a506f60de80cea60f4c1c13f477780ca012403940b18eee02c29a4c06126914bbe9778090a6e729c41b88a7a8f0721ac3c1537183de0eaa9b7c39703b14db63ca87eea6d74c8c0f04e1d9cb239142b88e1c849f093c058536985664b0a9b3c7ef10072264401536581060afc0674453810a114a9b1c2f7019d4b8e05892e30255115e0428456a6c301a416080cea6bf07f41d4422f845e0d74173535d8642002a9adc31d07254d660198090a6af4bbc046477b8ef602c29aac72d06f54d4e02e812aa6a3193c224534f86d607623b8c77101614b16962824ca6974d2c058487f913621fc36d534d80ba098c01b806ea5cf0d441bb52cf872e0baa3e7c3950605002e02e87cf107e1ecc125800b00064b3a3e7c05d0eca1e3c973424f8f9e093a9a5c7770fcf21ac3f3530f85864c3a9a4c0fb035e01ec1a8832102ee4ce49a3c78b0f2d4b6600780b125b21d223e0c83f0f811fde3f587f6a68b1fa49a1c83f0f354bbe97780b0a683083c11947738ee602c296dc35101624b6c0bb533f841a4b8299ec3571ad14cee3b0876aa67303ec094427b86a209ea99bc4b10ad6155299ac56b1cc94ae603492b8a66712b4267533180f609ea997c35d06aa307a6bacc9d06ae35d2996c3571af14c9e9938c1ea6570d6460f532986ae2e82993c3551869343e1ab835d1a1d1f8644d87e0a64b017406d81a903b204a4991c78b0f411dbe3e0883f0edd4c86075829f05f52a2e1ab8a8a8ea71d4c40e531f8582095a3dbc8790f6d4c760fe85ca8eaf1d5c41352b985824ae298dc1f10b954c6637687189067226c41953178f161ef2446c88f11191de63bc80b09043226c410531596120d5c574531383ee0ea2988c6f70ae21cca987c1c507254c363119252913b227c44e92a8a5db039c976530b86ae2902984c35b174d4c1e05892d90f751ee644b87b8a60b0d5c5c25303910e1eba980c7a10ec3221c3b052fd80c2099c97e52ff80be02c4971812ea5fb00d4037476991321da297dd2bf05d14b2636d92c910994bae03d806104124bac13e92f98f5a4bde44c87ba8f9f1f3c3d752f583ee0eaa979c06125d54bc60d3818d0162023c977c771112e1d9a976c07f008a027a3a9c0b10ea61dea3bac77501611fc644387f0a5d7082412652e9876213bc1ff52e780de000409447cb91321f2a972d2e301611d3e3a780b08f17221c3c552e38f161f3e44387748e9f1d3c3bb47518ea21f3a3c3c8970f0d4b86166879980d20cac12b478d90d61e623a7c74f0f1a04a296fc1af02511eae44b87aa8f2b22643ca52dd81624b6e3ca92d991321dca96bc39f071d4b563ce81daa5a7038495ec1d901624af43ce418581020612968c78d10d61ec2967c12900de1e1c44b875ca59b1e7c3bfc8990efd4b2e1958392a593227c43e423d810608f2931c08524c54b1e3a887b290c3226c43052c58f6602c43a88778847b0b241424235846a005c11e41878102061a961c2090495061e0818186a5830b9c95fc0b10f924af644b8770a57702dc05c8392a573083412b4877914a1b143aac75510ed4ade3768731248f491c38b52b581de0bfa959c081030d492e24885ae871b1bb4925438b871a03241c552b18d361cfa957c713068604dc188833a8fbf14d4251864125011d663ac87dea55b085c10c86e88eaf1d5c44952aba5361d6e3ad889ca5531bb439952a791161f4644d87d08eb71d6c444871aa54b1bec1fe84f4a5472e741ab8b7aa5431bb438d529f842200ba94ec5bd0956211c41184d0a5371be439947d9913e1f6294cc11f03394a5e2588554a52b12dc29d9293823e1372948c35d16f54a3e25684d0a51b1c14945c5410e41220644086da9047223c41152898e021cfa943c81f1063227c4184829913e20a2178c2f905e2033a2f1c0290056178a942c1f3012e067a941c2c905010a0e163828290e31cbc361889d113e21c2940c71724ff16ec93ec88d111e211a93dc52524f312ac2675277802a00ac1f352758a1e141c086451d877a1472939c08509160ef422b5271a4e23db420c8f5ea4e349b47b8841d1eb949be17487ab112e1f22936c42f082e3d8a935c06b080e1c3c20252698fe6499e435878c84270304063802e8423084410986e8a4cb01ac2458404a4c7123422b52618e021c142d2525f8dba1b8c28c47278e061c9a92ec477094d20e644b8838a4b71c0439252598192080292bc06501de01ca2d4c2c50d691476042848b089d145e28e86df0a2d16962d480cb0b49495610a8280a4a71c642f592519116213e44d884ea49f1b9c36f81c3038a0cea926c43f0ab1492e38c92498e62491e4449245913e2272921c10b0305490637186df0c36185416782569beb37d470285271c5137d629585311be948fe323923d8a6a1c7291dc6f30e3548e610a82c704bd48de2b592358962154a919c52d0a6a367a918c49f0946377a917c3fd086d) (ReplayFast.packedGroup 6 0x20841d3884503a216f2a18c5cf0bd550be255852309a150b63428730a2d309143429168a83f12aca0f5427909e17aa6b9c7070e0a1c0438194271ae550ae2918571262216f4a14c849114d509e1ab835b06aa043c6198c9b18d2299c602834903de047c1ba83a70756316416184ab072607349e18c81283f148c98884d11046228a9e1c5490b8935ce3818c1d06ca0d745448d0d0692507c38187051a821c046b9810f0dd607bc08f83a71a620da425584d1103e49149e18732a83f1c0c290941f183a356c1b2835d15123434a12c1ef0b95508e3838701183a0d941b1835d15122e7c686942183de0d241d383ab05860bcc1c981c50392066c0b2809900e54f0e3828d410e0235cc36f85690af615c46a78d5b0ac24f0c2e3541fa84235c4298852b1a62350494a941ea84314843828d410a4634c4a10811f283d508636f84dca83f30741b28a88a83b1c1c391541b897e1582a0cc67f0e61505e25c84daa82b0d243925413877a101a1f7c5e9101e218a1f2c3e500320fbaa08c05108da0edc1f3540f8ada16f2a06c4b909b9502e410884f0bd21b54267540989562084267540789721382a02c1370e26147aa01c7130675500625b84dea7ff12dc26e480d90be20329fec8210ae24fee42285baa7f30b241c753f791161c6a9fac4b90abd4d8e1779362a7e71a8406741e983ea07a406746598cb21ac24cac15b033925164a2835713294fc64088836a7df01f403d93e6a7db223443153eb894211929f4c88d0e354f9e2e886568ab312b42ac53e580fa120c3b853e3802a08ca9f0c3b508094f7e0ec939f01194f7602880a0a7b70d441bd50a980a608e2827d04f20db06bc836504fa7b6413c0db90a8a7b706d40d881b920a141b60d981b120d949a602f84ef110649a409753d98072017c06a8fbb11024f5e3c387669f7706440464ee5855e0e5c1bb4e999d323b940698fba9d33036c06a8e98a7ab011405053d3897e157a9e8c1c3020606029e7c5dd0d654f36385873ea7970b0c33782fea79302349cf81daa78f06d41908128a78b12fc2c3855ea78703f40dd819503014f061da850f27294efe0c081850216157a3f1c2b304120d4419087e2a77b182430686e8a7770b0c18053b98e1a1cf2983c5910b850f061e083bf0dd14b6e03d82b525b5469603d82b506a24c1a832d06523494ede42888350aa54c5e98b827e8fc71f8c13f53b58d3e1cf29d9c2c301e20e7c17d53b1895a154a9d7c49108193fe623e8ff8a75b1c2c2c88740a7570e6c18153a987360e2296ac78725a94e9e0e482c307360cb41c441bd80ce06f29d2c351036205da9d1c67106054e860ed808f273f1da43cf539d822a4e6e3c0876aa733177430d53978efe045a980d30103b54e56248840487770a441dd539388c2023a9c8c03300dd4e3e0168238a71b16e40ed52d182564b44128400f8256499c007538b876a0f9a9c4c02d07d149be15685fb0d7a49bc126538782561e1c3be53858ee24b529c1c2d10d694e062668116a68f04ac9a38178a6b34d641c4537f863a0e229bec4e50bee10329bcc21104754da624983b5080d1f8e3f187bca6b30b4439e53538e161cf29a8c73b05a20e42978c82f0db54bbe4188552a5d703ec0d3876b0eda1e2c3d1812903b20c741ca83888edf0ed41f543bb8076081c046876f04f90ee61dd83b90dd14ba602782a508e2028a967c70b0b221cf2962c8490b7549b625683cf099d1f8e9819342867f4bdc3f14337866e1b8419f489f8f7e1f9c1bb4579837215e244dc07725dd226603092c4849f0184127489781aa4bc2447c06126f909ee03d827a910f0abc967488580fa4d42441c48125d122060d4937890f306a49a9486f80ee4d62436c2b325d521ae218926c80df0174037417780f205da125c0610495024603b809084fb01ec13e417980f205e20bdc07902f5023603b808c888b01f422243ff80c60ffa128c06104a10936030824c825f017c097412b80be04aa096c05f025904a602f8128888701f4221444780fa111a047c077011d216e250846284ff01ec13f444980fa1122428c88f1101212e447885a905b223c41647fb911e1fea3eec88f0fb9203e44788509003226c407474b910e1d2a3c0c8870f011dc644b87708e8f225c3a347ed912e20023ebc7ed0fad1f1e3f687c69093212c424482f909620ba413c84b104d204e42588128fff212c3ff486590f2219242ec87910b9204643c88108ffb21e43fe485390f2214a3a6c89f0e99217e44f885e90af227c42b47eb8fd621ba420c7eb108120763f5881c907f20fc43647a9907e1ea241ec86b10791e8e43587a28e9322643a447a791321e9a36dc8850db521f644186da8e9b21f436d400f8e9a003a3a5c74b001d1d263a4800e8e8f1d1c007534b86a206c415a8376a68701849b452df81f6017c96f531f80d24c7a141c08305054a0e0419282889f021422740a380fe028a12bc06904ad1146042845088ab021422a425f80d2097a12dc06904b50966034825884bb01a412e428981060a22140c08305010a160418284a4ab020c92a428781060a1a203c06b080d04ee033813a814301fc050409f80fe027a052c07f014901ce0328072a487020492141838102060a0c0c081030110260358408881701ac205440580d6101299cc7030e4149961de9264a647012492b523980d2)) (q (ReplayFast.packedGroup 6 0x1f2e29c87caa91302140409488a91b520c4d0548b887e195aa44c4b90ac9421603f808301020a9c1d0819ea10318e4485502f80fe0204840900b03223eaa3acc013004a08e2192c3250eb21c6280bc63d0c6a241a806c07f01023ede806902f202e063c7db500da01a4212a42c3250eb31d6444a5323a6460eaaa3fc5910b8922e6a42947f06b60d5c45c492786ae249aa43c1ef074d521603f8081033e04f40d0548386ae255aa3fd0a5117e51fc09e948180fe02040cf547fa14a22fc03f8081033607bc4c1835d125951f63828724a8f704444965479817e02cc17f54778e0a150439250a586ca24b2806d00d03223eba817c18b031a3e3a7dec18f1f793f8e81790a5031e3f8aa3ac2c7042a0962a39c0510145087659b83d11641086e10d821d0dd151c603d82ab0ef151be1068258a6cf11fc1d883ff26ce1122a36c061040a1d1aa35c0fb0f7551a6a0d8456a8cf01f424087709edf16d42dc8f6e9fd3116c2308fe8a8cb03ac14c80a2a8c706fc067546181e2517e0e080ce852f124c205420f857e0a5c1078280a8bb06fc161839f0711516e7f280392061227644e8888a8b318d42f79457a4a21c62a26c067289951562e885eca8a71b14a28c7551121513e3318669089d51360358516a897124c39e4ff981d23e5a7facff91ffe120c7fa4ff988ee3fe2a24c61104bd51160d780fb02ed4e060209380a87b020c16480cea87749cc334851ca8670b3412b542d8cea028aa15c0f701f63e02a10c10925654b8e3a4875e8f77017c97142e785560b9c3dd9330a83f033405d82592827005c039530f8d7e0baa972c1c3020604ea955c4fd1afb12442054d738916504a096c1a925ca04b26a2c5bb108a211c410888d09aa134420986d10e2d0c1615180eb01450bf618280b905f922961ba92aa914302740d1487790ee2284576863919212286321863515c921de6518aeb0c7a323a2d4c7010e0e21dc2d4835506b60d5c1ac8d45114a2284a168a6328422de2450c35906ae0d6c1aa87070e0a1c0c37586df186630ac52c8bf716de30bc1ba830d0a9207c42e284dd0ad230a4335929b095630d445085d510fd2296380870710ee16a41aa835b06ae0d646a287050e061bac36f88a5186630ac5b785710ce219dc33a8c37184e35f461848a586b20d5c1ad8349114a35cc51f48a586920d541ad835706b23514a108a6714be29542b8837526222294453875510924c3c1d581d1285616f452e852109b94c3e16982f514d64c3c51b4d4598762e14a108a6e8b5321dc38387011a8a50cc1b28363283e16a45489421174d50ce380870710ee3514a168c250b523062a16c3490a9207f40b483a707560724a11c2c30725507e6a288770e0e1c041b2941f284250f4542541f86c60d94a208a4122d31524a1245a99a8a0d2443b87070e0245a41b283630b5235cc52045a9a2d20d946a283490e0621dca1187070e0a1c04a108a810ae216a41d583a503a20da4a15942c8b5329c417a82ed151a28e412e8685048a45248a684950b514c3e342862d0d8945a643b8705182a15c46a283490e06508c38387010dd6507c5b6836714ae35ce0f783a707564c3c0ce4d458e0621dca1187050e021bac6a28d7306be0d745b68c1522d230642b8941f8ce219dc33a8c21182235f460d51699ae60d741b0943714ad35ce38088771a8a303c8b48d731a1145a61b18b910e0a341438194230dd615c433886770cea34446808d0b1afb1884a0f4d73a876303a43bc7050e021bac0878d7322d221dc6a28d7d28660d941ae8a7b1a0a344408f86851a065124a228d08a89350bc2b8881f288f49143975445a2d221dca19835d28770d94a1b8a7aa86735f4380916910ee35146b9810f0e0e1c143758c1517ea308460783710d0a0d7c1b0873116da295c450811f1042304c25584d30cee19d460883d7183535f68b488771afa303c1af867116d935f68b4887706c60d743388b909a8b34541ae8c2490ef45a46b9810f0e0e1c1438087030dd60d24a1d81ef023e0e9c1d5836905a60b0c1c980cb039a4f0c205887705ea35146be94412866510e6128363174d510660c943f86c62e6a6becb9706c630526a2cc1306c62e5243bcd7d1a8a18ac43b4d7d9a92358c6be84a30c560ff490548779a8a1a1443b4d459a8a34d4a198d5ea8770d248b4810f0e0a1c04a1d836515022a44a1e8a85286650b6a168a7ea87b0d249c1543b869245a408787050e02309460a9439182650cc9c18c18a8730d24a16541f8d0a507a8b4d439069245a4a16c5470e51507e2508870a2d350e41a4835706b6043c38387050e0245a45378a5f14aa29741ba941f14c64e0e2a48728a2d335cca1c834906b20d5c08787070e0a1c0437581ef074e0eac1b482c305a60e4c06581cd27864e0c17a943f22d22fec606941f17f945a6380870506ae0d641b49383061a45a29c1cb7916ea2dcca0f8b84a2d30b4c16183690e0e1c1438087030dd60bd49c1825d22d231c4636943d15bd45a6375943f22d250b42ea943aa87f32246428ae3287b1a14316887790ee1cc2a1dd41f0cd632828b4cc6118aa317456e857122d150b6255874d10fe207c450942f191250b4642543986ae0d6c1aa810f0e0e1c143808bf714b230ec6158375023e30a4a0f8c2f286f152498d543594fe0d846815433a83e148c2b8942f06d2) (ReplayFast.packedGroup 6 0x259c4dd835d12b5259ea7089af06ba24e24a1c06b00d225c44b5898112ea1bdc30e85bb0cf6511c42141d38bee535c0e948cd8a82151c290941d140a23344b38974919b0fec502941d0186031c2a085ad0a420314a7188cd072246a44a186fd07fa53924a1c9b506e22872466c0c307f6031c2a085ad29c6151c29087230dd61c0ca6e94e507fa27f44e985bb108a0e9c41081ef285e23340888942a9cb030c06385ad00d227bc4ee89e30b76210c922872f0bfe17e48b354dd86d253941fe89ef29ba2772a72ca1d29ba27f2a71c06b237553763758733a9ba1ccaa70c72f29bb4b14453513784c23cba873c06b00d21a6c30e5027904213524c6c06b00d210841359154915f26341ab89388fbb01a403287dd115e3bee873826b1df522be034806504ca09c478847dd80d201947b8915f04c6448a1fdc7010e4615042a387010a42031405a806b00d201941a4834702b6058447694dd03a6187434d83031e22457c139913683a701a403281d313fa274c4f1897509561bfc2dd8845108e208441684cf09ea104c20a8f1683a701ac034806729be2774457896b135224dc31986fd06124314830915b204e16ec0eb81d301ee0fec42387bb0fba0dbc19154df80d601a431983fd22b5537647694dd254a535e122896792e225aca6b8966a9bb031405a806b00d20194008801f0c3a23dc34d82390606537489190ff04e63beaa6ec26529b7098c7b852a5936a0d744a148f780d601a4a6d48ed80d601a447a88ef11da12ac2dd8845108e2084416927b254a0f5447d88f729b7176430d54d9a14a4fea978c6fb25e24a92a6bc4ab254a16ec4148842a9ab005c12b4ee583563b929bdc0d90366063c2a8939326f65322a69c20529a30aec12654cf8426101aa66c493080d532e2ee866285070b1c10a829b0506199417f54c981f2063c0bc54c78e1a1cfaa62c55b2565530e956825690131114348883f101153062a8817aa6ab06e415e9354a97f06bc07d812ea97b017c0db8778878b0f1437454bb85660942a5cc05507d14d1e0da812e90db06bc07d818b268d0b86073807285b701f4327820905b62264126886d0f6a0b843e1c7eb0d210b6e16d827d0f864bdc3f5877305ca1a4216dc2dd05b63ebe7d78690a96f0d7461054b5833e068c07e92b2924f14dca4f947f027a249aa59c1e90b8d52c6445884f0bd152be34d94ad8e121cf2a55c4b70e261ba2a54c4bb07d1529e3838720a9431b5c18d548387aa4a9e2e885e8a4c31c341c08740a2eb0f4431d85e88da718d436988530bd61b3c36b8719254e0c6a369c7d311220c6c3698718a2131bb438b50a58a5e18dc832c3d528153e8643986ca809b067c0ce804d014528c6409885487df17441f7865290bf1744426885f0ca525fe33e85d50ca525ee2a2940c925b0b4c3624907a25a450c327914c8d8f1b1c05f802504ae230c33887d712fe25ec483892d142d25fe36388c30ce21f5c4bf866b11fa030405f88ff0d6219f48ea497f8d8e230c33887d7018202fc042808312fe45e48e1866b0d62284c32791d492ff1b1c05f88c30ce21f5c060897f0cd61ac24bfc0bf004a095c496897f23a92626407887492ff19f43358978925b09148a546c78d8e230c338892d120e18cc50b492d8d8e191431588fc8d8f1b1c46186710fae22e406080bf017a24b43818709072626247d0897f121628cc31c8375141e199c5188a289f43030405f86350c86237c47c890d0cce0dd447f8a318d6619fc8d64989817e009412b80c1010a020c517897b120e28c4832863d06ea28348ba866714461acc32791ac925b1b1c4618671214a1b1c496864306ae236a496c7d70e46520c363c8c30ce2267c3eb808500fe020c4968989054e0b4c33b866b0cea23844c2899b132618e42e8822b0bd644247df90ef109e117432788730d8d26264af892d0612230c338899f04422384322898913421bcc38c8365111622fc3e88fa1021e0c6a4c4c7d7294e262439151d38a8e1c927d0c07f010207bc0cd48c39186528448a49f9a2f23f94147918e9313030405f87050e061c047d092b124c226244cb89a313f2266c35b868b23a5529e2a487d7017e02f43928701072652960fe83a6a563030405f808501061b743818701116942a638492b09fa30a4c7e849f1845217ba4efc49f0d85276e4ed89df0ada27c2842c0850102158a502c7030e4527e650289f30ae227e2502c56b0af628127f4c02504ad3e8606080bd010a020436f87010b5a159a461c3591185249e25b85910e161462488c1fd0755233e33d87428db71b6c465c827099d22d633186650d691f5e45c8349291a52943eb88b511870d5c48848b5924e2254a5380bf004a095c1cd82d30cea22d484290a9034122d633b866b06b61bcc042807f0102232c45a88c3119e18d4a4a85d11116224442787550bd21b2c2308fe9069a3e82a53c671214b0d5c4a9489580fe020c15386750eb11f5e1a4948d12be529448a87d7214a22fa3ebd493210a263c11081a1021e24b4184831b0fae225491f88e0834301fc04081a0a94b0d64a5054a380fe020408f81a0a92701fc0409492a9430d8c496549f8a6e4ffaa4ec6951f5f20fc3bc4fab86ea0e327d0cfa11f560c847d7549b845252662e885eaa92f0214040858b0ac552563218718a92707dc0cf54918c7217aaa47c43f0aa5))) (q (q (ReplayFast.packedGroup 6 0x12ca26bc61d03a6280446e893913a214cc436815b09ad24e630e88dd023e23241b2893893d70c848ec49d59ebe26a64ea843113512756904843524152376035806511ba3a9c81c89d3886640f24bed0271115237646e841b139114f6382853d0e4125ae31d89fd0d2a27ea4aac7170e9a2222474ceab082e3aa246ec06511d23aa230ec0650b620c7c30e8ea911ba16c430e806b00ca255479a815b1ebd23762d881d30c3a031c061806b00d2019c03285210a6a14bc29489d513ae27ac50c851712d623742d58713281a25f44aa8f0d048a24224aac1d312aa274a505c4131ea5274e30e80651416274c79f4a0b8c3a0c7c032815b1ed9274e032861d063e3cec0348f0703a6008400884130bfa3ccc26c854b07d61a5450c8d4513a527d637186dd0a3527be89b8f168fff1ffc44949e982b63ce244bc079112d278e3d5824c92ab14d429789d7023e25541b288d093ab14d4297852913d6275c38788dc90db01ac904461d8c3a21b418f806b13aa278c21a815b2411278e035920a93ab107c436861d02b6108418f92208c3b0c7c30e89c98842411230ec31f00d640e230cc61d0dba18624e1d02b084240c24dec9bd086a107c8de49bda37210848e749b5930210b420a91bc930346bc21091b4916746dc456c415236121b618f84d70842472226bc06b236d0c7e035806510da0c7c259cf35086646f218fc86d00d6019c18f88b320e50c7e436831f096610cc035903d115a074c252849d10da0c7c4da854b0996058421380c3016a01ac00e8011006a03dc45990d723e206a426b89631fe226040c4818b014242b423689b98abe060a4c0c06900d6456401a80c5022e1e043c187a10ec607649a692e7072a446c990919692c706444b148b3863e22b40e984a3093a21b425989b50a96109c2198431018e030c2d384b909c226041ef88b293030084008898107d126d6219843100d648424d4c43324212606339866d139122ce33789ef145a282c2e894b10e3922b618f886d093a129425984e5086610c4035806900ce004400f915b20ea484481e816101ee436443c878924ce1da43b1934d25ce44748cc823305160a7c4378ff28d2b1c3c47b46938dda1cba259c31f086610c4436806b02b6484218fc86d03a601ac032831f0a4214d429785b90a5227ac4eb8ee302a64ffa18fc4a3093a21b4032806b1ec222b40348f0d00ce3aec24c84a503a6031c061805b00423d7c0ad81611d4e3b8c07b81a9116613942a585a70b5a153425c872b09c226043a787750ee61dec18f832110061fac7a1873b1eca1a4c34a86490baa092497884b30e96110c01c8f5b1d2e11b4228498180d201ac0328f0d05760ae47b2873b1e8522ce032806b00ce3aec0d480f700d23c3406280c30f760aec15c82ad1eca3d0c793873b07360e3a456c8ad0cde22ca436c1d3094626045168419082e1c744458821083612642528065126e3cfc7ba88e302b63abc07b886d00ca1064034841b1e2e238c20b8f751166031c061806b0a7605844f485ad119a0ff40d48a1513521c2430e82b9136921b60328419082e106c7ba840f0932127425181d30a96275427284cf10da12b44fa4981881e106c20c806513023d624dac73b1e95260601080110cde19b41f4486d8832106c03284171eea056c75788e3126e21b40b088cc90db06a42a680f710da04ac76d87890aba200c4c08f6a935f1c2487349a98e5601940348f1700b61d3c3bd83210fd63d2c34a873b1ef926061d8844292eb06bca35496b8e1623724b1c08f2736045a4b0c9671e6923b603580651e6a106479f48e980d6019475784191d4d238e035806700ca3b1420c8eba919b01ac0328eeb08323b8a0e9c98111da074c49b88cd12ea278c2a0834711d226bc4b088e31352128c4dc90e7143a26d2474c1d3126e23b42a08975068e151c4f188cd1302031405a8021002223a44e888f513ba253c47b90e707d627ec18189ff0c7e0f541719192929f23d44fe896b29bd23a6251849d129e26f44b189c911d2439c4e18a1d848a537a4a7c4a306ba19bc4a749ef8cde19a451049e391da074c49b80c7018615042d649bb8e021c8a4c0c34912eb074c39188cd126d25c617a83aa92cf106c21391ae92871c1c1a28722926f01ac0328937242a10cc7b04937883610647bc48ed926e23b40e9806b00ca3dcc20d920e91db074c035806510d51c9618488ec83a7074c3928937919a1c8247dc26104c63cb2476c5cf28621bf496448dd80d6019c25b851a919b031c061870511991c96392834903a623ec034916300ce41ec47689370e4a0314061834712862374190896723c9250e135922a91f7074c476894300ce01ac839806920be24dc83f85fd04d64ce447d496b92e227f412288f492871c941a4806900d623b4275915903a624dc39280c501860d1c4a188dd0642476c4b3c39112b71c04390494380d201ac8ac826b242924de035806700ca3dcc76184eb1ec123b6392834911d923be30d93cf0c3923b603381d300d6145c4d4835d126d1c960e988ed00ce01ac28b8069239a46ec834914909d61c94381870713c625ac12288ee91db031c061872528fa233638085ac87f7199c22841d387f6148403580690a8e150446683490e3e0d1c0ad816111da074c4a192a50c3a256c33d89ef13ba1be4a70495b8dfe01ac034861d0cf6) (ReplayFast.packedGroup 6 0xfc464829d084e10cc10789cf0eae03dc2be8395021e031405a806b004200448f983e711420bea3abc06b00ce41d22bec06b264a0c848ee429d841e232401f84b300d601a403391b722aa41c407b829d072a0e6c4f59324853b043c033806b20e203dc06d8035018a02d4010801105f62284905842d131a47b403783e70ebe132c9cb420f919200fc25980db021e01ac034806700ca22a40b28167136a1d5c8aa90712156083c1ca839b0afa4762107c06700d641c40349155006a0314061805b041e1d742b7878705720a74440420f80ce01ac838806922aa036c06280c3016a4d3488c82fb053e083c1458fef22fe02349a492eb23b11d5e290803f084e10cc3c785450a7e152446288c711a212ac37887570e2d273e035806922b526d600e80c3030115be0d480f701b600d402d875d0ebe1d8c3c387710efe1e8c43c811703b6139426585b10ade074c2a548c98966030c035801d0312062c4648181215523262598189007e10cc0c8806b1fe602d400889ce8f1f0c7c46444f18966043c033806502c90a769bf91d8807f01ac03284b31e6a13c401f8ee3053a3d742d8806500d6019c75d81a901ee04ac3c587a1016a004407181db031206444e78e96853b019403580671d7612cc79a84f1007e3b8c0d480f702561e2c3d08f5d01c60c7c0ed818903220a7474b431f8b6e0c7a14ec0e300ca01ac0338ebb035203dc095878f0ea2499c0348f0d016a016c008809f136a3c7c14e82990946126c79388b1055a02c24dac0e300ca01ac0338ebb035203dc095878b0f4201a478680c3003a01ec15987bb0932076c0c0818b1da50a7605a8011013e0a2c034806b00ca3c3414e82991dee3c9c13082ad01c20ba24b1c19112c50a7605a8011053a027a4b1c0d5011d00fe0358065007e05847af403f807e132c0358065099a1a547a7403f80ca01ac0338521021e030c00e8963136a3a5c01f8ed30306065c0b3403f80ca01ac0878963136a3a5c05a8011007e273e48480a0807f019403580671d7603dc0d7812b0f121dfc4da8e970312045c020803f1e9e3bdc05a92e8936b019403580671d7603dc4da8ed3035e4e1c4a749b58186007495949638a4201ac033940d139e145c2b4858703a6274429a89d689e301940358f5d09e221ac7af494f8072063c08b48f58f021e5a278c4f10a8a152447a48f780824dea47ac8f711e9242633b809e91ef19bc47b490383224e8247bc02100220f9c75148f580d601947b188f50c8e190448148f580d601947b18a2d0c8a24223ffc0390e3f03544b144f180ca01ac79a80671d7623a47af81611dc600840088f5d136a16dc278871f0a8e0d1c75183eb11ee253a278c06500d63d7479a80671d7623a47af81611dc626d42db84f114021ffc1e38ea28fff1ffc32388f4936b01ac03280671d7623a47af84e50966043c06380c31ec2074c18f85ad0b4e152c50084b90de213841e389b513fe1ffc31789af13f926d632087ff8e2e1ffc21c48e989d214a429681d3140112ce0358065096623a44da89d5142a056c7534a1580ca35140328413142927564da88e900d601944ea4ea380d601947518f4f1eba10947b14ea394163d642078f709a8b056c75249d593aa3cd2505c419141528560ad8eae9393514436149c3a60201ba4daca15085a27244da89c300d640f24dac8e900d626d250ec293012128564e488e9096601ac8d7815b2069274e448871c9083160442087909393108420a88e9096601ac4da815b206d23a647484b302b628544e989c900ca3aa250ac9d300ca106c20c8eae8ea71d4c25349d380d6285481c806b00ca274c7534a1591d2270e0ad84b293031ffc21b48e9896601ac032869509b2270c75148dd8de21c6a3abc757099d12ce259856900d626044748a1502a621b446e4a1582a617224f4c06b135126f63ae806e91d301ac47489bd207610c481c49bd883e106c82048e980d601944748ea6930301ac4de898090db01ac032896b24e221b420b8f7092d7107c4b548dd935215a4a26806b00ce01947718f5f1ede3aec27489dc90db01ac03292711ee912ce50a8a1d11ba12cc43689e89443082444c49e9883e106c4f491c4943b2374259886d142a01ac50e843113d246da50ec06b13d246e250cc2b325e5285643684b311ba27a44c049fb913a4c624f4c1530b95260603580651e6a3cec20b8f3892730e247a148b383520782436c8dd096622cc43680651272103c0ad85450d2a3cca49cc8b300ca27a446e486d916621b446e48b391ba24e421383c700d622ca49cc4b311ba01ac0ad854513021a5601080110c3b0fac26bc67307cd12ce30e81d3140212cc49c852109ae27f41fe862f0dde277438b888b104227ec20a85210a761a524fdc61d09ae27f40e98a010c5e24e446e806502b63cfa34ac4d513a1135e49c84b30c3a237434a81d300ca135c0ad89d59e7e104c79944d7940201940ad84d91e7e135c2a5469583a601ac010801102b626d426c854b0d2a0faa4bec263221522ce0ad88b2927324e4259861d03a6280403289d10a6627544be8f5508263dd24bec61d03a628044e8853300ca275403583c724e225f438e49d58c3a074c50089d10a6612cc4b5c41b08424882436c06b00ca056c79a44d78c5e25aa259c61d11ba135c49c81d3140201ac03289d10a662754035806502b6)) (q (ReplayFast.packedGroup 6 0xd5c409866b1331204e1ab836312251f1e1ab83630f8e19d448947c786ae1f1c03e807700f621a432b88671026127c23248cd83ee171a434c5d113211f1e3e386750ce623323e3c7c7138219dc1b189188f8f1f1c43488d10cde0d8c49148d190d223361b1891690d319c433b89ca8f8f0d8c3e3866b0cee271c9f785d110c6203c3e288ea8f8f245c334891f27de1744431880f11aa1f161159490852b1f1c4a8829510d201f403b86750cd619dc3e24869921e0b7446c47c780fa01dc332866f0cda1f164a58935127e4fbc433881307a2119a14ac07700f61f144a886710cca19b4487894b127e4fbc43487c7052a08a446c47c591b223344a5866b0cce19a4468890f127e24d43e282290c72203c471c3d10bdd23364718863101e2364466890f0cea19dc49f89350ba218e4474c3d10bd1238e9f7893f0cea233448748d180ee01ec3358667121e24fc1148294919b0d6449548c98702531a463c627045250c2462c2c104b922c60148015047121ae106825a8fef4fb438d47dd8d96514438e47a9892a073439d85aa8f230824a5d478f8e1612fc2cd85148f0b50d41aa835b15291e0e41084d08ebf470c8ea864f22f11d761b2836717051d6e3c18fbd21111d5e31b857c8e3f106c2b746958d2a49c2357c0ef06051ab634a8f7110d63dd234ac96b135115f6322864116bd12ce283924a87f7042ca62431f81ce4f52123c4b90ac108c62f0802e83a73244063c3571ad5030e37692470e5d02d61c793b9071102be05780b5147e08ac52540b5844e08a453240af946a28f41168a3681574e8c17d40a18d5a0334357409f8532014404f40678dde173ca58871880b717fca68403f832215f2008c0670022019401f88e31d7d00fe01f801100ce106c210907880431d6c397401f8072240a008c75d0f0a0fec3c2875d002214ec34a401180421e143ae875702c2007c259803f046223340084021896600fc3ab8785003e1d741188011018e030c18f89dd07fa13bc4fe8021093e27fc49b89af0b59008601f84b30eae1e1400f875d0462004420c831f116203dc02d80a10fba0082050c4b3007e1d5c3c2801f0eba08c4008831f137e038c0d4847902c2043c0c9878f03b622843d280ab103a1ae4253402181c606a43d481e106c2076a008c16100ca008400880a107d202bc2388e9a815f004401083e908b20fac26580f700d2019401c80af0e3e3b7a057c01100420fa422c806500b602bc77340a182c203dc034806500b6008400880b500ee00e47b38f111dce11fc1d881a903220354057845907ce132c2a28547022e02843be87870e8e091c44040af807201dc07b81a901aa02bc4b140b582c203dc03480651ece3c447738e9b08fe0ec40d480b51e56074c09587910fee0ffc2fe8f7083a7004427284ef07f6074c2a583df060902d60328f6708fe01f40348f1101ee0ab443c84e509de02d41fdc5450d2902d605a801103a6152c1ef942c846300443ae802104620fa406383fa846311ac3ae40af8ed61da43c5875f025602bc1fa8230915715740c148a98a3e152a43cc1a901c21eea3eec06900ca3cbc1568f168ebf1e243af87728f574cc43e09470814303dc3dd877109ca1df405047a98f421e743c587710ebf0fe4095475d803e3a8a3a4c03907ef0644062c0d527bd02ae06280b505fd02864558116803f00fc210841b09661e143ab816100d21ea41fb801f22be02ac06d84210836105401a80f700b647e43ee912300de08143ae875f01421e1c236887924360fd403e87488157105420d8421016a4ba48fc401f883610840558ffd0842106c034915f032201dc06d803500b6004400f88a900de1eac3c4876925fa02323d5c1a901b600d407b888110f2090c12083f507f24b62055c0db0842106c01a80f700d2016c3d5915f0156448a3d5c0db0836031c06180691f9e3f0c131934d0eba1e1c3d5820f10f24f1c7fd84e507fa3fac2d694d30e763ffa455c4cb0a9522a60c881a901b600d43af87630ed21e8c046835f03b102ae03b80aa87ef106c21090da81570814055934d07ea4b8a055c20504c601dc069934d0eba1e1c3d5946d02560fdc055824c90db10548fc47a98a8a108420d84150d2a47e23c2c86d007d1e0e0c8818b1f651d5e032875711da3ce2118c03900ee03dc0d4896301aa1dac3b3878b0e961dc41238128814302d4010801107d2028c05085e505161e143d482308eaf00fc210829d88364722107c1b709de04aa01fc03f00d6083c8de8433236d083e10789e9007d028605a8021002202841f381890539083e0b0820e8afb0a4c046456f8ade109c216920a8adf47b421991f289e3132c1f3420f807e083c03590d500d610cc86c420f807e01ac03388c9041e13c40d49071086641d2278c03f0966036c01a806b00d2019c278915520e2465407b92e704ce0ab43ae89c30f0e16c443c88e9241222ac2b744f1807e12cc06d806b00d210cc18f81db0f421d8427892e722b513c60359198853b132c08b420f89e20a7418f803f0866109c10788c90966036c01a810f018a02d4035802100221d5c07b81a90afa0e6c0ed87a105f61e04450811709960f9c8f9431f8b620c7a2bec20f007e0a7421989cf09661d5c07b88c901b600d408780c500d615f41ca88a90996045c0d1877d0f064c843c38763278e4d3488748a98966) (ReplayFast.packedGroup 6 0x49eaa60c4bf270d52ee33d873ca963081c3a587bd266117d62ec85f4a92312b421f852f079e127426784631022209293fd27f0e354fc69f88462a90712b4926547d8942512633f86c2a497005c01683e6a48f492c9235159a2b25122971d2e318bd382629a8e08a8d70b749c94cf18a5e33c2a2bc67f0719513618486f3064551265b9835f1851511ea168c870a5e317aa16c5350a663152666c53319994fee17081649be337c4297853527f5381e91090dd0b6e48aa6f8cdf10a6650b26f8cdf10a5a381aa1ac4050c3150b62928e2aa7f714a46fb53f78a8e256a820d3370ad641028ecd1d916e14fb637986f117f94fa65ba835f18554e8621f93a09393127c4e451e597020d7c61b51e3837e06728f0c2bf01d60bfa866d0cd23c616e486850cd8b6a16cc86650cfa19e47842db91e4a7bf07b40d180e702cd4f6e06680bb05fd4f5600b80a2a79f125439f53c9822e4b340ed53c78cfe1a4a9e1c36317e14ee61a48728a743127490c539b83e60ea29cbc11f250d2f761b18bdca727514c98c53878c36185c9bfc4930809446e1b1835d175d435e29190d697b70d8c5ed4fbb896e3eea534c4f5105a20d2526ca4d223629a2838c56d20e14dee1b89310a6eb08b41158ac89f7714e47dd53518baa39ea923d24718714d36116822b15a54d262bd856d1c554c961b38a6ea64312742dd4ac7845a2b1a987c42f085210748f6530d8af63892980c52d1c494bf61148aeea5e7494438b52f187a24a92975c22716ad4ba625c92e780ae014c27052e386c62f2a96dc0ab0d994ade93f9108a54b515c953529d87aa232ea4188559196215288cc4ad148712ac71043c594860f1255fc22d04562afa1e2d1190789290e1ae83651485292e1b28a4a949b0d8c1b28a4c97d30d8c5f4528783de068a925c35d249549f60f885c6a437486c6175271861221fc9fb526f86c62f62934c3d7281549561149252a4970d8c5da524786be2e0a90dc35f16f1485690a835d06c62eda90acb8506be30ea8f8c35d1b4929765b9836714b9407680e8854a3bb08ac56a51db802e4c7a8ecc35f184d474e2b8872ea39b0d9c53246078c0e091457451bb90ae22228dcc5cf0dde4c328d7c3090dfa1d328d4c24521d946963778c04a33314c4640519797de0d8c64f519586c62ec28c6c713026e14628bfc63b2905458e380873c94870d8c52143c5947e0d7c52c43c387860f128adc5270a62389288cc3612231291e1b18a46a2b30d741b18baa978f0d8c5e34a4b86c6292a89bc48f019d446e1b38b7ea2330d9c5b7510f86ba298a87ec365185d407641384d4950b502c5425011a02240740c68f9ea1cf296c1b08c26a1b30d945544a3b845628ea86bc571253943561eb9278a18f0ef42458450917b0d941ab88bca15b1c2c37450ab86ca0d5c54750898e1e187a83dc0cb072141d62de927d0e2d41ce2b587dea0e315c470c50698dda4fa282fc3571a5934461ab8d10a08b07dca5a504190664fea81ec521282940ee60c8355185d40e61ab8d36a06f0d5c6844d1386ae344a68ac3571a2940d61ae902b86ae341a6abc3571aad409e60b835518593ffe1ab8d509ffb07bc1d44dbf86ba36fa7f9c4a30c8a1b0a7f8c30906353fbe1ae8d949fd70d746d647318df20dc439841e583ca033a7e7c6cf0e2d3f0e1ad8a609f7b1c3c28a4fbb8e0a14527d9c7090bb2187a7bec82710a93dbe384861e8fef1bbc3fb897e981b30344514f6b8c821c5a7b3c6350d893d2e445871c9e772184797c8730d853cb637a86850e5d2ade1b28ab6943b17443e249d193a22872795d18b218e16dc8c64f1783d60e9a77cc67f0d1639a2356c4c30dd11a5634a86ac8ab312b42ac9287099d3b9ea05888a95370d9454d4ee38af646a276dc5d11d8b18f49ba4eaf803208e2755c53109a91b4e11586d29d533aa41ab835d1a053aa6609835518513a9e2df927d0e393a961aa8c249d47227438d460187fa180232bc85110c6195a4ebc3d524f526fe4eb89be9d3719fc95b4d458ba221fa606c88d26312a7e0fe85c6952b06ec067412d80be04b2545c343066d2a16445910894ff1bb49294a7b91161c5a4e3c9d5138d28f61ad8a58945b30c41b08a64943b29a41b08c34942b01cc0b24a0b842a0b1c1444a0186ae351a4ffcc2106b629aa4fec7010e8127ae4f5836506ae2a124f5cc1906b6298a4eec9dd13d30d5c1b28a7e93bb29741ad8c1293af0d9454549d586ba0d941ab8a7a93a30d741b28a9e939f1bb43798c0c9397306c1ad8a64938f27044d749c38a62148c63749c186c20d5452b49bf983e26d61ad8a68935f29641ad8c0e9353036c4e1480989062022452c6f91149267606a93c8933306c496d499183624692033c62300cd00fe070803e803f035400f498d81ca4c3a4b5c1b724d1258e15a93da92a309a4937494f81f2253a49bc03b143924d62108a0a924706cca60491f83e24f0a48cc0d92725245e01c8fba84f70ad413d488781c2221a441c063110522ae0e388aa813f03ac04f49138072258a487c34923a5240e167944891db0dc494d48d9839a4d42440c05f110121be069886e87f7071c1fd42e1808a0b82409c34928ed1f1e1639254852b0a543e388130ce20d5c4ce48d591aa3be413390fc91ab09841318f2891a3124427e93e090d3047c2704867894216ea3e3c2950f8e)))) (q (q (q (ReplayFast.packedGroup 6 0x149ca0455b58bfe17ec8de55b3909e20842f7831909a556c60dd8180a5af06fc96b55af810601fc15388d6ab5b06dc2749580ab5703e40d381789103244c9eb8880a9ef128ca7b55a98fe6499c09555a7861a0c8aad2c4ab09e9455e2a59156925b1d544965451a8a21c62a04d2a12812222a1a0c71119e21b941a0546b8c8651aaab3c6112acd00fe01c803e931b0ac44c649638362258a4e0c35d138124de06b8936922f035448b457980be15e23a7c05f0e9d568e0d495808ec71ec43b1806f000609324bac07912e9568617982ed019d567e2ef8404ab3b1c0439e82d113f9566e42785eeab331c24355873eab2f14fca3f5349a692301aacac5970b8d07fe0ff9586a7e71a7c9f95593ab0e1cfc3a083a7074a563e1629460ab0f0e141c180ceaac707fc1d4534986ae32d2844c58b0b8d380e29985351c05227644e9108892f125c84485a4a68b032406586b2a41f02040428564a31b48ac90784211ee54496ab49570a1eb04dc8c686e72805424e07380a2a03f424c80f9111269243d489281b32689551637286dd067553860fb81a299e31c4430d4ccd999a33c29a4d1112b1e44a225ec4b9097a4aca752d3492ac63a928fdc71329c1475e1aa8b6ca2e314ccaa2516ba21a3f941489178a1df01cc0b344bb86ae34a21eec3dd09761382356c70f0d593f768fd91d69fa345ac7e890ee9fab0214ac34fc59f8a45c47ee829122013f167e2828d05263f527e2cfc5051e43d2ac8c37106da2e1aac7c72d224947fe05980bf05f547ee8fd872d23fd530636f94c0ab1b1864aa19264aaa705fcaa9558b857e0a12a1ad54328690e361b4838c923300f448c5589838a4aca9f1c02927c5561e1db802eab0b14d42998d2eaadb0d8cab6530586b24c12ac1cc7b06ae3552ac0c0f7025555fe1648288aab30d645bc4ea5aab2321a68acd1506ba3a92666c535199955f63718564aa47065c0cc816ca74b0b4435b534581f24e949a28962a98f12442034dffa99a1b32086c4c30219084e263817f0426531c2b242138abe1584228817f0425290ea918a431bfd55ee0be8560a90b1bb4a4292a0aaf31c44ab486e8aaef35842b88d46aaeb31541ab8d2e867b0cf408386e8aac355848e35573883210cc79a55718e261ab2ab4c3112ad114165f2852f179513ee28284fb0dd155be5ca835716e555b61ab8b9a82cb04cc0b2556ba45a479c396922aaad30c4c0175567859e0962924c6ed24910b6e15d82da80431bb401050378da2133a617d037185d559624e85beaac715c47105561a3961cb48d34c3b86ae30eaaafc197020605928f4cf3f231e099c8a551a3a34647a41cb90de95f32be41aa835d15ad38561ab8b0e95f32be456c4e099c2a14cc704555da072317a19bc137066d5016a02854a99e333c46694e159c2a14bc73b554b83e21722917c49f245d0ee618a83b89a27344c1ae83551845344e6898c389a2b345461d40ff81fe0404374552b8dda54aa0f6c4dd02c2068a0f2c1ed03c93c96aa5913504d63c92aadd2b30335540e3839502aab30d5c6b0555786ae34924c8c2091321552624e9548aaab02540cf54b583d2033c04a94b4aaa7131c2b0555186ae35eaaa7cc2106aa30daaa6c35716192be61ab8af8aa9709a41398f06aa930f3c29791f6aa8f4a5463855458a5a3642aa1c70f0c2d55062e89174aa7f188c31a8c96aa7b1afc3a9553b817202dc1c855398b86172c2ca81e8aa6f0ed420455358ba2194aa99c4ab1681479637992a4976747945d955318cfe514c884552f8b2252ba48fc591123d180633e86009e5f213c797552d86c6313aa95c6f70df233725a8c63f16a12b46575836315a154a62a49414aa4f0f4431f89f0aa4b16543a15523895a12c46fb4df38a5637caa90c2f10755547e38786e90463177c118551d8de64952606c635181a4f1aa8ac2292a2949562e892549d471bb475149d393a617aaa8dc2af01ca4b02834d31120d2228a5e1c52b0a622f0a7f5cfeb18f52b56577836315a9495631e9254aa330d8c63042e781ca0b9a4e9c85313a5545e2d0873ca4a3494438e47ab85561eaaa8ac63d2a1d544e5e2836318a949c63799270aa230d8c5ea550f8e2e49469289498a9df53bca2a550d8d420bc49cdd39b019d4bbe977884ca4df02c441e8580a43749bc639511b86c6322204dc09b03453be688d921a9cd73be47358e74958f08ac563550b86121bfc42854d982de067297ec52f29b10c3e25a830f10fd47765f6836319252e165c2836325f92e168ee8b848a47148c86a55098692521a5eecbdd18f1541e2e7887eaa0b1c0ca81c3470e4547961ae91e497672ecc61b55018ada15c470f54ff9b8253f61ae8c92a9f7174432a54f986ba36f25d9c3631765536625194d8a9ef429479754f58baa1bf433e8603848a180aa79c48d0b4d132601684c8a9e3134c7be92a6a52310fc2315195a5224654618529186be4a425d4cba906c6309aa77c831109953b67be85ee91970f5c46554eb893e118aa74c2cf2985539e05d85aca493492438d54e5887a25faa71c7090e7d114e2468452a9c3130437454df8942190c3eec2dd0fb94ff633f9392a4f714bc9fe927aa9bb0d244dd54d78ae23cb2398c67f0e6126560b089949cd719f47354bafa9ae2ebc1718ac8a9af0b7c16e8b18a9a319fc37c872ea98f123422854c5879e) (ReplayFast.packedGroup 6 0xffc1d68f5107d652242a18fbb13b51fce04080851daa03ec3f99267041d220e2fb807f0102220c3f7879511fe267c749835101f6248a47fc8830fe620f493384ef090a06d404180811d9603ec2a894bf11fe0dd42c2499f8bee220c3f88485036a018c03a8081056a24e43ba80d91dad25ae2fb808501023d14767896b1d6e24e47a4496b8e06009c009896b0a8624924b5c085018202f404092c2927306bc07d84ef2b52220a498c013004a08e4041808106da26cc49888e5045624e24abc957141e004c041802501022684485823904563bd449ccec706a23bba3ccc8d30f3242a448d895b0026009c2a3892587d624d248dca03141d1e6646b8799137628a404280831e363cdc48d864f1e81246e3cc80851e6e020476689bb0e76421479e89f68f33234c49c8799068a1f5a47fc08301023b2c75a8f2311064db44914799810628bc3cc80811d963a5c2fb831d06560cb430c8eb50e7603ec4b58f228f33235c05f80b3002600943cc86190d360c0c11c807f01060a9c49288ff0c72282448d8279132523fe47f95af04f22382492c925144609e44cf4e97817e02f41c44799817e00943cc4a2f92b602fc0128a2f0f32020c0428f2101023b542fb80bf016601d478786190566082439d869b1ed206cc242889904d24eac7944a2f810a01fc0b08e989273283c49c869b140742045174939817e00943cc861891af1c242ee95de91a73d8446b8f351dee234c38489390e763a5a469cef71e4e483c4fb80811da6020c78f8a031342234c1a88f429e4f02fc05e86df0dc624e430d8e970e764b2a786c0bf017a4b2a469c0bf017a26841c781732926234a77bc0811da60214aff4e9781023b4c0418f1f1e860d444d0493981063c7c0428f5b1eca185432785dd1451235e381872300fe02fc05980130106009449c894304723bdc46b93a3054d235e03f8e9701063c7c14891ff11ae09bc79349398bee1f5c05f802504ae3c3400995f901063c7c132893925f2286249cc0831e3e08240408ed300fe3a5c05f80bd052209ec49c4f61abfa189405f8013004a57ec47c4a33941e189c4854a039466030405e80850102280c96180811da602147b095d10ae227dc4f684bf0acd57fe2b195d113ed57f647e80bf00260094afdc2591e1a0994afcc2391ded51ae33f946a862b00b40158314aa1712c421f950b10c6194aafbc63b0de24bce97992a6abeb18ec8a955f383de047c45049898c6e2622af8c59b26a54cee1eb92a690df4cec437538fa71e317aa9fc671118518a6a9f8c8b0c52323aaf7c0f7036e04aa9c7c3d718994dd65718c7f04522de2975c057271e0faa5efd37525d62f7a518c469146217baaf6c3a906954e6ead0939aabd707dc2e252c9a59217a2af4c2ad04994ed62d093b4abcf382c2978e62abcb14cc29a8e00abc728046374d7199320d5c6b8498d81ca2632301c6fd0c0557868a5906b064246aaaeec4fd24c903fe07f802ea817502c53d461f8dd2187c95695dcabbf1a8c30a5389802e4e22aeec2cd0662095aad3c2cd0656530aac7c02d04ad51ee35188c8a793127c3655125a24a00ba9ccc4952b1d44ee38585a30e812a161e7863b150943b638486a30c2d3c0612295a68c0318ac30049efa1da27bc78050eda1da099c1319102a1db43b4136913a9d77017475d4bc995860b8c5e44ebb80be018c75d41df8b6e077a977c4b725031c4c09b851aa40f1bc42b59280a12703dc0d493c8808b01148494bbd88be0a445de517f973a2db41158abca2bb12b42e883d70bd210fc9775153a2fe14cc979508b80aa136a843c4b1291d3eb633f865496cf1bcca4a47a7a10e2d9c7d6422f8f5a4c0c3d387cd045d040607e81010ac1421e0c88faca10706ac071877a8143028435884950e8140661658288a027404c886918f04c2452a809d01304de099489a5013a1f209a4872500fab0e1d022a1c5430e413ee67dc91530bf245727dcc5fd0bf6481a7d8cfb1031e062c7dc4fb19f6206448434fb59f6a3e1a359c6b327321ad24c3d47b130d402e7cc900f031a40627dad00b031a404a7d6cfb503163eb25b3c18f21052d965b28b669cf706440c7908a96cf39ec5af8b690c422d9aaedcb5f15da08b45695451844e08a46484e79a8a21b2a5b2ce7916ca2d743148b5896cb188c31a8b649cf318c431e86431cf139eeaed8e810c5a39eaaedc6270c723a12aecc63f1d014e7e06a819112264e7c0f14fe99fd2033a037c03700dd575e01383e8abab03ec09555d384360a0279ec5511e7957467b085511eb501be136806eab9f041c09d55cb83020054ae555cd97024afe1ab8ba2931b0ac495f898cab9700ac1f447e39f1e3dfc7c08f870fc63e221dcc02d00560ee29b5c1a926d604a2960c07b05560a3496055c985560baaae3c049047219d4119538d81c64e32867d0cd219d0b1e10a82c704ad571607782c10605570e24583bd08195706244847d0b7556fe24486969c1b162c2b0472f9c1a151473246878d0e15d439755bd859e0972addc69b0c2941a62959068ab7315a42af444f891a113a7d5c6850c523eaa4c4c49f07a21b0c4c485e8aa3735641ba8cea93034a94a9a845b0d85227e23d81b92a3511364c08716869f11342af420b869e082c44f9330a727039423d92c0871b19fc1c683a905a64e4a79dcf3b0ca556de2cd93d2a813)) (q (ReplayFast.packedGroup 6 0xb41f5401baa7e006c091802689cf1b8c36f95ba89a312842df43ff8956149c26843918eb6402a19fc98b130a10fc4cd4027804e23e43218a0c804f405c00dd48d0036009c0118013004a533c060802700361014381928a82a7021404194ca81131b84372861480eb10842b7401b80ea5234a81833f003623941ae88da8037022419f826b0722256c05f80bd0712006c06080b31fd201fc040854702b605840cd8153138223020a9c07f0102054c806902f1f6a0d444c34391867e006c042802501020e4429e863309fe49042b24391810a02042b1833f003602f406080b3017e3fa413583ff07220214041808109ce4254898912f0aa2262c4d6836b12dd139e00d80bd018202cc05f8fe904d6020427384212131139e19f80bf017a0e44135801b018202cc7f484eb0842453a1ffc0bf017a0e44041808122664544275909a8113006c05e80c1016602fc7f4833f010a008c04089bb140a1c8c38292b1011204ec2d786b707fe09ac8a4905d2286425c8a0914d0bf224e21ffc0bd018216bc05f839111ca237c48688e111e623c41b58ee2867f250c3eb8a050d8d081e135827304e2438a0a9c07f0106020484a8fcb031a063c85f8153204501d603a81238cea230a03ac0750166004c0394089810a020436f856480eb022403a812311a60ffc51985f90bfa1cac18e80bf00fe004c0418025010226ec12c82391dda3c0c7648e951e32081c14884e71e12258c19f827a89cf1cac196873b1d66139c78a43ff9436265c4a18508811301d409180bf017a022450d8a1f132e250c1c789b706da02fc009802504b223f411c8f0904ca3bd2044c0750246234c2fe80890c4e242c05f80bd004a250c1c78259121a23844988f08811302fc05e8025141e28444c98943071e26cc1b682591e1101d609188d307fe01d404485fd143617f439187d709fd14261aa89b689ff26dc1aa8996811302fc06080892a7e1ad2275c3511306257c1b889a2811302fc012825f010a3c3c23f807f1d2a020476480831e06018c05e84ff1e3217e450d8a130cd619a4390891d138a0e4c275808b011226647844075817e009412f8085010601d42848f0f09fe3c642fc8a071426199431b8a1680eb01d4284c5fd140e17f4284407580ea281c284c63f11f913ae0408ec901f203ec75081431d6501d605f802504be01d445c8eb280eb02fc012825f010a3c3c23f807f1d2a020476480831e061cac03180c1017a01d407d81af09ce3c5439d8f09056a0d4428484e509d63c4c28d85a70a9a05ec3c680b101b23c4228dc5c11e223b7c06c818d1331142601380130c4a10742098a0f13c23c4c785853907d5139e0408ec9035e021478783b108fe009c00984ef0aa2161441d88030886104c22c83e91e150ffe05f802504be02f401183ff0e021c2c50d813b13da17f42fc8eb31e3213bc39a8f1487ff1b7405f802504be02f41c983ff0a12139c4bc4509818202fc04280831169139e5098a2b133617f41ba8f0887ff22e405f802504be030404186490d6e0ffc27384ff0bfa25dc50f8375132d13fe781864f1e31139e78e864f1e990ffe05f802504be02147a28ebd1e1e3ee41908976824702fc05e87990a86048c388839282471e6409183ff0a863c3427343ff818202fc47741238a3613fc1ff81230a861e6446980bf017a1424371851f072616ac4a1838e8b57177404289f7145227b42778f69087e19bc4e645098c36150c3cc85088a371e642a180850102159436f86e30c3614267868723141e18fc48544e78e46246a1ffc8d3004e004c1ff84e709fe522420983eb1d7113fe273879911a6030405e8027002616ac2d7870f124a12dc29b851a89cf150c3cc802709ce142427f920f0a7a283c3f786b309b652e49ff47ef8cde280a359c9d9141e234c013801307da27341eb841d1ea9139e06080bd010a008c040813b0b5e0cccabe8cf087ff150c3cc8085010602041ff8ecb1e423ad479185510d650ffe27387990a8602fc05e83ff072602141968f3687ff1e642a186b311a602f401183ff087e1fbc09d8711065a0ccc67885dd0e4628a23f7c7ef0d6702fc05e8393010a0204388832d066633c437185670e4627da1ffc8d3076211fc2a185f7017a008c35987f3088620143f8930307fe1394209813b063a0ccc3c88f0a8fe702042098ed10aa23d5a3f7c3b108fe17dc05f80bd010213943f983fe8d67234c2a185f70fde150c3cc85f711a602fc05e8027002602041f486b30fe71fd496387f307251ace1d8847f0bee030405f80bd00460ffc272813b0e220ccc30c866f0d651fce18e83330f223b242a88f148fdf0ec423f80bd004e008c0098443100a1fc498183ff09ca107409d83eb063a0ccca4487911e26151c4fb44e78bee234c042807f004e004c0408eb11d223b0c75e8551090a06cc1d887ef0886201440387f10f1a0ffca6484e708263a7c7608eb909b20faa3f7c0851d7a01fc748845d1d7d150e3cc88d312ae22e43f7854308323afa3f7c53d2912009c00989248a7b030405e85ab0a7a16ba2a1ca05117225ac0da85f700c6021403f8075010602042a18f691d3a3b64791847f06a20ad43f987ef0fe21e543ba944501aa063c77481531d591fce0428f69076211fc013801307fe13ac209918d1eae151c1f545438e0617dc04280270026121427788830fe6) (ReplayFast.packedGroup 6 0x1dec405899f0f1a03d40148f9b143e3e542a8892306a23e24144865f0c921ba422483b11f26144c4f74a1f9f02280c503c56108ad280e03086490cc226464c88f888fd71fac7cd848509023e4c7ca87f593de288c3fa47eb93421fac7c949a18a1e27ba4cfc2370f7e040c7c081b1065e3e1c0308079020e041405480b1140e3e6c7cb847908ee3e4c7ca850f277a570a11bc2370f7f037c7cb438f8c920a247c442379f3e08dc09981031f0201e405481b1065e3e1c03082810ef220fc3df8f9b13361cb405495bf0c920e3a3dfc02b275e121e4798f92850304140818489090e120c7cd8f931f2a49d4ae142379f3e0cbc7c38061020617dc11b86dd0e1e1c241c7890d0c9217dc7cf8f81036201e405480290ef202c441f878d0f461a5c3968f9b0f7e1234331866b05011efe0d880f5003a008c50880cf0b5e16b42a685b103f605ec7c1836d03c10e3e0818f8103620cbc7c38061015200a41448f8904120d441c7827b1f1a0a2c0a58e8f121a255c13193e31f0908de2fb8f9f02063e040d88369065e3e1c0308079020e041405480f50056005401486e90bba17641448f8904120d441c7827b04fe0a2c3278f95121a02c44ab878d02f608dc2a68f8524c608a47cd87450e5a35b21c7c079015203d43df92f70f1a1dcc0bd8487090615347c992731f290cbe197838e930b182c30986e891f3267c22440a981520cf2159c4191f2d02a605488f914060c4c15980a900560af415a8f9f1f12184432f957113dd23e605482a9071f00a412b42b381520aa4014825701520acc7cf82bd14050ace1598493067b3e5c15cc8f91f250ace05482a9003a008c0148a11019e0a247c482b51f1e09644c289a081533e1c1568f8b1422008c15480a9132e3a3c15c8f8f003a033c7cb82b31f120aec7cf802b00520a24941865f05e60e249fc83132ae21a8c4f78a1e81533e1c7cb82b31f120ab47c582b91f1e0aec7cf80a9055203d40148a11092a3e6c514839325ae0e3c144831d06263e0c1ca839b0cbe16dc19e833526d63dfa514c2bb1f3e0acc7c482a900521a941444a23891e1974a344a218e22094c30b4a1f88363e4a50dc47d057a1dd248dc49314220b1448d89968b030ab407081a9040a09343d892c7107a286c7cd847b297a16dc4ab807d1f123e54330926524e613942a68580943723447c884251f39285e7ce8a17076a3e442128f96942f124420284fd1f323e742178f969427284415482b1132e3e2a508ca091d1e3e5c05b8f8d02c63e6427584231f2128267cb84331f39037e06f80e31411283e4788e8e941b038406e8a099f062544747406f81ba01ba503c47b1f2d280e4af8f8e93ef071c3a049bd863a095a001c771000626f24f7c493081907260e4813a837b03c40de49ed88ee0ebc22249e1859e124c35849db86660e9a4ecc6bd1f3900261a8817a800f001c00492d0939b24347cf42db89060b6a4c2c07b0c223e4c0318f9d01a202ec05b80b90166273474780ed132e3e5c7c18f8b08f21b04155828d04de4bec4c284171f3127363088f9308423e724e2c21b136f19ac14449b39416268e33587c693433e3499f8f84933f1924144499b8bf63e724cbc06501de033a4c9c26b1f39261e7cc84311f2d26160d4814d1efd260e4788f7e92f308347c294130a1b005c0168219042e25e410a8221017603b40778f8b054e08547c4828d1f323e5c7c185b9005a101428685c91f3a09bc5644979917210144bbc0bb00e50cbe1978f8c92d753540394963a3b601ca4afc32b1f1922661d784eb1f210036030877b1132202c006844892af01ec510495182ba3e3249cc2691f3924c60b18f8c924b03840d6890a9237006c7ce47eb88f23e5a3dac91b1f1228643da87eb0d2219243278f95123b1574939491b8922073403282c9287a03b41fd8f8303523dfc28793d125ca0cd447295d2921b11f47cb490b8d7a17ec13482ad11fe01ec0048f8912a20934164828b0f6a0a143f586490d2123fe156806111324bec101820905164a0c7c448fd838212440358f9d003623f40678f9701da10cc74748fd9f3a18447c38269055a17dc16882cb1f1e3e2403d820911323e5c23b8f951f1a4994287815d1d1e4d747bf48f988323e72479c8f31f19051e0a381a7035a3e047cd92e50a1e3e4c479c14b1d1e053c20f8f9881b7036c0a3c1471f0523c60a58f8c91df1aec7cb48e5812a068a20ac4151eaa106c8fb4415881e10547b648e19b6214c46ca48df8fe60d641af8c0e91a733ec6e0836b1ad923064608cc106ea342a460c37106da32c245cc50109f21ba245ac8b517122e441ba8bb6916b56445c7836b174d1436283850d2559220e65f83751a1120ee5f98be70a622f32403c357172520164028291051a3e9a402cfa3051e41623fac5130dd11fce1ae836306ae2e423f8c7a720291fbe00c84068f33015c1f6475b95ce0d5c58346b78d6e44348a582631e7d1ade35b826b04ca3bca35bd0e504e23c1a35ac5490e411ace79291e88b57058c0bb456f9f6e29222a1d0b504d63b7228dc27104ca3b7a103c36d06e232ba0bbc9ef0a36081c0bb89ef0a36081c778453d95b22afc58d451b93de09bc13882651e0905de1348eec81f703ec3b587670eda1e2c3c987a325be4d3c0bb45098836103c7ac44ff81de13ae0258072824710949044027802e))) (q (q (ReplayFast.packedGroup 6 0xac011801d0f7a1f943ba827f06f61a347cf82c512363a3c7ce85af001500260018f7f036a01ec02f80a901ea00ac02d8f9500123e1c19080db003a1dd423b8f9681b711d4248849328e23e6c0818f9e801300247c0810b0212000c7bf81b500be00a44c280db019a11d4248849304be51c47cd8f9f063a040e3f4935481b700247c0810902162614015840680b700247c0810b021200ac245805b1f0e2614203405b891600247c080031efe06d403d805f015203d40158209064200743de87e50eea09fc998837706f6192416c891d26863e6c3d8857f24ce4d1a00ec78b260604bc9be87908013000c7bf81b506d209dc07a816f001205ec2a6805b003a3e1c06d8f9524e6192449c87e281b703d40018f7f036a00240bd80a900f6153402d801d1f0e0c842bc8f9b0412017c01580db081a139497f94bf08824c5a06dc5f705b61e447cf87b111fa1f9c7728f8280b712442458f9b0aa23e5200ec07b0152000c7bf81b500be05bc02d80b124ce51c441f802b005200747cf80db0bee50ec7ce8f950d7a193c34840db80063dfc0da80a901ea00ac014840d09ca4bfc18e825a803b0b3c308801c80b7000c015802908ea016c481861106260434206405b9f3e120ca1d8f948013000c7bf81b500f6017c05487970f1a1e2c05880091f0e016c16789cc80b711d40018f7f005600a400e86111399007612f840d063a1394a5f40098f361fa43e0879726060824190827b04960b649a54003815203d40158103020a041c7c08079001205d40018f9f058a0b4416582cf1f163e3c7c48f87141a0d44030801d11e63e4c4d08f9b0fea3e54491848125b9007600480031f3e0b3c7c382cb1f1208241628f8b141a0b447c780cd02063e040838105015217dc9de8f931f3a09a423f87b30499000e00480031f160afc1608f891f0e00743d6805b0bee051c50c405b803a00240018f8b05823e1c03081031f0205d403c80a905021dcc4788f8d01b63a3a00ec1031f0200240018f8b05863e3c15f8f8906a20b047c3820902ea033405480f500564bdc3ca827f02f61924327854d08ae3e52001c009019a041c082802b0052000c7c388f31f262614206813904b5000e49c8a0d02ea00240818f8100f202a400e8f9b0912000c747899b12a23e0c0308a0d0ef21d444ab8f89059206cc7c7400382ea01840818f8100f202a43bc92c702663e4c001805a82670024066802b026610120d9c9d9110d007600480cd00560074243417582063e040d38f8312a200365048e8e8013040c7c0802b001a23cc7c9800903663e6c00ec50f08090026011801d1422003406782371f063fe40ba8f9f037a3e2c35f847d066a03440048f8f065e3e1c0818f8100f2093c47f423782ea3e7c48681031f02069c12781751f3e0cd4011801d1422003406780d1065e3e1c0308079015200a43bc883f046e255c1c78696849f05d47cf832f13363e1a11bc1031f02069c1978f8702ea3e7c395899b065e3e1c0818f8100f202a4011801d1422003406780d1066a00241278f8e82eb0cd4011801d1422003406780d100123e3c1978f8700c2040c7c08079020e0414054802b05d60cb432484491f2a144411b87eb0dd2197c1c98f89063a04e410493430f5a4c0c97b88030eea09fc0ba8446846f284400482371f1d14460828107277a121a224c65d046e1ba2196c2eb001a00247c78107020a4e949de833c849f4d6c12742eb866a008c00e8a11001a033c06880091f1e0cbc7c3806102063e0403c8107020a02a401580290e561cdc39d86e91f3606cc1968f950902519c2a880b10ef21dec3e4883d258e202c2c284e5088e0a247c48957268617dc18e86b107121ae41ca82f105d63e2a223c6490bba11244f783b11f250cd6011800d065e3e1c2d78f9c865b197450342378e6e0cd41c9400d80123e3c1978f87001a24e47c593a71f1900361978f870f7e00347c481031f02041c4798f930922122c2498f9b0ace3e547cf81b30aa2193c11b8b4e828f264c507400d80123e3c0068f8d065a051a006c00d0916121a006c1031f0201e40548475065e3e1c030877b101600340148289046f3e547cf847500f202a4030877b10161de441f86490cce08dc2a88f9b09223e4c7cb85ff07621a4424f8444846f11d401580150892111c1d7845907d23e42006c4750052124c24a848f1f263e6c7ca8551076223e2004c32f1f0e01840818f8100f202a407a8029036208dc3df899f0f1a002423a8493092a123c3bd8f931f363e54405855112460ec41a8838f089100264cf878d046e1efc0818f8103620cbc7c38079020e041405480230052284400485f7277a3e4c7ce85af08fe3e2414485110c9219847cd8f95090a1544006447f836202a407a802b04120d444ab8a1902f611fc3d6854d1f2a4bdc22b864904fd16be508826904d63e2c4cb8e8e8a230a2432f86610dd215942884009933e1e3411b87bf02063e040d8832f1f0e041c08280f5005600a43f58a1f0b5e3e54501828924c63e242a680088b5f00ac11b8a1f13423e4c3df81031f0201e405481b1065e3e1c0308105020e1fac3bd880b0ef21f0407a8029076216bc1448f89041226641b3827a8b5f018450886490892153428886e90cbe2642288c7350a2216ba50fc2370f7e040c7c08079015206c41978f8700c200ac08281070fd6) (ReplayFast.packedGroup 6 0x71ca79410d8dbe1b9c19d41079ee63ddc3968f4681bf10542138f5e81b710fc9f89086815314ec9ff40218e1e00840868d3c8043036c01080a90dbe4a4c4348521078e4a84448875501be3574afb8d590cda0f7c6af8d1d0cfe19044ef40df98320d8c3358b9a81b7008406d80a90dbe0dd406f92930a423a8c2bd835718e5037e06d80a906ea008436f810701be3a8a083c0210dbe037c2b486df0abe02a406d8375061a1bac9509249111219ec3ec8323047e1b74ac640df8a424a4a010d5750152036c06f8107024a149c950888b11122084922812f253600841ba866d1abe531433f8126825f02a40838527254222243ec86df0e221c3c06d80df025e049438186eb0ad2554cabd813b02660dd409c860d0c1e051c190854b0cda41f43208d5e828f3064184832709de455a09cc0a90ad204cc39680db06ea1c3c09786df0abe041c29392a111121f6437087030dd61b74ac6823f130a3064184832709de152c9094133825e1b7c2b0816f0abe02a40838527254222243ec80db01be049436e92490cf604ccac6823f289a3062099c52724924a8444587e109561bac186835710fe0d4c3268667190504960928d58825f041c06f80a90e1e1c440978e011c82456c2bd951b1d4504be33a810701b602a4097813317b215ec4528b9a826702a406d812f020e0d8c639857b114a3062097c1070a4e544a093cd1d0cd23572092c35718fd041e387812f1a79037e38786eb01be222c38c863d16861bac38d85271669037e06d80a903121bac3f0882101be55d4083830d06ea04cc29384ab25425214751924910fe222409381250af617442e987d906460aec1ab83ff28120f6c08a877d0f721e4c13e817906a504ce083812f8e1e04361ab8c64820f1c3c06f95751a7a2e6c41081030cee347206fc3630159036e38880df01b5040e29390d481bf1c440818ceb01be1bac335867719da4bc466241038cea1c4406d40df8e22037c675866d19de190c57940df8e2218f457940db97160d6465740ad86b23062036c06d087502a63848c890e120d5c6b1405b8dca1b7419c401d85a2518a006c00d22e60a44881400d85260a3c87b400b8172095a004c52b0a623642003c2ab0151000e006833d00063e740038f9f1f2e124c005840680073e740038f9f12363e2c7cb801b00ca000c2fb86111f0e0ab413480090f9a4c0c1268203040a3e14024802f00170ed40054009803a3e240038f9f12363e2c7ce86111f0e09a415685f71f2e1b0450689511f0623c41748f7f0516016c7c2858100123e6202dc049268100760038f9f12363e2c7ce86111f0e09a415685f7141a25447c188f11efe06a400e8956800f3e7400385f70bf617e47c38f93015a3e14a3780b900b502b67ce80070bf23e4c2fd8f870bee02b405c850d04b102b67ce80070bee17e47c985fb00b63e1a054c28d05d1016e039941f0fdd001e7cb82b91f3a001c05d8f9709d6002e2128f90800f3e74003800b1f1609a41378f871f0a008e10695c680173e7400d8a1312a23e0c0328a1101de4d944cb93611f120b0c7c3807b041223c47c780611efe06ac1908f9704a2037c9818a1a800f3e7400d8a1100163e1c0038f8b01de4d82003c00b1f0e25e44a88f83000e3e3c0d583971f2e11f47ce86bd05a619ec7cb86cd120a24044c6400b9f3a006c50989511f06002c7cd81ad01523e3c02d8f8b141a1af4011888680b7002c7cd89511f0606b42448f9d0036284c0328a1101de4d9402d8f88815312247ce801b12a23e0c50889251f160b0c4cb400b9f3a006c50989511f06002c05681ab034e3e3c7c088ef0f69002e7ce801b142625447c1800b1f16283435e8023110e3e3c486890a804701847ce801b00ca000c3e687c926064f9412694d31f2a080c7c283bd009200ba005cf9d0036284c0328a1101de4d944cb8f8905863e3c00583211305002e50c87ad100603bc0018a11004602a4447800a815328643d692f704120db413f868d00b71efc4ab4023800628443d7800b9f024acc2a6855d1f2a120c44c8884801310bc7ce4007859a257c12b40039f3a000c1598f928007008c74780031efe00ac00381b71f36124420284fd130d001e0048f8700063dfc00383211f1e02a400585f7003a008c747805b063a28447c680db27523e2a06dc0031efe008c747800b0bee02a407a802b141a099c06d84930ec6499c09584e50809036e506801d00063dfc00383211f1e3e7c4858f9c80b70b0c1648f8b1f12283413389568013008c747801d0016001c18e80031efe017c0148611263e0b1c12b8f9f1f3a3e2c7c482cd0d7a28341398f8f036a0024a38836b0ea25722011c0030056005450b80730176101493584c31262146200eca171f2e11ec7cd400b8056101c0018f7f015203d423a849109163e6c7ca8f97036e01f406f87bb005613942044007800e12447cd80031efe11d40db8f9701be03d4054848b1f2a01f43a740079f2e001c50b8f9a800f037c01584070bee101426184e500063dfc05480f5036e11ec97f8079000e3e047c381091309002603d80031efe02a407a8029036a00247c5800b1f0e0b0400e874f121a3e7c3088258803b0b0401489bc8017000c7bf81b500f6017c0548321001611d4248849301623e6c7cf87e726a9002e0018f7f064208240048f8b036a01ec02f80a901ea)) (q (ReplayFast.packedGroup 6 0x18444f0478d81de258a3bdc28b11bd1dd62ee90ec8ec714ec977473385864b5a0c5c18b2b55070e38593b4830f070c0c3470f8c6e2d42109c01504251c1e26294c08d5703f4aaf41ed823e07b234bc3b5077e1382348c8412b011a36a6488f5129d1a2e25b929513711a262458d7324ca13e44c29434824b1574092468580a64a7a330c46d28224a5418f4623835e5752303c051076e11b41f445838b0620e43ce441583721cb4a4e40df81be105420f841708223d4a06fc0df0c0e10ac2118f5c8c0f47b42188f4e81bf037c8f745eb92c246da2e9c2cd04b915fe2e786230a4e15fa2c7c3d70a62502a2c2c53526422114423884f111a15e67e791748aa30e6475345439dce1c72036c06d264d148e3aa820887a7173c29186211efa05e21a6c5710e6501b61a68c8307a631ac0368ca10ae2150c64f8551193a1bdc3ef454387a631ac0368ca1069a320c2b885510b0a3272036c34d19060f4c635858f1892150c2b58c770af2327c2b489fd00da26fa2a1c34d1906154464e84a10a8615e464f83d318d616ec4228821088e531462d45438af2327c380903c80db15e464f834d1906154464e858f1892128438083d318d625244a685290bd6150c33a8c8d07a2174c10486cb0cf60b4c39e85690b3a4c84ac38847012a07cc3fd806d01e5174e1e8834d19061284439887b10024194424885b18b616ec21e84b92b7115e61e98c6b0de20d34641852b0aa232741ca89471296163c62484a10af21c5c44888930eaa212410486cb0b7616fcae082b101c215cc3b8879d183e0d6c0ec45798aa2174a1e9c57907a60d3464185310c0d0f4e2a1867707a516f60f983aa8aeb1bf478043d39892181c1a68c830aa2327425085bd128e252c330888b1122224c4008755109216ec2df8569035a1a1465085430ada15d414585d318ee082436593d30d12038421e877310b64fac3b483d301191a162a88c9d069a320c385873d0cf6174c10446618aa2174c38e465f8d362322303c813193d16f60c489be8b5f053c28f457f8afe49e22c2c34d1906128c1a48585114e535c5028c948b0b0d34641852925890cb629a91091126212444e80c3057a4adc19685bd0f86420a1a6c5850b5e0d3464f952913a1161632f834d193e16142b48551193a1bac38387010e0a1c0c6038ca118d6325479686851146212c1fe86068cbf15442f58c9c8b5f0d34a1b8c9e8b271514949434d937e16142b4834d1942162c63b859118d612c437885510a86174c38c888b106615540b785950b2e25244a693272b4207dc1d4819f012a561a2c7c6770a851636a298718869b154464e85af0b0a15a44a4894d263227ec44583691066307c1b68c35136a07dc1d48359069a2dfc2c795a10b26163432f458f8b0a15a42c785890cbf31ac94b8c768cbb12b494785550c9b043ca6c460f8a6649b2306c7032829161693e85850b8d17ae3228ae88ba732742d7c64315d116160fe89d08b030f5c86a857f9efa17a22bccc5b252a26fa2b3c53315091546338854281bf037c9044543a6562dfa147d17b1fce0a3c8c8451b8a363a143458e888a3719fc3428e828a233a1c746867d1d15143608495b0845f0984102829301ae00ec1174499a77e158a243c2270452323a23fc6a31346198a22bc67f1e5e4a9a164c2c9100a3e92224c62d29e9111e380890e84ff09fc3a0444186ae2e9221dc30d10fd0f8643a884b0c050f6e71c853b1c1d0e3e295950e80b7016c30b437ba04242f47e3905b2242448c22e8880867b0d5c585433986ae2c1219ad55119450cbe0d481da865b14d424c8575256d0baeac3913b27e50b6e384859505971aa439e427f874e0e949cc873e843b09fc10e8b288593021c40290570526418a15fc087051e3f4215cc3c108090ace0d489a8850300b4925867307d508761e7821c84ff0f5410e40e981d2029213ec67f29f509ee1a1948684ef1c243a04273a6b21d02134d38d259a4e02100c201126e0a3c8474201a1220a4484e40bd816602f410042658b1e1722131c0fd030509462a38e76849f128c24e8dd6849b3a9473b423f847e093477082632181093613682611dbd08fe85b8edd04ce42d211bc1cd2151082625086c283ff213c3e894a10bd5071e85c91130b6a44420dec1bd038e150c0ff85b71df507fe875826b1dfd071e28d827104ca3c542db8f10837b06f485e912b0b6e448a0dec1bd038e098c86285b722cd071e77585b71ef106f6a6d915e82f30f5c2f4414787c2138209cc6f3037a33840a38139119205e46d241bd828e04e437886f30dd64b3c39f8cd7070234ec1aa8d9c836b355c63e41398272051a0d9d1ab22f20d4485341478dda31f43768d56827304e40a381b30de633846a5838106aa36920d9c1390d56051c3548c7323e21bc470b913b243627cc457939b155e0d94639417986ba31ca0bac3812759051e35486ab0de6051c0ba8591275a05e44b7896d197a07fc2e341798b2249844d689ab1a0e52cc1ad8a9682eb1bc469d835718c5051e35486ab0de20d540a393ad1a75051e39d801106c2262ca598a8282731bc437786f319ca390c70d859124c236a41aa8d4e80d3021403482cf226d04ce042848d28bd04be097828f052243ec23090fe825f04bc149916d08c245ba097d0f108c243ca006c00d1fbe3f1c1468fd8824f391ca808e5c824b) (q (ReplayFast.packedGroup 6 0x2a3c1ac8a508d7b488c35e919a8a371cfc9cc87408a23146c288472f8dc21b9430b46ff8c4a173c47446f98e1a162c3a046938c6e53da346c4a10d95194625b80a90a761d8c3d783b509b515ee333806c8af303b43bb452f8026575a27ac5d50c0511360df827288730634001417b8c7615f40bd43f18c8e18ec58d43dba98e27d21d9d373060f0c1c550837514e5034e0699390865b11741964351896e136a196c4771135024606a809086070c0c15341a7834e306a183c36d06d629e2128d1a723121afc8d6424f9a2e14c468e424d954614bc552421b86ca2a4a0d3c3551861062e46088d282f718ec55a414793fe0d5c1b28a8c82731684a2541278dca1b84373821b1416406430b410586ea4c4206dc0db01eb30541ad8a5e81b70d941ab8a8080d714ec372806b0dc2102410b938680d714ec9328405019a4dfc37286e10dce1f0c03540798de61bb466f406b80f2151429d854700d6101406087af0f6603d406d86f10a42041424880cd26fe0c1c1f8812700f2151429d854700d6101406087af0f6603d406d84b10de2148408283070dce132c1f8813909c20f1c0a3872f0ba218ec96441478dce0fc4339866d1bc2051c73a413989621bc42bd84f5105620bc419887f114e1a4c325923481b7148408286e707e2036c71686ed02723894339866d1b9638a40a3c641093e1f8a09cc63b0f9a4bca06dc4050182148437383f100d604e437986ed19be55a4270814707c60f1c6e88e35093a036a09cc4050922499429086e707e204e42b684e1078e1e6c71f866d0f6238d209cc6e70fbe4e8409c866d0ce219bc6e68bbb2a2a2c8a09ccdcf0ce6138471883c70f61041620485f70272389c71d89e513ce1bb42b687df1c6e04141964139881217dc18383f10de212c409c8e710af613d441788930e2e3dac31d8e6d0cda398209cc4b10de215ac27a882b105e20b4419887f1126229c423923707661c5c2dd81390c764c8473f86731bd104e69548797057a1aec24e880881eb10242fb840508ea148426583f101ea289c1ed8a251cde3a2c258856b0dee13d4415882f105a20cc4538847266e4c443cb940f0b760af40d880e309463eba07ad265080a12449fa8521060e0fc4af184b10272093412886f701ea13d46ef882b0ce63514731413980d6101406084912bc603349bf852102f61b9c37b81392ad213840a383c7018637b20bdc30707e2049e1448126827354ac37f8cfe824f12c42b584f5105620cc43f92370c9619448c341058c7619b471740f5896229a484340db8c7610dc3fc87fd109e22442bc40c38ad6127406d40798f66049c035853b080a03043d7926509224fd406685470a8a14841f886f900f2392409c80c30cca19a43338e470f7a19043df844c81874fd472280f50186487c3278289230903d63238b4a80f3151429d854724ca4dfc20280c109224fd403587af024e1be405d8521049e19943d68079244e030c2128433240613ac7bd40798a764994202849127ea01ac29085450a8e4dfc06087af024e102437c824f0cca1eb43f28475019602ec06686e707e2069c33984e1028e0f1cab4802f0f720a24a1080f5020a413c346889d0e2e0af444887fd086e10e42528079213e42bc828807b0c9e1d3c1ba8d5080f3017403c87730f2a05ec0c583512051062e0c590748d1b18ec6a68e1919c60dd483441a78a764fd433287af0dca1b8437384cb05121f04a1087c90fea1fbc3f5868d0f6a069a3fad3f50cca1f04a1087c90dce132c1c981a70d1a1fac3f7c6710fdd069e0d881a720da052486847efa8e621a405247c1a08640a43e0903e8fd73fdc7fd87c11fad1f2684f90af21621f06327849d1ba91eb69fa80cd0dce395c3e087c9028e376424e87ad24311f2672b80cd018255a43dc82891aaa33a41ba91df0c9e45f23e0c0c10dce489c24e8dd9028e55a43dc8d5519d20dd48f5424fa4ca101424893f5019a4dfc3e4824f1cae396c251867f244d093e932840509224fd4066937f0dce0fc43f2824f0ce613841e3879b1caa387cafb8e4e8f371904251844c849f4fd41279219244e1e6c3d6c64f051246023cdc7df1ca91be67118e5f1c961bc437c87df1cb91be629086e70cca396427083c72bee19b4728412780d614ec20280c10f5e499424893f5017603349bf85470a8a1b841f8879b0df21d143e087c9024e191c5a58b550ae22d02093c7c10fca148437387eb024e1fbc3d68ddb093a392a3d6c7f50ff619b43d647fb8cda1ef23fac571093a37223f7c7e50fc51fae3df87e28fcb1bc43768e228fc7148422687cd878e13823e4c6e50dc21b9c3e1c66b2ba6198a3e0cea51cbd1efe251849f1ba51be6035853b080a03043d7937f24ca1b9437c866b2506198a37cc06b0a764994204840509224fd42a385450a421b9c3d987b90df213823dece4107a2374a37cc3c707c61be23dcc0cb019a0304ab483928df31b9437086f90f6b0cc49c347b38a761014248840926fe52b23d7c11b024200ba3cdd3f50a8e14ec2a285210dc21b9c33986690f3613840a383c72ad21cf437cce1d0f5a1ebc7118cd71c42386437c87b18c764bca3d7c5711ca257dc72f47ad9c82093470b95f71c891e6e26c8121023e2424239447f8bba11fa3cbc6f723a5142620c8508842700a410947078dc61c1a3c9c45b13d90a6614c91e08f23) (ReplayFast.packedGroup 6 0xc7c33b92ec8017020454a4003825a008c0a985f505c2002c12a800301de571417f8073072a250c1458013002a011c10b80d7029a057c09780cb091612440d18181035e1fba097c15f00ca568407fc37f074d035e145812d00ca035c20295a1026e07ac0b440d78c2618440a9848b0922100c06b89db02d1035e4a18145073e07f40f7833b021a143426f904f0fde37c402f812e8007002c12a831d05c204b4308802302a617d403280030666035c076815102be06fc03987270026085c0678475092247548c78fe52062473c835800d23a20ac403b80f7036e13a497f40d78016094c305861301fe002c00182e1025a054c011833302d21844198831d0c16035c0bd918f1fca40c483590cb05264f620bdc68906f5035e2fa9503042d00360068fe101ca3f6a006c0d701b2462a001c00b2a06008c005800302a60b8493284730c22182c09685f5042e00343e38200801b095412982e1004626dc1534003842a008c0a986110c26182c096800b04aa0e94129831d05c217d403284e5080604dc0bd9403021a03fc0b484fd04ca01cc00980cf049a073c10b82a7001a000c13486790346116410c80af05033f940c890ca84d30a9ca27817d0789099603280b300e255e207fc04701fe02cc039421580160954096806501da057c0398013042a100ca2f90f4842b008c0a985f5025a057c393821700160514309833b0c22182c1709265042a09364d18126842b11cc15382018cc61efa097c32d2441002e096878d00160e94096878d059a095c00b807301da0eaa005c78d025e0b8401182c702a617d4096840502f6085c00682a70402002c12b8031008e0b348c78fe5206246ac10a814d02be13f483590cb23a206dc1cb83f6842b40c48da9401239e13345e48baa8403008c0a985f5025a04bc202817b042e18443c682e1058e0a9c3058613255a12fca1d944f08e61efa0bdc5410e4d04be06680bb12d504b60ae8163025e005c970812d0f1a4ce4af6412d82f604bc00b92e100e2058c0a5815d02ae184418e825506860d1c4d992db05c2184401181530bea571410b82a7001a201409684e52802141c0018215099a55ba0c5c357172904b61709265080a12440c5837b0b9216cc5ef8b788007000c03b820120664134804901b09120af406a812c843342f4810905b11023f1a10bc2170c7615f43238b5c842f1d5caec8b68842b3fb486993d920dd080683f90df200a4f6482541c79ce614cc702418ba3461ec20bdc163025e005c970815d0c26261439083290f1a57b2097c06500e602cc05d8405025e00a4261800b2ad22612097c15302c6055c03980bb01de034405b80b901660b840a5815d004601940178217130a085412984052802139430586130c2217d425f85072876513caad924308e6172415387f50e8a05ec1a48269038e0864097824d20223edc7d882650316179c7e441c7854e3f141c881c7149104be147904f0ff211cc15382190592017c1268fb7057a0a0409789750ee21d9c100428f88fa1224241921885033fd4a1587ba849b0a9c12680af060e04bc7e042698b920a9c3dc800d043322d4866856e82f71b3415384730b921ef410c817b0f7200343e485050cfe380a0bdc17b07223edc66683752b0a1d7210cc21902f60e4480884291f6109960c8818f211905ee0bd874e8433413c23985c90fde41343dc9205245243848038e7b01ee09a20a9c04b076a054c03980bb02ae058c405840482a70ed40258065043209940a9825300e602cc098802e82a7012c1da82190c3a054c202813f029a032cae784dc82a71e3410c82650096008c032840302a509961da9537080e144c28580cd026e4ab412f421980960ed401184130f1a20ac91c9537298e101c6b993691bfe0334065825f0052085c10c82810d16198c25b853b252a42b428c83930e0a02a40a88265051e0f7c5b281b323a246ac8ea875f0e5a35e2147d389063e19d4416828f17c22f945c58b9b17ce3eac5f1428fa2d60a3c73585110c5e399a416c3a3219e3cac45a82bf1fa20a361468fbe9057104c3c6804b004601944bb8153876a18743098611080a12dc29d880b02364ab40178fd5010601fc00d8153054e00343af892090174ffc30e47f58e7a0e4a209c04b00e60ed40258065016602ecab48407080a094c30587f48247104c0914809a3fa48442079220900b41f486e900327b241220d7d0a7236a432c7f281af007a063406247fb85b20b8c5f840798de201e23fcc07b00ee01f47e9432da00648b48f39049243a036415e832c8feb47ec89244c78f5e137a1c7c6f1071d131626384c5005d1fbe83790791f52414c804907f11ee41da196c03906591fae293853116851f965b48ad305be2c7a364c4a10d9219ec4ad91630a4215a443346558e32222c430858d051a195210dd0e706ba086a3f1c35b06ae29b23e6c1b727251f265d1835b149d0ece92f9542838f02bc0e3830787660c1c54847c3a61a39923e0c45b0ca51efe8e18fe522f246d4886875f17790f6e1ed925e8f7b38247e28be7178255245e647b9aad6400c7038be71566022c6f047b3835a06dc82a45b38f6616cc86d47b580be018483045b38b66381a005c00b00e503fe032804701fd1ece2da8e068f63412c915920121be401491285b908c24e7a3d6c36506c64c2a3cdc4bf0a311e562c594ac8e9f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2baa09ec7eb10f504c629a81c682432c641ae8ae2823705dc308410798560d5460a40ff9a5614ac69740098012367c2938d9281d3176c1ed40ab8e1a0e1c3ab40a986aa0d7460d4089963a0d74573405980b21ebc3388088814b1f0c72040898c2218f43188be9191501360f3817d009901663d783f106861c44338805906fa0dfc05280bb0d3a1b34337839f0112172c2e3853f105616241998885009a562400a80fd142902261f880590f5e0d0c1be837f014a1a74366839f0cde02ec04486650ce21c54054804d01d2431c24884030a9602ac19981870e0e157a074c0bb0e22186430a83330dc602aca02854b0b32562400a80fd00e60592055c16902d6047403940a9910a1eba02cc3f10686529402c408987e2022402dc545263901663d783f1011201641a1801b074a0bc40f580fe80b30fc43d786710e2208d413d83430cbe1c5400d869d00b60e9c33780e9107a20bc1f280a901561854aa2813d00b102ae24884010006041a02cd5450262051402c40a98e2205242a59545113502261f8834301120dfc78b40898f5e0fc41a18711003602241be80a50d3a1b3433780a90242046c11886171442185419883c10e0902a61cf80a501762214055819d05c21aac1828051280e5622052c01b05e207e4067408987e20d0c3d7871100360e94178869d00b60e9c12980a5027a1c1419d840101110296388801b07e21ebc1a183a505e21a7417c867104f619bc05283a70cca562c32f831d01521a5c2ef84dd0c2a0854a0684b2842b091c0c28841100a08d410a9001208e063c85946978e22052419d80890d2e01aa123d4072b96091a442c6711109226e34e84030c29184644d835706c62af207fc01b01fe184244dcad706b22ae244ccb0f06ae2bba447cac715c1223605b94e6910f01440d148858c7609a2374c4b90dd1016e388805a910337cc700487b966214ac59a486d86ba21561aa8c12908f343c03645e1876a4dfa2efc5e10dc6177c38284dc908320f4323863b20e22d5a415c6190c2e1244acf405980b208c21f8c3f106aa20aa41ec647107920ae1ae882a907b18ec5b041079fba10b40834839a1161372417c6470c7614cc59b482d8dda15b493f482b8c76306a402c5350c764c020e6c1cd019d1fe6930849511911ebe3d7871510ee18f431a833c87270d0c1c947f583f600723f8cc930fdf0d5c6b647c786ae323a3e0c58911991ebe3d7933d191d1ebe3218715160a0d5c43b46bb87021eba260c4c10d751efe1eb92a48a6f14dc1a847bd8ad2171a3dcc09d033d0ace335806c806f00dc159465789624eda13cc2790cad1ec642794988f5f1c341a1827e8f4f02e492c40b58e8606fc05a478d8b42033a28dc39f0a351dd6079862e8ebb230c31747578b2e1d02165c70b0b420b2a3a7d58922764aca30dc3830c351d161dc83e88e670c5415c472d838a478a392c593023e15140f885c507f6067238fc5970022558c30e401185f200420a9c1c302a50046178861d2a49002e008800a898f0044263465180221942342c0110d09146e008851a8e0b00443d7427f802209fa099c01102651b9600894b28463004411846bb8022547a0a9c01102a50076008801c8d1700449cd4689802255e2340c011201d190600895a08c5f0044ac3461d80224fca0f2c01103c9186e00894b48c270044a86461180225482305c01126c91806008936283d300440f442f180220bc2067c011019d00be008802e8bd310fc8fa45e790c221622e4c54912b516f600895388b67162c466457f87ae15fa2bec011019652ca2b7c1fd2111126e31a849a8a271b540bc451187ae163c36786d110aa17a2286c891125a0ea2285d26914f5142611586270e49141e27e861887df10fc1f74505802209fc1c295932b4216f226fc35700d9132621f83d722ba0c7c1f744c58052132224dd2691e95120e46b87750a3a11fa1a7c011098a0d3c017447d8b16170a21cc53b2819104e2c5873c87270e04a4343918b3614621bdc6a329590dce7b5864113910d1e2ea8600865b05bc4ca432990ce082418fc5692975090e295920683c70c3412183730645077616e8e78814f078c05381dc860f19f403642eb89562552164c26d1e250a3e2e786210bd10a0e0f9955484d3292c8e68b7a84cb12741e8846883f307e41d5421984323dc4436920a84ab1bbc3798af6849b1b9437086e70c3653a404442198e3e14247b142018d02126c36141cf8f821b0a0a9c2eb2b0e4f32096cbc3179e149c5e240658a622dca001c12d000601940a9417b808e01ca032c4030c22019436680ef05821e3403981370026011c0bd84fd28c205a20bdc6110d9a1e3407782c100e6011c30594af02f6057c0e78671074e0bea0e7c331117105ee09b90f50e6605a20a9c4050922054c2e1815f0b8d054e20280bb0c22000c3668073008e0b8406680ab025a000c20280cd0176032c248817b0c221b3403980470f1a541433282830ce2054c4f541af97be4dd20a9d26502a60b84239878d063a008c30885f50f7e06bc10c81cf015e0804885421985c2057c9d984e31be23f8c10ac0af203d080621290bb0b6e44520e7c7a708721fc20d7d0a1214e1094851417b8c221b340398047002a1e34a8282e124ca054c0bd818327ea37c42a591b3239e10948e2417b8d9a02ae94380aa825f1aec36091a081af) (ReplayFast.packedGroup 6 0x2a41ff923b1126212444588211002002414585db0e2a0d841ae890d04360d2c24e956503ae473c29d8785079e3aac23484cf00720234257939c87bf14ec3799417078e0d749528a2c861f298421f830f063102a633a83ff06ba002494a85db0a5a02a41ef8c4481531bcc28580a88a5b4a5491d888b109e1bcc46943ff87fe1662232d5b7218e1e3a1ffc67507fd11568158c2c87ff176c45786f30e2e222c42788f886e7347c69f8d4d0f86421a18cd3ef2a6a4f9c15b94b08013166433a80090bb60c641b9835d07fe319c2938c5687ff1bcc38c888b109e17441ff852702f230fc33b93e887ff14b462843e390f631442958c5487bf1bccafa885486e722bc18c86f30012176c1ae83550b3219dc480431980120f7c1b983190a421bcc2ed811f09c60f1c952832c87bf0f8c8ca83e307be00244818201823e08021f1c3df0a8a1bcc00485db25e60f1c271811f13810f7e2cc83df0012176c1f1845518fe323c37984a307fd11561ae800887c70f8c4e043ff8aa239e21f1c6f30e32222c979835d078e213c08f8677280e23fcaa085ab189641cc62043df8ce216621b9c72513810cb629685351c490c661ae8361121a14ac52f42438ba24b22004c009120908060f881a3013222842c985452952138a004c103001101ae1ba8e9a804307c408f8545033a138c97283e327be43ba004c6f30bb61c644458833109e00240f8820104860c6401088a10b3100868b88821004201aa18cc6f30e32222c410884f021e228c1ff92a707ae360c33b891a8487176c00486f30e32222c42788330402365437987191116213ca4c882111ea30a2100c1f10b26047c2a2897b09520674271816f078e4a9c6d383c10aa9002600481038cea1662035cd951b4253146c44021909e1b44aa08d808013119401080090bb622bc379871711162084427949902060c641ab8d030e2e222c410850b07fe360a010d233023e176c01084e300d619b41ef8201185d01ae37985db023e008427183c725e6090c6d840218de6090c6cf857300d619b46c380211b6e0dcc33f8db880d719dc77c40218bb61c5c448885d0cda36dc1a38db30042047c1ee888b1066528c6c3849f06e619ec0358da508aa12c421f924d065a4702035c5d9023e0f7425c8213280e1ba41f1806b005e4ab47d94573924636c2121c5db048619b410084658cee1662100c6f30e2e224c42488910eaa222c400818908ca269c6c189a51b16080425187df0d861b2c2df85731249119608f86f32aca12740e881a3010e11a423283c7087e21a4a038c2d095236ac938864b06e5249634192d284871bcc2ed87171126212408f89231b4246543388dbd09461f7c2df82430ad207446d381a3280e181c9fa49238de6176c38b888b109e17449529541078e21a4254859924e219dc6134921878e043c271491b98560d8c5d6490f8a6e0f1c9538902921b0d84887490ba1fa2a6216cc2d917a5242616e8bac920b27544d7490386ba28b2480cc130a16304247fd541188523f61b28a3a91f31bcc2e888f91d8a550461348f9aa822c4247bcabf0a7a08a45b741039856309c0818c2891eb08ac18c8b1307fe2c5244fc89f0d85178e2f190ac91e7359c2858d228fe71fcc619478d8cfa08222d1c5a30f1923be54d8c3091a7234c1ae88ee91e3025406745ab98ce550461f45858a8a5092074c5d901d114462988510892f18ec2c241df81c6077a09cc70b0271084e0158212845f3dbc24b41b1855a08ba07dc1b101f50afe16982be856b16ac80941df835a077a105c2b504150d1e37d834691df5504afa867718791ec68da91bd081e4722368d1530da24a72098c71502611ebe3d888728d7b025c0d1444d889a1d022edc5db0cea1eba2edc5db0c22190c10a412f825e1af246fcb7306b2304a46bcc6706ba3682469cfef18ad1ebe2ed87ae918323046888c3691830d54a5b48b99b620d7463f48af8152342c453c35718612296255843b1115228e6d083ff1b291e5e33f8796809b02dc026489d80561142442c6f315e116262c48885147d226e571853115b922161ac8a5691030d94523487b8a62149c6324841946e0d6c56b483d86ca0d5c543482f8de21bcc66c472f8dce1b84a61872e814b41c4052480598fe14c462b47f386ae0d7468647eb8de61bbc67a47c986ae0d7468547c39a9a15ac69f45db8ce2176a3bdd15b11011d5e37991a48e3f1cec38f44b38dde12ca388c36306b2306a383c4ad291d1c161b2836314691aae8cc8c588d3b1a7451a8363146d1a761b2836715711a5e1b38ba68c63347c69f90871a99186698294428c2f185c1ac835716d5185e5c3836317e918566c7836b1a51177e679853119a9176e33686110c7a0cf619e85c798360d645bd45998fe61dec8eb8b6e882b122420a458986ce0d6c5b64279861a09e2259c6f10de6336a201c43f27d5085610a83f0880330241ab8cb687e32e041ac8c2080eb01d449a8f4f084a3d721edd5731e7210848db43c18ad2552a1c3c3b907cd09ee3e4827b06ce29aa1bfc2f10d990df62998d94867b0d5c1b18b9c86772b2c1b18ae482ab05540ad83a68667165406743318c82558a029c04f00a6068a17cc1e5034509ee1b187c884a72df41ac8c1c848f0d8c1ab8b9e842b0d8c95f40598c8e071c02c41f9819207ae05b82fe838f19d43084165867a)) (q (ReplayFast.packedGroup 6 0x1a5e3c7869715211e3e1ac835b14a51a460db86908d7b1af43f2465d909e2084419865c8607131495640bf810601fc05980bf06051dd61f281228e6b14eca0046bd8ff637143fd878e8acb36346e1843f1b59144e40487090a261aa42ad82770d020e7435e455b8b3e156c94280ce8a271cf439f859d0ab64a143ae43bba306062436f87390e6a15948f3922d0a2606540cc82bd21ba400c06a83ba8c1f1dd430748858d4e1a9406746e98dd22cd23bac77506b22212307cb0b15fa2c14581860f15f521ee43d8d5a913b2114439832890f71b2c6ae46e9912621244488755167a0ca459044ad906615fc374843b095a21ec59c8b330a9e1fda32ec87b0cba2d3c592933b169922165658ac1158605e456248838b2a1b7439c931305320c1400c944e90f72cc459d8b21210e2cca436cb09160e2bec5818b010fbf17543ef485f96122c1c57d8b0b15fa2c0457f843f0a4e1fda42acafd1606163c57d48098706566223fc5dd0d4611fcaa143258de60c3419247f39abe34946b485111a691f7e33e843f09423cea2bac43f0ae91efe65a8caf19561e34659478f85ba2ed23c2cb0d1af618e46b5449b9a56126c68c47758de22212398c5db19ee33446768511198d1ba62e885d516b115fe59d8b5b16562d8c2bf8b468da3176c4798d328aeb25fc2f3844887ff17541ff85748d972d9c8dd84488d5b34cc6b38d231ade15fc6a1465796162c0c5848b070f1a2bea256c4ad2a6513a632b8717111613a4256850b10fe173c69044e99a6213a469546579a5a34ec0bc8d1a89d312c4a83432789d20c9a2b5c43f0ad6195a349c58b211205842e146538eea0ea21b0cd9906c22aaa2f1d11909a517169dd8742898717146f54499891e1cf21bac4c30bc5022e5e58dc701162aaa0e2c89d2b6106160c281c513ed0dc6247849886d70f3c1ea8aa681ff03fc29385311a79081e1b582071105097e066825e86db0db41ba83711a010db6655836d1975192e066907a86d7358c6dc836b19e50c0616283008c075794af3412382464c3c30191f9082e47ca091c809024647dc20c91ee8c07108c208920a8bd717ac3018e0a8c1f18d42884603879e0f546f145eb87a20f546e345e9a66a39422ecd53526a2194a2e2c3d71c2516fe25588ca8b5727141534593a33a457c13091228a6f011c92b451f87a20f545dc4321a0ce469c19091448287050c28f451587ca01d20a1c1430a29144e90e8513230510a62c98537086a10a42178f528983177435684c1005d164e29b85930856108c7b845939eb210c48fc43eb80560faa29bc5370b2610942138f748b273db421692208aab1554783458780ae0fa22b9c5730bf617f48df4573a28217e48a64461a39246d42308fe48aab45042a8c41b228914de8fe91f708663d52164d31f28660ea2133c2c911f63bf41339100859344e416490e88a5b14b456785d5159914b65698ac5157a2aec56184b3114a1c5a289c64f2459086642f949880eb01d410c43cd879a144c21984251e65144e79f842723690f6e1ed8512895f17ac25788ad1e7104be097922d233e1afc91045139e7e472420d91bc852f35f414b916289a32cbc21f8b52899f215c40f44b5893a37aa257c967081e3cca239c2c50d610ffe1b488cf0c050f868df914d0bfa47521efc15126450f661ea94ed13ad0f368e48f39085a46c218fc693063e4bf2147d01d051d07ae1d583a728460b0c0f543c5a7c211ca1e0c3e104110e46386841286a31bc4376954680434a54010400980120d445fb835719510df66568caf19621444655435186ba0d545fa434b82b6050418cc4bf0e160e42187c6d509a5002600488468437144cad941d78942082426888670d96570415881ad25a505e6293850a82e30b84783400980121662054c53b06a1002633b800880870d9454b400981520f140048043015205c40f895970a7e1bcc2ed921517660c3c38c417181520f1402180a9001214fc37985db03e2565c2e2856902e21c64444924511da48520b8c66d0de62ea49789194815319d42ed8009008602a43798719111605e4338853f260e21b41ae86f30e3222249228171189e1cc462541718de61c6444492451116213c99d81710e62323a0bcc84f252a243a0b8c6f30e32222c427933b29f902a60bc80a9043605c43c286f30bb61efa0bcc0430152002437985db02f219b438c853f03e251fc445882110c2075c18c830f1b1e366c3078dae8633365c6c5860f1b550c3e4449245078253420ebd3c50b0e12fc0eb90c71f79075e9e288c129ca1fca0bcc0a90de605e46c495f51b0105e602181f10152002429f86f30bb60f949788d9506fa0f3c2e2858708a617a46d340a98086002429b83c7252a176c8f281708087010c1e280430152002494a91590a623be2021c179051602a400485db0436010c1b0835d06aa2434298878503ae19d453241d78de61c644458861109e22dc2f285d1254a52641ef83d9079a0c3a021c179008605c633a88ee808705e4054890b0a621e1429085db0de61c644458171254a0f1ca0b804282e30d5c51e404384360f34427949900860a2c47e8861106629644978c2d087e0c6425a8171249905e60548009252a05e41ae8355182614c460c41798152002494a85db0cea1bcc47087190ba2222c42781d70a6205e46c341d798523b6c58940a98b32) (ReplayFast.packedGroup 6 0x3112231cd5928fa359a082c463263222249228021180631fc285833b252a306c0828c668a1700842318c7f04ca24fc49e9319112621244488755072a201419d81890ce2075c647446384ca00843388c8f11da0aca19dc02113950996132861884eb0f5c81b850a84cb12c4132833b04ea0d8c403851f00b20d8c98c8893109222443fe888b1002213c23184371591118e02c84628a3f01642c283630fca1c14231d3191116213c11588e284eb0cec1328059263222443db888b109e1bb4258851f0ace118c56d822913e2526c036866518960b7413a84271cf1118e02c93191126212444887fd111620044278463086e2b8a231c05908c5159e44d833a8a3f016498c8893109222443fe888b1002213c5b8889b16f210de37f84368677099402c9319111612c4010833b06c6228c02c83632632222c427851e8677016498c888b109e1bb42b3833b0ada2b6c2c78adc8adb016498c888b06b2213c4f88c1307ae23e219dc56700b24c64445833b0452221a2b3cb710ace2dca258c0212546008438842658bb6184430c80210d3a0cf4376826506c64954036856d188612c43ee8665189515b619e8463a632222c427952684cb2204010869d11de0cf498c888b100223cc13287ac886f14d4990849d07a255042b6857108c64d9c21b4265a72e021c13248f3aada2de2477c69d004223bc8ee88f32a3254b4288911a91e72f9c5e08511179923be010869d067a23bc1b188f906c61bb498c888b06b2213c2c78c128d1b0b7434648ef80424c64445884f0dda55bc2c78881900e2dc22c7c58f07ae06bc2f7469d9102008444d8ad506774c64445869d0676228c1b18add15b623ec93448a3909e2b0455c8ac304370f5c10d46d58daa56ca440c88111de1514a1288a306c64c92451c545284a228a477c8810042477447988ef13e254641eb952c91e72e3c5e08bcd0de614cc28548ef90a62244470c71906c6273a443c84f06c6221c2f748a3a612294a440c881113716143d6488180424c64445884f11021c441b189f1110f549c1ea8c3c91034a8c98c888b109e2204299906491032dcc28fc22b0a3e17ba1dcc3b903ba0fa2437c53526411f6e2e986b68f630ac4a9e4065835e0194298889b06c62b0a032c1af045208ac032464d82ee162602284c782ae068a1d2c25d059a0e921e1c2d107510c5618a83c286cf01d40b187b0804319d401041dd823a221a010c0210b3105b625b853b098d04c61a1937080430084098839306cd04c633a81dd0a420d9c33694250cce00842ed816d0e2a04c47018e0903de0e321b3c67503ba0d9c02d858882db0d0c08f81ef272e01140b6458990de077601081dd072623820eec67503b914fe996806c83bb19b433381dd05a6176c10a86192a6214de3ed806c84f723bc036416b83fa04dc326853f0a6e05aa0eec27b03ba4dc213dc67503ba19b433380210bb60e941c0827b110216223dfc34312210e8e0fe8343074519360fe853f026e05a2200c0ff06b204b213fc3810e1a09fa0eec3430041062e20087df06ae1efa010c6750c2e19d4010861080d731e46258c5d0c9a01b2010c1dd004201ac33a85352ad901ae01086670cda07742ed86750de61c5c449884911221d541b18215265255b4365806b11e6201a035c6f30e2e22443aa88a3178201ac5c9402191c200840c548d386ae357a0c5c67503151fee1ab80fe831707742ed866703161fec1ab83632ada2e5429888d28ff719b410a418b8ff62384333800903ba0d8c0fb85db11f61bcc38b888b104220cc994818b100e1934452c35717311fee0ee83630ff619b433381dd0bb608544698521025a119433385db03ba19b43798215292a229499448d38de64ca436587171122224c3aa884911a6201cab688f3848e237e384832891a71bcc38b88a5900e22443aa956d114751f430c47fb83ba0d8c4708667001216cc0ee85db0ff600241ab861911da2e823fdc66d257e07723edc3632651077633a88df0cda1bcc2ed88f30fb61fec258849f03ba22923edc66d11be23cc2ed87db16e2310c62587dd89461f723edc5db0de6199c33688df11e61f6c03682150d96176c38b8893109222443aa88a329be0ca438488d291e7008447048df8cea199c036866d0de6176c46f87db07e21b2c1298709015a23e4a4a84a11122224c73c875510920b7403283288fb701b43ed87191122085430c875528d651f45bc48df8cda199c03688e100121bcc2ed88f311be23ee290942491bf176c38b888b1066208447081f70b66237c47ccb7106b2304246fc8f50c9a237a47acb7706b2305a479c00900da186447683f091df31741c68c608c9b520c326928e8fb72dc4625946b189d02b60568b78864f1f6c19348cf919e2fea470c8e106ae0d8c1b28675148123b60fe838c91c319d42c448d38cea2df2467c36514e9232e1b2835714e121be299886e8fbf30046048bf9180a01b43ef8bfe916f1b2c3468c46915b32143658c808f1b2b6c575806d0f1a2b9a454c35714711f963f28a44914b14d45bc48a3990a2de4621849f0fb90046aca80108f5b1eb42c44881949a0d941b183a514a60da474d486f910229723fdc535190912c629a8c4286cf14d41b38a4906c6298a1b3c36706ca2de221dcc9718f231b460485d5096210ec61047e586ce0d945b840d390de034a3c7c14f1151))) (q (q (ReplayFast.packedGroup 6 0x174c0de8246808b008408285db02ea0134049812d02a60dec39e870b0089094e30882478ba61f6c95a9012808b174c30880210bb605d419e81ef008a08ac88681bd87361932022c5db02ea07bc0268189072a094c9cb80ad008a06f20a9c8c307060e148228045119a16f42c2848325561452096cffd0e7e4f343a181f927b6169c4419044812701340108679004204142ed8175009a054c123833d2be206241ca81ef01261ce41dc825306c6183c096822b06ae274c95f849b172a2e4c367817884a74fb438c889111261d54424856705d60d64495892901fe30640eb8c108127230c1c1837b0e7a554c2e986df0dc21b742af865b0896087c3ae834f0126047417c4247820a00842ed8175009a054c7fe873f0e121b743a195f103de521c123811f02b635f43ba42478346067414c81250cc5054ea49858b0e860e0c3e086e4809b04142ed8175072619c413281050bb605d41bf867b0d321a6c258804d0966185c3088719048e2244036825310ba13d2026c699009a1a6c363869f0bb6054c05b92950c26148c3d486110eae0cea026c6990d361b1c34f85db009a187430982f103e61cdc39d83ab07fe12cc308824706750ffeadb84bf08ca431c2d7437f84ca00842ed81750cca0dfc25883ff0a7e0d8c1ab956d174245fc21b453fa7da01b42e8861711f202b4308925516da2dd45bb830d0ad50ffe2ed929507fe148e1b183572ada2e4c2888b9487ff01b417586172a3a18421bfc1050042176c13286652be20dfca578569067a0ffc24b8610877312e41dc8868892f08ac1b183572ada2e8421bc38f172d0dfe08282650cca12c41bf82470c210dfe1bf856907ff23e424b80ac86ff176c30895f109660cee036861704a61c6492a889111122db442e87d907fd099608285db02ea0994a49871f11990996a498265070a23342ca837e82eb041429f81750676236c35d4175820a14fc46484370c8605d4291822b0cf60d5c8dc836513d6051c5448a7d0d4608243d789be8a47041421b853f119205d433d854313d648fc44885230261150e4a986ba82eb190c082853f119219ec3fc8381086e1eb405581750daa08ac1ab91b906ca2a2445f88090a851b5636a86f101e91b5638c888b1122051c43081310eaa19ac4c0806c8c87041429f8021107a190a343cd591ad2082468f464392821aea29fc4630c86232c3d6853f0c8608ac37986868c87190c29f863d8c7a01b437987191116213caa081308acf159c62543298a620ca2343c7191116213ca4c866b137d190e5fa835b14a918f633587ac8a870cc4067453f8042142e41e89ca890f1d0c2ca85970c824d7a231c33b108110de33887ac86770d944544247845646e412342eb96f22dc42888b7284cb1d0c2ca859705e24d7a100cb6b16da2df45ba8b73061a173c100421b9702302464b84872351080629382ea820b099410081050c6a18f43388164820b00841328201020a19c419c86432679080608280210436142c100843706761fbc70a822b06ae14fc6b1838f252a352219dc20104360414231833a897739c42888e10840310dc25d80210402099225dc4370676086c08284bb06ae150c69c446389760d5c6b185111a7110de10d810506a30d941ab8a908677086c08280210fdd086e082826505160e5401093191116213c19d821b0a160d4423184370d0e4c6444887551116213c34e84a128fa4c541ab822b0bde07fc1e3810f09c6501c290882d1aa110de21b8463a632222c42788d306ae2c0c50e8d5c86a34cf41a8931911221d541ab8462886f555c98c8893109222443fe888b1002213c21b435186ae347a10dc35104ca0084100835103ee0cec98c888b109e0414132828b072a1b54285870504361a1a382c70516760e3459e470586ae08aca4c8d328dab0d440fb833b020a008428583571ad20e346b3469da632222c376821b06ae215476d8d328adb0d5c68d4351a632224c42488910eaa222c4278105072a00842b6833b06a220f41b2835713d6051c45e8a3914fa08ac2f781ff078e043c45d81d70a561cd454046878d0e0d5c11594991a451a1e98c8889248a22443aa86ed165a2cac47588e728324ff4606867f113d086e427821a8adb0cec082802100b60d4641e83510a3f0d5c1b28a7c86a34c64445884f06ca0d5c0a389e914721f141eb86d4820b0414132802119262bbc627863d0a3e15b4644851118c206244ac895d072a4a541a88c710e3214ac44888930eaa212433881d7194915b628f81050042324c577863d189e324c3928c610a870f5c47d85428a3f0414111ca6f06b63092082c5db020a4c6444887550676088c285806d0a3e2b6c6218c4b0cfe3fca28fd3191116213caa0450b8cd60992111c265020a4c64445884f044619acaa0806c84470994082822303ee0cec28f8c4a867719c41324223a632222492288910eaa222c430884f0dda0a2c19d866b00da5264338850b15b624cc52d8c431896088c1ad8c0d04fa4ff4343856c8a17213c03692a70ba2142a2c7cc1d06b6299a2b6c57705ca1eaa2b3cc850a22317219dc6710cd60cec036450b90c2051c33f81ce867723b40a3413194b60d6c60841058bb609940828021188a4c6444887550676142c63f8131191e51f4159413185ea04c2285c33b004207dc2858c8f0a3f0e34159450b85ea1efa082c021020a) (ReplayFast.packedGroup 6 0x1952098c5e50261054e92989d30de6177a098c13102a6147a098c13102a7176c0b3836502ce046c110835b02d6494c2e8815300d905ae3798bf482cf176c08d822102d6232c37981670e3105ae2ed863d14a9059e445884f11c5054e3358234829f1bc40bc412d87ae134a08dc037138d0416558836518fd03fe445889110c21d540e740ad82d62442050d56d01590266059833080f7068417c404d857a1052022c6f7069900de08285db02ea0e4c08285db02ea0114050804d28ba00dc04c839b05e61cec0c4872b072a15340a9847523a2432c8e481ad0b6e160c0ef404d8142041401b873b0e6e0e0c02285db02ea225403d86a30d5218bc28281f3012a04b410981a3054e16ac1ff88cd021e056c0ab82c7095201340bb813c809b013408285db0e3a099c44587830dd101ee01081050bb605d40228895014200dc39d8737070a0da4145804d072a56f403d82130d02221424788cd01fe47448c7914b2026470c8e48061055a0594436807d06ae1f3419287de81ff028408280370e7600842ed81750e6e011444a804d00f6084c34088cd070a221424995bd03120e5410d80ff09661c644458891029e1d540c581d7048d03fe28a814b02c6145a03dc73b070619ac358848f09264fd40f783ab0236145201bc5db02ea0114050807b006e517404cc2a301d501ae3859516806f008408285db02ea0114050807b070a00dc10d9370806f008408285db02ea011444a80a100f6084c317803705960b6c04c806b26e1026637993ed06ae0df2035c0a1073a008408285db02ea011401b8383112a01ec109862f0e1252b433582db059602642b4871900d6222c09e865c81330c0c12b406b804204142ed804d02ea011444a80a100f6084c317803705960b6c38c888b10662084335839d01d6026404394ad0922114c2b4870908ea08bc2e6823102320a540ce816f030e01ac07f806d03c6059c5ff843f17f1059e01085db0e32222c41980ff11121f641ce816702c606f207fc35701fe09520dec7e1109e008408283690bb601b40de830d06460d4c0f1864f0b1a0984a4c877b2251078e41988010aae31049f58c7282cf008408285db0e3222243ec888b10661f841b4817503120e5475d823f02ce148412a806d04a606f42c681e3064a0b940d492bc84ab0d5c76286310da1094e1b4806d037a0c3419183530c9e23520decc171826306c2648c1080d71fcc6fa835700d500de03d8105014200842ed8175009a011433583850ba600dc10d901323aa06f40b2421b873a4e5c08f92990132562425e802b07d2138201bc0a10ba6013401081050bb605d4022807b0cd62254109862f006e094c2b485a1092212cc38c888b1122053c3aa818b048e404c0bb821b0b26058c35f812f082e485a129c07b004204142ed81750142011444a82130c5e01342e980370cd606241ca873d0dd61c2c38c888b11221d540c5814f048e075c809424790be04f425641d78e32224c42488910eaa00840bb814b02c61ed40eb8357061203fc274887b0f8648aa0ebc06d115a1b2c4a286ab03ae311a0a7c7f31aea0d5c21d4037831216c40fb92f50b2a57ac0a782b502c60f9410e911720de3d6401b90d2842707cc04a80eb833e068c07e958880f704140508385008a176c0ba95f10cd6084c09d80eb05e6517403d94ad0b3a054ea40862e80f751741cd828b0312174c36387b5219644348a591d520d6190415d81a908ea0a6c15191791fca01ec01d80d526ad03ae08285db02ea02841c18045112a03ac38494ad0b3a18bc141809507f616aa075c1050bb605d4022804d014216cc33595f10ba612cc07584b902a61c6444887550cae0d5c3c68ae282a7404c0bb8163252504b604a939681d70414af880a10ba6013401085db02ea011444a85b30cd603ac317859d0e7a1b7c2af843d218e04b40b2813d0afe1fdc3ad412da02605dc08dc1630ee903ae05d81f3012a23941d582a72afe056c0ab811d005a10341f680de814301140268021020a176c0ba8ffd05a60bcc176812d02a619ec075825301421c2413b82470bb6046c379837d0e6209542d1835727d909564b7896912e613244b2411b8bb6046a050c12d020a00842ed8175009a01147fe82ed02a603ac33d82d30142091c375811a84a7094c13b86a90b3e1a2c3eb948684a71ac4050848f092a1b7c2af40eb9ffa0bb4a4985bd0a8a03ac1f2868b09260d9a0a9c04d025a04142ed81751ffa0b4c39f86eb0e12054c0b2858d037b4c5433e875a82a7041401085db02ea01147fe82ed037a054c39f8709009a1d0c2b486eb279a04b4169821b048f0a8c9cb421b8bb61c64445889110661d540c5821b06ae0c2407f86ad09d218c210dc06d087622dc45641bd8e7e1b7c3a1859f0b3a483c3454153a926121a096c66b0089046e2c687f306ae159c64740eb8b2e15f2022c04d004219e4022804d020a176c0ba86a50d461a9cade80eb0eba094c1cd811b03e61622075c045020a1a8cade804d00421a9c33d85db02ea3ff416982ff01d64e5c049812d0c2e1bcc2c687f306ae086a096c2550b1a2b42049d42502aa5382022c04d004219e408280210bb605d40268093025a01140a98385037a169c9ed84830c2207bc1d585d30c9906f608285db02ea0134049812d008a0e0c12381bd0c21091e2ee847f2a86563c22741bd83de)) (q (ReplayFast.packedGroup 6 0x5ec0ac8f07056a0a6c89f417b856a44fc8a3817b08563c1a15ac2b522820af40ac85511e0d0af615a9141228e0af420f8f06857b01540738072856b0ad402a876f076a135a15ad145056a0af48a3417b81ce05ea15ec0e7084610c489f8f0700aa01ca15ac4d9227e45140ac82af884e3c1a0bbc75902ed0aae8a286c12295039e8a280e7228e049e217914a81cf451405d80b3056a452c21984251e0e44fc07780e701da012c1da93e111a244d47e690c3080e139428184f922921b042db81ad20ba017c15582b1229a18249de8689024d0aae8a2847b00ee03443a9926f08b211742a6851d2285049e15782ab227a44b495d86a3024d0aee0c892d52b450ad68a291410832452a153c14d20b90a6e216914a853310d48a5428383464f4213dc5ed104e0c3a13acb5d16ae2d1413a8843248a1e5c3358b5a84eb2d745ab8b450ae219dc594852910cd059e0b38c90831b06347f2426584ca576a133c2350cd200da132c26528a24d345c1426596be51445f54261844200da12ac5db14fd094e2ed93fc817b528c05e424baa9a2bb20d8c20504c206c4156824a849f08140d882612bd1046608c853d1862089c5d842478cde19c42f28235006e166210dc0650011029610d80a51c6908fe1eb863908ad08f632293c884631ccc202422f99720d5c605422586ba330a111c6270b9e181210dc0a50bd1084e2e095b10ac1078e0f18ac5162a0b7c5a441e383c624246d14201802a0faa0f1c2e305b1075e2e995bd2511073e3398020834315c42dd94291e59067e92784bc82e701b4115817282f3223c563822916ed05ce036822d159d05ae0b98c7a82ab18940aa41679946188464c41418a4a05020aac4ab0a4a4a720a9c7e318460d94547414382862e0c1ac8c2282870d8c220414189561bec36d413d845a0f6209ccdc506ba328a099c49d24f504c691884b51ce5043609b88c907024abc19b810d2ace4a02097c3fd223904662f288f681bf19dc150811a80f31b3ca1340658bb604c403c80652be604c40f7806502621c9403c866900f219bc08c817901be14dc30c81672b9a19fc28640df826201e4032811f0e5a037a08cc13103de046208ec13309310466098806500f204641d4866f03f2037a08cc13100ca01e41c280df823e4e5c0ce8471097a1382032c0790cee04c40f7806481bb124424987428137039406e8f3880cb04c4032809b075604f4461838502d601e433480df0346067c0a0811902ae056c95983190802068432980fd8b3a1aa4a5640df80f219a40988065027a230c1c283830bca025c238846f0eba037c0aa81390339037e032813d026201e404b875d08de11c4337866901360eac461816b01be066420080fd0b3a0684289855e81fb05ac032813d00f219bc2008131012e026c1d5866908e21d7406f92e501fa11d411e85e5046a0e54ac48029286643748c1907d224e467c08e87b501c206a496040fd8e2a152a06fc131033a2654087815702a60854097849301bd026e032813d026201e49e59285070a025c0d180fd256603bc1cd809b2b6e11ac1e6409b826201e404d8065027a4f2c9428385012e068c07e92b3021e19bc9ed866905a6230c1c1816b02a6068438e87090462224410a87551ece19eca56855b0aba0f1430f41398e16168c09c81430dc61b9c0e7813f09f6037a0e7c3670a2d0556adb82cb0e9e50841ba413d80ca05ac09880790752055404b86690cde0bfc40482c5279a068409e849707c506860d083630316494403641a189661c5429684970401062e114861082ab04c403c8065074e17940b5823507520b4c0d1819f021e055408c86692b1619bc0fc92b30696054c38e88910eaa0854362867b0e861cfc2ae83bb224d05e698c871d0e321bcc0bc417783be1a12032c0790cee01920a9cdf5027a1b4c1f140658342062c0a98537042a01941b494570c3101960b5818b02a6085429b871502ee0194445931911c220ea032c5e5109e0194a4c41778ba21c744e9850d0cfe2e1208ec17702c6449c8b28261233d026e08e809a837b1fec1f141a183de04c20b5c07902d604c4a4988cd0b1616542cb8591208a025c067880908160b84238807482d701e433b8153072a06841b1818b06ae05aa0d0c153026207dc4e7818b00da57d413d418b8cd201e20b5cba102d62e9a0a9c66f00f304c42f28037030e01e4152939680f3062c01b8221043601e4a168357049e084c2f287f306fa1bcc92994590ba20f5c69940798bca00dc110818724a2075c1ab80790cd6348a03cc07903161c7444580370442075c427943106ae224c42488910eaa208410d8275037a34c446f8d2e80f300dc11081e30a42073c0a981a10262494c94a807883431b3c38c888b03fe2484acd4153839e078c10d83570426093c01b822102a6174434e81a082a729fc0a9421b83c61484a128130839f00dc11089cf24a617440e742138bca07ce335818683c7179401b8221030e1c74445884f2932075c1ab85ef0cd60f4469141df805a3aba0ebc03704421c74445884f2932073e2f282b3030d06f62f283570fe5068625d8de8831719c42f28187846a00da0bcc53519e505d61a8822282631eb433b813082d74c64445884f29321744448875510c22e8c5b6867f27fa28747d6822505ce1b0a0b3d3191116213c1b1806d0ba252641f886ed0cfe) (ReplayFast.packedGroup 6 0x157cae1916301e215bc4bd81f12b6205040ae85990cd600240054141840201d205ac58b0ade02d2078c56f0b1619b40a080f10cea0c042e241418ade162c0a085630abe06ec36f8272828319b42b7858b0282458c96784132b861b7c70686670012052434986751ae21af412e8573231d05260f880cd2b6200ac3398450828319b424786590cea162cace86a70ade00249234129860e328a093c4590235049627782ba82330c240a04109a14e063486540fb970a2d845f68227192502be05781af03aa046207ccc09048a2baa073c0fb01ce31740848c6d0a4e323c46e888b1042435407c4109991e042464288c100ca02b61a180ac821304242ed80e718ba323c2888c4b0cee2eca084c0e718ba323c03280590a2203e662586770429039e0a380e701f2323a073c0e702123214092929518da019402c85e5006e08d43358221071e01b2092c125252a31b2092c0e718960f4437881150cd62eca08ac06d0217176c952410980b6553a07dc67507e103e633a821481cf19dc1f840e3848a00d206cc62902cd028e56f822916e9027e0f4808f8b16104c16887408097097438494c2801735c4025800a80fb457c91485ff241501de8b085fd2419012eada83e0806b45148a5800b08663c1a005c1b70016023c8a3400b853205ec81280e7006a06b48a2807701c616dc7e680d9227e002c22c93dd0312076c3d0878b00fa450402582ae80fb01dc7e680d9227e039c005845900a2028c1da867507d1002e03b8fcd001601740b8400b806a45142db80e30016450c24081ad00fa05ec812809f03264e1204fc0771f9a036489f805102f6027c82e804b01f2453415881092269012e8a291410aaa105c02540f9876a4dfc281880a813f0aa401a91450b6e038c0d680e701f644d404f86b90212453407c878b0f421f3c0f040f982f6409407b80d9227e03e401a410980ee3f3406c913f00a20adc896847128c9027e0bd902501ee036489f80771f9a00d48a285b701c6002c8a18481035a129c40b881b10321e2c41f87a32b4604a410781db03c2139418e914103120e541b793e12a6e027c89e84930c9617dc8a689070e561a3a07dc17b204a03dc06c913f006a45142db80e30016450c24081ad00fa1ec48a682ab094e205c3c580f9ab46083c27285e12281036603b8fcd228a109c0b840d788be007a025c14d228d00d601a914903a245148a3817b0846105c89f9141278205a201ad149006a01dc2aa82e11f9900d60bd84fd11a2124420283bf006a138406b4035a556281427e8491080a0efc0bd88d109c2152a005d145006a44fc005804b01b213f4207914081b303e48a2404b81b2430c8a280e302f640948a481ad0b6e4ddc3ce804b01f300d489f840f24ca450206cd145006a44fc172800a809700d489f800b0f0e103c8a084fd032e452201ac00b02f6409406c8fcd006a499402581912186057c2aa40d981ce11b4a3986750c0d023e15a9144801745148a38423001644fa014c3bd09164994935802911561e6c0c14029877a122c9358d7324ca021401480150216042428c84c1123901de0bd90250322012e15e81b71e0e05ec812804b01ee417407c9097228a021c218914702920a0a005c41700164502025c127228a069429082bd078e451406c817b204a012c0af90c3029a417414d914108f201dc8a183b701f600d404740fb835200e400f909308b213c2047c085228a03642d885b7229212340929097093a017c0bd90250072039c047889701f60aa40e6913c80ef11e402f80d9007201dc22e83b1011e1ffc3b587670f021e2c3a587ed022a568c185844509da13cc2eb86da85370af40af90c3029a41740d4914502f64094468829b229249942db914308ba007a15ed145227e10948a542b5884644fa093d147024e451214dc0d902f6409401c84fd0a06452482e819701ee1e243b4877f1232023c08b913f08b2132c025938a8533057c86141b781ce13aa0cbc17b204a139428195ef20b900d60059145076e13948a0817b204a105c2aa9147009619840af853b07ce3f34861814d08b2244c82e876b0f16568a005c0e700160a6415e400b81ce452400584eb0069002e1db848b24ca06dc28e854d228a13940bd902501ce11ec14d905d0d2212942db849d0016430c7e6819727b90a6e0bd8503056a4ffc02583e6836f4994272848b01ce116423691451f9a036423d800b20ba13ac15a400b80ee05ec81280e701ee06dc3dd958105521e2400587691226430a01acf0705324994272817b204a00d484b82c708b211b48a282b51f9a036482e818f0536023a163d2652836147214cd5dd0532451a070c0e126dd0abe82e82a781ee083a06bc0e701ae13ac8a281a5858e3c1a06bd145227e0b6415382af034a44fc2d8914502f64094932914300fa11dc22d815f21860534071801f20ba3f3402f80d703120cbc9c295950f3e1e94401881d0f26129c32486830d724d148a642a785b244fc8a282a705cb109c0af8f06854f0b6489f914521860abc93282a7227e45148a1845b08ee01f407185b102f64094073805f0352007c7e6807f01ae062419793850f3e1e941548803103a033c3c984a709261a0c8a642d98b9607f40f8913f228e05ec81284cd22961ca42ed8360858f10cc8a542bd89d63c1a15ad1451e0e10c42aa8503228d0a6e9eb862282f7)))) (q (q (q (ReplayFast.packedGroup 6 0xfc48b81d90f76463c145839505520bea001c16d23a201cc0238031002a13ac3bb82e1026a007c0c48002803f46d481891cf099a3f9400f814520d656b43c488030efe253c85381bb030600a42a691c308be0ebc2408442803f46d481891cf099a3f948658281035a16d400f899d01ae1164093828b238614743949407011504d60b691d100e6011c81884eb0032005c1708fe5029a057c83587b321960a0409a8201080904d606a84e5057616dc8e44003852a05b48e88073008e40c427591b50eee4434018801900260b847f28227080e101400184e5006a01841028135239e05340af906b0f66432c07b95a3001e1e243b4877f12260f2c08b4135a21a3f942fb8035049e463c8e885210302432c0b481ad0b6a04d44ce860b22d506060f28145058a0eca0b6c073008e40c427591b50eee443400c80150026005c1708181042a08a410791bd272a143c27e94c728ee05b48358169239e17dc2fa800301ee07940f8803527020aa4a238603040a1df411589e2830340c47f281890502063c0e08181214d08a614a8073008e40c427591b50eee443401880190026005c10a820f237a101428784fd298e05b483591cf0bea000c02f80f7099a4e0455480350efa08141e48746842b124410a4227831201cc275801705c2080410ad1bd041f083c8e442138f1610448e7814d054e41aa107c4eb081e46d2100c475019a46d47f2848b0926470c8e48461075e24643b387ed088a1924144875e83ff0b840ac8fe528b60fdc81841fd80ca142a0fdc67d232d07d6380814283d316742cf82f08273417c6294057ab064ccc40f8831276215a409c8057119a03fc99988251022216c19a4057ab061564855805714d904e67f59333104a2044a75813882ef0c54228416b850a0a1c05c93d4821b0d5c0b840e9984e0d5460840bf86ae0d7468040bd80ca086c335859881530d0c08640859cd2091467740838a7619dc3858051096e19d441c874509b5015e0b58c2280a302a433b8051271214bc3284055a40248942138f7880a30144a5581370a7603a2028c0a900a20c44189805503d200ba02ac6750cee14ba028c0850cee015402b8051017a14e40d18082817b12dc41c40858622194433b80bf017a52243358895073e0e8404240bfa93e19d433881fd06261c4c25b8177017d07a61da87628107046c0a940818ada310200dc01b00fe020c04081b313f22452042c01b010a020c04081b3067e470a0f3c69b0d9907860f383a881f303e464b41db84560f5c18d87d30faa214c13d410b86ae3502051c10b0146319a085c22b0215074634a95370851073613a8b60838b1024205802d04bd06f607783aa836f0d941ab8a8881e3300c0888a7681b703c406d805b01e2036c39289c681b706dc06d81b70a4e27720dbc0f10a424c6a078c1bd01e214ac07f40f181e2086c29a81cf1c49042e1138bd081e314840858343038a06dc0789292838b047c0dbc9eb0a56036a085c10b023e271a085c599021619d40db410b8216041c0dfc35706ba3412085c5210a561bc4033835d1b6a138c1e3810a836f22e429588d6835725f479c41a5848a33120d0c5290319067e03685db2931065e25190a51f41065602c871883270b8c129418d894606820bdc19d03460b84a9193fb0a824b92070c1ab01c104ce1e7813282e3039c651412386ce048a0b3c62d078105260ab83de828318ac9174099816e026208ec5cf07ae4b2208ad2e907d10406332821681ff019c1ab809e80cf019c64286710141019e05082b3127640ec0808067190e0d1413f8c890cfe03fc63f85d102822624621406781fe31fc08080a120761c5433b806682030284080867518fd0406600903b00ca321c08a8101023a111c644411d8282310c2e8867f1311040608e8c650202310c0a0c67701410406aba85d120764cec2c0884d0a42215c306810115c5045681d80651026321a07fc09f0cea5562033cc871886019c08a8c890dda03fa08ac39313d5019e62181150cbe32041e88066822b199403685d1190e3224130825481ff03fc08a806c81ff321402c80ff0cf619fc4648c88822b19ac050406780ce321a07fc5d10c921c6407f8114823b18e4571410188923202078c1ef033e067204fd4410cea356460c814101e2358408e863b13d60404087809f03de2284a1f410186ba34241c98d632632222c08081fe828305040788d608283356408e81411832263c35d809e8283356431d8d1d07a230646b193191116213c08085ee823b3064032809e820308ac58140f1811e02d660c809f86ba3422047c3490b521c8a034c245006a007646283a48017162c005827705b61e54a4b87f52111002e84494970b16002c00e81f5032a38342b186df011e047404f401d8b16002c080856f003a113423e86df0425002e005801d8df20e442c580ab292e07c41b887f48017002c00e8069003a002ca4b869f0fe901a60df856f0cca162c20986df0abe38341c480cd0cde07c40e2401d80161994a4b858b0e821d0c36f869f0d42157c70681e92b6200ac3378450801703c400581fb0b1627f42b787430e821b7c70681bb292e2214004855f00d24eb4972843d0cf6170c5b2801d02c2578200ecd71269233f466e83470bce1762005c1fb292e162c005801d0926170c349815f07b5002e05a82cd259e104c36f8e0d0b16) (ReplayFast.packedGroup 6 0x25fc22484d0804b1c040a18675004a1c04063402580d6009438087091ae2142403b84ab207101de380870b140101ae380870d045d0096380954c80073f44001828d1fb5004e6b8813100ee01f2002c005004219cc002c02500ca0014008c677067900160098005070a07840c382a1006d00160128065067a004c0f7801100260014a4083a9074e190406e80930dbe19dc0558037012a077c03581ed0f31024e9e7874080d74acc0cd815700e9004600981ef002200940328013000a52040498099010e0274338866b0bb602dc165806b0fd619ec38c888b112220043aa80ad06ae1a1a05bc82f01b61c6c4458801106602b41ab809f06e6359a056c06718ea039c0368403188902ae14f80368133004c00280ea812f347c1ab8c44812b22c401b409380261904317809501e6004c26383aa8023004c002949303ee004404988cd0b2a190430d83a8812707dcaca40118026524c0028187013200441c19045119a025c19940118e2a004c0c3809901264b3c0fb9493000a1d0c989801129c616545b2840b208a11c4091409983ee524c1c281e1002207e2049c1f70156524c46685950e76033c04b8092804b0e4c009c013119207f2009c099004a004c08d857903be53342c38074802719dc00940258156026401280ad0d621fe40fe40ad8cd6004a055c2c507850096338801280370d8c53240138026019413440138d7623241c087f901320094009823b0236006c334866f08e5006e1a1801a8133026405580ad0cbe0e0405b9479074502de35d80ab80ca09a404cc0ad05b620240fe83810156026406780df112902b60fe83811192197ca3d80ad016e1e4454540b78e1200140c280ad00a2224c42492610ad251ec1c080590682282c1a191bd000206cc79f809f0836107c2dd40ada4c21fe400281cb026e169a002c0ad0cee02dc00281cf02361d6435d40b7839e0194002850a815b00143d64083822a501a002c0050b3e16740e781ef07260194041833d29021902041c005039e0e4c03281ef0b3a0ea41d587d70c5e0cf4472809502ae03ca002c0050cd2073c0f98005800a02dc0e7926100ca176c04186df0dd61c2c38480db0e2e222c430855f0ce210f41ab80ac8107001405b86770bb6498439e867b00ca073c0058357013e32c468f86f30e3222443aa82090ce235a2002c0b70cee498403281cf1836300c18686f300da25040058067016e176c38a850b0106315c2988717000a319c38595f1097e4f4c232848f218e1e3c28240059116315c62284ab10fe175464586710e120014073408380da02dc9308065039e19c49fa808301ce10f406d87f719161c2407e8176816f073c93080b580ca0cf2056cd691aca25fc6b3407780ee17ec2fc91548153042c63440a181ca11ec05b405181520654378805100b21c7406d80a10dde31a4a3d81068153028402c871d00a2036c0ca86f1015251ec0df40a980a2065437786f1021502860288059263206543788c7106c62f5c38e866b01b5014605480a1124e014402c9319252a1a5a050c0a900a2028402c923c8153016438e80ad015202d403385311d5102d61ab8ea90a6202d2056c0ad00b21c74290930681db14d4aba40ad80b203b4054c0ad00b21c7429093190e2a02a470440eda6323452007c295001d013614a804c81c70a5496c40e1852a21e206bc29528d9034614a874681630a5405840b7852a1de2048c3d70456076c36b86d90bda3df4096408b8e0252bc8549339140a0b0c03195a706564fdc27b84c504ad018e99c869b295e141c0314071846e52ba021c04329ba1662021c72b0ce2010a031c701295e1a6c415404380c631e41ae804280c701c409c804306ba010c03181b50c6e065c2e48066808701c402180b708aa04e40da8701063e18dc0459529012204f45ec40b797ba010e038804318f237f46d5870f02ca08ac40983d91c3d010e0218b1700e22ccc0da8701063e54a45a540438c6e01c42f281b50116417c11583d90122010c6ce8677123e15046c283e52a923692048c1b50e020c7ca9488131c2d022e0da870118a630b418f952900cd01c69fb81b480c70b8c570403f9ffe01b201ec01511e900c663c83571aa500a681a9026803f338c72680e3169900561b188a4800b224c42488910eaa0ca2001cfd1057e0a4487c400185c23f9400180b70176034407780ed2392463c00a80710062056409f801f052a432c83581a900be473c2dc8fe5000206240848263005215348e1847708ba00143cf88150ee622cc16b925c800b200c3b48443000a0242000c1a9133a0cbc000803d0f4246d43c593e109ca04aa018c00300e2005407690cb01de463c06882e11fca516c81880310502245c3b5876d0f021e2c3d180e1235600fc835816901ee06a49ec832f2b4607fc08b831d0b6213941ca84cb2a7626ec2a5403f9fca40c448b876d0f4647240a691cf271a06b48e893c1084646d200ad1bd2392005420b91ce802b0a540018071239211e403180ed219603bc8c780d105c23f940a6815920d640c40d4801523a200c40ff93d9122e0e541cb831d0ece46ac3b888d905624752018d18f1fca007e145829313f24d048864015835216dc0924003852a0b847f280730eee13ac023910d236a40c40b691d1000646f424282130ed61e8420891cf029a057c83587b321960a0407b84ef01aa)) (q (ReplayFast.packedGroup 6 0xc62af801480531664032805111160d8c42785e5030e062c334819e803f0c741b68614803b1c0499c8a0500c642a4a57869b059a0cacad3872f09ee139c24882b8800345a42c286750cee00742f58001006e0a843df401d8cea161433b83e522d207dc2d8828b03120e54338821721a6029c3d0879f0ec21da400e94e11fda0354046803b0066445c0a48f58803b0b8415282a31eb2445c03791928023004404b4001817a000200dd2e726f1000645780b50036019400e80010cee007c29a8104803f00140328ab700ca0a2c1ca83652542224c424888b10021f4408d822114ee2ac45538ff1093a21bcab2810f105a15dc2b88015155a10e4554836b0226033a000c01d0cee00dc03280050e2a00040f781df252a047c9cb86710106014c2d280a505c2085c1f480548003007433b867107ca07bc01b8715042e000421483cd0246152c0ad850109f2084411c804f034500760fe85db003a19dc0fb801f021e068c055931306d21ef44fd401f8bb6007498c888b0fa219dc00d806506ae32c41308ff0803b006c00280650fdd006e032801b0ce2171a00dc00500ca324c5728647191e07f40f7838d00da19ac13340018036015c014801f05c200040a5815d0039007e00f802982ae011c0a881bd00e5007e032801f27fe016c196401f8a66019462b866b178d006e17080090bb6086c000814b02ae05740b1801b003a14cc03e8c5729c2436200ec395200641f482490dd0072064406a81a9018a0764145879f030e1da4049401b8bb600040b1815d02ae052c004839504360b849cb93ff01b6400c83e904921ba00e40c881a90036031200ac0290102005401e93b90a42027400e943910265424aba8def06d202dc24e8045008606d200ec01f003a00f44098b41013a00f4a848349102600541e784cb010211649dc8521007e531441288210ffa211401886b9093e050406e9277140a0724721953720ce219c27791b68063020400a803102662d2a018c03d036a00c402180ac803f020400a803d013a00fc670881303de0d2466b83ab298a04cc1698825104206d43aa884500861b2405f401d803a00f401f88130692281403480a8803b00541e784cb08b200f404e803f298a20940f783490eaa0eac16980c707ca037417a8a05046a007400f8179220d037604080152362127424f8e46818f005401e803f0cda281400e8035048a08f47294081807a45a404e4015802a020433980c7007a027401f804303de0d24a84817b01d607ac0cc87b8802b00f404e81ef069225c43378015188100fea81803d807e00f422a403f86aa0d7460b403dab0600f406e80df007e0194028888b109e0164a4c867704c1037eac1803d0cd6037603285e5030e19a4028888b109e01640bc949917b6067a06cc5e504cd00f606386750079033e1fb8468818f35341ab8c74817f338c3368ce6816f50e4aba8813069250e46fc8def0cda28146fe8dfb29ba06840da40ad8cda2d3204ec09d06ae3f0a04eca8306ca305a04cc0f1199d02566bf8d7b0cfe35da049c459122501a62fb806880fb14cc0764077a9f2039a035c0bf01d1015e0b18000804b015c33580570cce01dc002802500d6015c04a87090e1601f48ca91d9029e4fa203ec6650c5101de035802500ae025403b800b0e1a1c2438587010dd635c4521807d0126199406c4093989a32446058c23061a0472012c0570cd60094002859880fb199c02b406b8cd2015e03b805700fa19dc384870d013201ac380809d16ca024c6b8870b153e35f41328235025e544204ec66f00fb1c3404c806b01261c043848d7100fa01dc005870b1486025437585eb013a031c31292c906120c5c1ec8cdc813b33e408c8e3281271c0438680990e1235c4035870b016e025202bc70d013201ac03b800b0e021c2c52187091ae2025437580570d72024c6488c7b00da30e409480d906be2e0c33b938f07de3132049c0991b7e02646b8807d0016188404e830925920f5c92386770126379a02bc0570cee02b2063c00b01320f5431285e329e2207c8d7934880af1c0438680990e1235c4035870b012a015c05bcc6f19220554036405780ee1c3404c870100161c246b8806b00fa1c2c52180950dd602b43388e891d0233f471e8e5b1bd6130c184843f2a16015c121887f276e17ec19340ad8e021c3404c9246813b089404cc005001101ae03587010cda05c433a93c280d719cc04c870100d619d45f7406b8e0201dc00580990e16290c3848d710e1a1bac0358c0b18f631342ba8aec80d71754005806b0cea2e32049c5d5061221f4432809312fd026603b800b0e021c2c52187091ae21c343758363181631ec03685d50ce6313421f8279184502563808099012a4b8a04cc67500ee002c380870d0e121c2c04a8d711486317c6698e0b0a122cfa04ac70d000a0024335915880ef1c3403b80bd012a1c3400280090cce069a04ac0770e1a02f400287c9000a1c34333800881270d742b2407d8b9e175473e40778e02009403b81710ce207d203bc7010e1a1c246b8802515da317c3858c6f1816019c316807717060b7403e8c4d012621d4362866903f5024e5768d71101e212c46384490af6324203ec62d07a61a346488875109611242bd40778e0200943848d7100ce1c2c6378c5f00ee19d4648407787a619dc626406b8612214443f886310b2) (ReplayFast.packedGroup 6 0x742000c0bd002602dc0458021000a006c00e80c700f2033c00880d90c7200040598357013e014c06a80b7002a0152008c03f016d000605b8001007e19dc0084001816a0004009c011000b19dc05b4001811a0014087805b0d7202f405b800106ae010c0f788a100a2004c01080d900f202b41eb8a31010e068a010c675016d0016002808c802b19ac04a4005816e0d5c002867501b2024433b80508027027c2508050802302dc01b804700261394008800b008a01f403189c30cea036443b85be8027016c05b803d002600f41ab8037017a0054930806526a619ec00880630016011c2d8805900fa008406285d502ce00a2010c649017a4d4c33d8025004219d406c402187ae0082012d26100be01c2010c43f25222034a9a40158022018c00580470b62016403e8569004a19ac0108707106e204433a80a52521004601e80b30022004e1ab8082802302cc05e80470b62002c034839303de047c9cb9481033a01ec008804f002a03740ee83051ffa0e0c025803128e602ec9f0806d0be60f7433385f1005e05ac10f824d0d62004a036c0bd00d24e5c03d811f009e07bc0ce801503ba0c147fe83830062011c2d8800b013a029a018c0110cea01fc303806d006101ee03480bd008e002c08f81ef033a05bc2d8809680d3028401e4047817a02dc022808b00cd01161ab803d816e02f4045866b00a2002c0238021013e02d403480c50baa19f40058047072601140b3803c80d3014405a809f012602cc02182cb1012002c02384a10cea00f4034800b01b202b41eb822b012228c4087808700f5024e384866b004201440058047013e01a4049867501b200f40568a1d109e14a444e40978156025a060c0c10842106479c40c1853a3cfa05fc6450c6e0732059d2950f9602d2053c00b0cf102961eb80d880b3019c02c8170813b02ac08080bf046a448a04bc529208101fe03f88f08117000405a408181a21d9a03cc0d9045600fc05f407780ee18943198af480ef2bdc31f8cf480e31c2439e80310d5205da00ac17d002901b62ce801480bf12fc00a405b8036033a007c05f001d00fe01f801b02e10156250820910e201e4439403f80aa19d401f80d880b3128403e40558cee01f201fc637093e00fc1e88457006f19ac010400b80364fdc00d87010e461c84336866f07ca002c946829702c601d2012c59b00290076028835700f9002e00581e6803719c405b400b80e252bc012800b03d21674300801a80170094038867100160bc400dc01d0139002e33794af0cca114c33880250cda15a4384869b0016070c248882b09ce4ab401b808b002a008400d8076806f1c2485483810a360b2200dc0d907a210fc02a94910186127404b8083006e006c116911e80ab019c02a806d045a53ba012c0c1016642a4338875d0b31002e33785c9001601f433883630101002e332805b004a172433680d90016005422c80210ba210fc06d80a701be1cf42b48553106a20dc407882310222194a4580a511d2119c9489455085e0a44338933300b1037e2e4800b002a008421f866d01b219ec34d9535018a218c40786fe81b71724010866d01b254bc96780db018a19ec312821880b71724338805b0139036e01085e500164b3ca978927002a19ec06286250ce219bc05283ef00fa08b4040407781b601da046c357007901b6046908700d903760bf801481b70d7403e4005800a557206cc00503a5025600280948027001400940d5800a55da067c0050669031e002824a818b00146b840bf800a099205ec0051a2502de0028142816b00140a940ad800a1e12055c0050261029e0028a42814b00142f540a1800a1f8a04ec005248d025e0028df6812700146a3408d800a38aa041c00518dd02060028bbe80fb00146264077800a3632036c0051bbd01a60028c2280cb00146054063800a317a02cc005179501560028be480a700146bf4051800a349a023c0051af501160028cb88087001469b403f800a329a01ec005161900de0028bd4805300145764021800a137c6bb401189720052002c1cf00520cf43358004801306dc2c74005801219cc00240098042001600280290a150016014800500da0d5c6b34005806e00f40048005007e176c98c88910eaa00a402183571ad2004404f4043a63222443aa80290e2a05c40338011a8fa004201fc5db005207dc000803f09be0e343e34005805200143f8403f8052359c6b4946b17390026002802929fe00dc01e8009005201dc0c9932e80131bb401e800900a2222492288910eaa0c7401485db006e36ec4d88dbd04a65124a0c93c705aa06e405087e906ee0d5401488a6807b19c4014833c800b073c0028029115d00de0148037038e0ce201bc029038e2b92019c6710c2100a601b8221008600cc014866b00da00a43358d0e806702f4028888b109e55040194037817a0144445884f00b2238c019c03f008a0194028888b109e011c31a8033006e0884a4c803c809f501c00a404780661c54123810d1a490116019806a808700cc01b403f8cd600a201ec4df1a4500ce33b8029848e16640328051111249144458861109e016418e8005072a00a4019803d0ba252645c286ed0cfe303413e94192a6a15a40dc820b087a1d34254854f006100f62cc80650686166401e80d902e500f62f2859900ca08d402c910c806700a45d1835701cd))) (q (q (ReplayFast.packedGroup 5 0x124c8b1864b2ac2226413591c8801b001c00580bb0eee0302005c001009e150400a840b236e0304000804f0a82006c0118015081646dc336803500c205340ac82e102be0064833902d1fc20034864918b01ee00e40d482ad0016003c1f983f501c1002e000804f029a419c0af90c90352056481682e11fc200e40c880070092006c2a08015006a080c119828b27b226741248241001602a2007c0e307f2003a011c001003600d40308007009e15042a392eb03be08d48d88405051646dc25783ad029a0564170815f0092419c8168fe1219208e407b8041122e080c040401b800200fc0038023009e3ce400d80272572462c04d85f700ba08342a4854104ae50cc06480cd05520b3c8d392890b5a472c8e39561091206e4026889901620b8c3f38c3b06f1009ea81800080370004a81886a803300fc17e828b05c201447f04007807e001c3368019231619d417e40198032442c13791c880330004003866d140a19d400c400b807e19b40b2800b01110066000803f02ca013c2a4854105fa462c0f18baf00162b3416f8b1c8017000402785410a420ff40c691b7052e2262003c0070c22000401f910b000e006479c804f0a9206bc2a081ab014609b401a918b05820bf417d800b111a012c07d4019800200fc027854902b20b840af90c9034602ba003d10b009e0a2c00c918b000e3f8400d8f39029a05640af9067205a43240d483990e91006e1368028800f0a2c1708f3904da001c0b28001009e15242a089bb017e4722003c0011e7201bc3b2875104da026c35c8a05000e0ba48bb82ad28ea00d200cc01905463f8200cc0010516442c02785410076014c50282f705de006c0a6815902be13fc0399067205a43248d88017003203dc48b825908121d9c01a91b7075a035a00dc001009e15042a38f39005206ac01a8259005a009c00d40538516442c0288f39005209c48e440298002013c2a3802908b2034a028c03f009e05340ac815f0d5e5714833902d21920b0c19093d8809f00043938001238a013c0288f39085646c4a3b953680a3000401f804f24b6014c01a80552216014418e805908161024065864b005604ec1904059a8ee000202ac001009e51dc20580bb0eed014e0009477294e0712028c2e11fc2014407781b123150146000804f00e60064a3b8408809f46dc8e2841d2391012e2b891c6808f15040004045807e271a021cea9007f023c000403d87fa569201bc9bb000100c61ea828e805f1bd437b80a880530f9410e91b0804b101c25740218002002c0eb80f900690076251849f164d006e20484ae802b281400040139e624414136918880231ca4000400582ae) (ReplayFast.packedGroup 4 0x240ac815f002d007600384a300da094200cc0190042007425181a51bb900860b28de5048a332200cc49d093e02140b2401785c2068a004c011001e0024336814700e6001c25189ea801301cc00a8059002e118c010803713ba00a400c84ab001214242854029802214840338029005e272c1ea84d5103e491441480f5002214849bd8571007a00e2014cc9b18e2324c12286fd07fa50bc26782228043004429088cf1196019c6028bfd14aa00a4601803103aa008486b8174802f0054087801708c600d4008803b119e026403b83d500ae46d497586b6807709142c7835d0075005e039825d04b602e402d80171429007600e8006803f127400f403b8086044401d401f803e01a4665401f807e007a03dc03f108d01ae01f806a80f300fc08140018d6a0002039d383000101c60eb800080df5074000406d807e081a034c03f06d9019614b800080c700fc4574061807e230202fc03f0b31017601f812080b700fc3d34055807e22d2029c03f1a2901468b18000809f256c000404d8b520002025c72100010126381800080831c04000403b807e2a7201cc03f186500a601f8bf6804700fc17e401b807e2be200cc03f037d003e2a38000801b4a34000400b807e0e2a003c0012a06000401f801b006a001c00580bb0eee3ce400691b70922)) (q (ReplayFast.packedGroup 3 0x1b7c024800309b90016338805e80070014001401182c6000a005c16100050026354849100a1000e0378011008e000c00a800907b6000c0a6801080131024205802b019604ea003c67700bd000e00a800900e6000c003803300e6002400180070cda002c0ef866d0b0e004400984ae801701cc0048003000e19b400586b68027011c204400b84ba096c066802d27120092003c007003200d403885d3118a56f4435801d02ca004c00f806c800701cc337800b00ba00dc001400b806e000c0b284a3000d000e004800b002e48e4462825d10d6096c33b80cd002600b42038055095e11c400140178cee008c35940098022) (q (ReplayFast.packedGroup 1 0x411f84a101fd002603c8062800f014c0038003009e002c00880270082002403a804503ba0e1a004c00d004e010403280090461000e00780b30096) (ReplayFast.packedGroup 0 0xa018402f867700060024021801b000e19ac035804d00f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29002 : (runProg 6 (evenMask 217) (s29002,get4 s29002 0) p29002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h76 h84 h90 h93 h104 h116 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u100 := (R u36 Z1818 36)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have good : Claims4 f s29002 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,Z7031,(R u1 Z5 1)⟩,⟨Z808,Z4666,(R Z7815 u116 116),Z808⟩,⟨Z1803,(R Z5320 u90 90),Z1803,Z1803⟩,⟨Z2634,Z5768,Z2634,Z2634⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3837,Z7294,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1070 u93 93),(R Z4970 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1992 7),(R Z5398 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2828,Z5860,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z422 65),(R Z4177 u84 84),Z7518,(R u65 Z422 65)⟩,⟨Z1232,(R (R Z5107 u84 84) u93 93),Z1232,Z1232⟩,⟨Z2223,(R Z5510 u93 93),Z2223,Z2223⟩,⟨(R u121 Z3045 121),(R Z6804 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z646 u93 93),Z4366,(R Z7679 u104 104),(R Z646 u93 93)⟩,⟨Z1586,(R Z5205 u90 90),Z1586,Z1586⟩,⟨Z2423,Z5598,Z2423,Z2423⟩,⟨Z3415,Z6885,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3708,(R Z7093 u116 116),(R u65 Z27 65)⟩,⟨Z864,Z4710,(R (R Z7844 u104 104) u116 116),Z864⟩,⟨(R u36 Z1828 36),(R (R Z5337 u90 90) u93 93),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2667,Z5794,Z2667,Z2667⟩⟩,⟨⟨Z295,Z3882,(R Z7354 u28 28),Z295⟩,⟨(R u118 Z1115 118),Z4990,(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨Z2044,(R Z5414 u90 90),Z2044,Z2044⟩,⟨Z2860,Z6735,Z2860,Z2860⟩⟩,⟨⟨(R u76 Z481 76),Z4240,(R Z7555 u116 116),(R u76 Z481 76)⟩,⟨Z1358,(R Z5138 u84 84),Z1358,Z1358⟩,⟨Z2242,(R Z5537 u93 93),Z2242,Z2242⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6823,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4416 u93 93),Z7729,(R (R Z703 u94 94) u110 110)⟩,⟨Z1649,(R Z5231 u93 93),Z1649,Z1649⟩,⟨Z2444,Z5619,Z2444,Z2444⟩,⟨Z3471,Z6901,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3757,(R Z7163 u104 104),(R u1 Z44 1)⟩,⟨Z919,(R Z4923 u93 93),Z919,Z919⟩,⟨Z1885,(R Z5365 u90 90),Z1885,Z1885⟩,⟨(R u36 Z2683 36),Z5817,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u71 Z326 71),Z4072,Z7412,(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z5062 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2123 121),Z5437,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2897,Z6760,Z2897,Z2897⟩⟩,⟨⟨(R u76 Z575 76),(R Z4292 u90 90),(R Z7590 u28 28),(R u76 Z575 76)⟩,⟨Z1393,(R Z5157 u84 84),Z1393,Z1393⟩,⟨(R u76 Z2278 76),(R Z5554 u93 93),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6847 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),Z4531,(R (R Z7754 u28 28) u104 104),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),Z5267,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2487,Z5642,Z2487,Z2487⟩,⟨Z3524,Z6950,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3803,(R Z7225 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,(R Z4944 u90 90),Z971,Z971⟩,⟨Z1937,(R Z5381 u90 90),Z1937,Z1937⟩,⟨Z2761,Z5839,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4136 u84 84) u93 93),(R Z7488 u116 116),(R u7 Z342 7)⟩,⟨Z1198,(R (R Z5080 u84 84) u90 90),Z1198,Z1198⟩,⟨(R (R Z2187 u110 110) u122 122),Z5481,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z2957 121),Z6782,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z591 76),Z4318,(R Z7626 u104 104),(R u76 Z591 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5182 u84 84),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5570 u93 93),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3353,Z6866,Z3353,Z3353⟩⟩,⟨⟨(R Z783 u12 12),Z4600,(R Z7787 u104 104),(R Z783 u12 12)⟩,⟨Z1756,Z5293,Z1756,Z1756⟩,⟨(R u121 Z2548 121),Z5737,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,(R (R Z6996 u28 28) u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3668,(R Z7051 u116 116),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z4680,(R Z7823 u104 104),(R u1 Z823 1)⟩,⟨(R Z1815 u100 100),(R Z5324 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2651,Z5773,Z2651,Z2651⟩⟩,⟨⟨Z263,Z3858,Z7303,Z263⟩,⟨(R Z1075 u93 93),(R Z4974 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1997 7),(R Z5402 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2834,Z5869,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z430 65),(R Z4182 u84 84),(R Z7525 u28 28),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R (R Z5111 u84 84) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2228,(R Z5514 u93 93),Z2228,Z2228⟩,⟨(R u121 Z3055 121),Z6809,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z652,(R Z4388 u93 93),(R Z7688 u28 28),Z652⟩,⟨(R Z1600 u93 93),Z5209,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2429,Z5602,Z2429,Z2429⟩,⟨Z3424,Z6889,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,Z7115,(R u65 Z31 65)⟩,⟨Z877,Z4716,(R (R Z7848 u104 104) u116 116),Z877⟩,⟨(R u36 Z1832 36),(R Z5342 u90 90),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2671,Z5799,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z305 7),Z3899,Z7367,(R u7 Z305 7)⟩,⟨Z1129,Z5015,Z1129,Z1129⟩,⟨Z2083,(R Z5418 u93 93),Z2083,Z2083⟩,⟨Z2868,(R Z6743 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4257 u90 90) u93 93),Z7563,(R Z514 u12 12)⟩,⟨Z1369,(R Z5142 u84 84),Z1369,Z1369⟩,⟨(R u36 Z2247 36),(R Z5541 u93 93),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z6833,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4434,(R Z7738 u28 28),(R u7 Z710 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5236,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2450,Z5627,Z2450,Z2450⟩,⟨Z3495,(R Z6915 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R Z7168 u116 116),(R u65 Z64 65)⟩,⟨Z932,Z4930,Z932,Z932⟩,⟨Z1897,(R Z5369 u90 90),Z1897,Z1897⟩,⟨Z2719,Z5821,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z330 71),Z4094,(R (R Z7448 u28 28) u104 104),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R Z5066 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2131,Z5461,Z2131,Z2131⟩,⟨(R (R Z2902 u54 54) u64 64),Z6766,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4298 u90 90),(R Z7594 u28 28),(R u76 Z579 76)⟩,⟨(R u76 Z1439 76),(R Z5162 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2287 76),(R Z5558 u93 93),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3319,Z6853,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z748 71),Z4542,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u71 Z748 71)⟩,⟨(R u36 Z1715 36),Z5274,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R (R Z2505 u104 104) u128 128),Z5717,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3545,Z6958,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3809,(R Z7254 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,(R Z4948 u90 90),Z977,Z977⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5385 u90 90),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 (R u118 Z2806 118) 126),Z5844,(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4146 u84 84),Z7497,(R u71 Z362 71)⟩,⟨Z1205,(R (R Z5084 u84 84) u90 90),Z1205,Z1205⟩,⟨Z2196,Z5486,Z2196,Z2196⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6790,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 Z595 76),Z4332,Z7631,(R u76 Z595 76)⟩,⟨Z1553,(R Z5190 u84 84),Z1553,Z1553⟩,⟨Z2401,(R Z5574 u93 93),Z2401,Z2401⟩,⟨Z3373,Z6871,Z3373,Z3373⟩⟩,⟨⟨Z788,Z4610,(R Z7794 u116 116),Z788⟩,⟨(R Z1761 u100 100),Z5298,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5749,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3611,Z7003,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,Z7067,(R u65 Z19 65)⟩,⟨(R u65 Z845 65),Z4692,(R Z7828 u116 116),(R u65 Z845 65)⟩,⟨(R u36 Z1820 36),(R (R Z5329 u90 90) u93 93),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2658,Z5785,Z2658,Z2658⟩⟩,⟨⟨Z270,Z3862,Z7309,Z270⟩,⟨Z1082,(R Z4978 u93 93),Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R Z5406 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2848,Z6714,Z2848,Z2848⟩⟩,⟨⟨Z459,(R Z4192 u90 90),Z7535,Z459⟩,⟨(R u121 Z1276 121),(R Z5116 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2234,(R Z5518 u93 93),Z2234,Z2234⟩,⟨(R u121 Z3059 121),(R Z6813 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z663,(R Z4399 u93 93),(R Z7696 u28 28),Z663⟩,⟨Z1604,(R Z5222 u93 93),Z1604,Z1604⟩,⟨Z2433,Z5608,Z2433,Z2433⟩,⟨Z3430,Z6893,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R (R Z7135 u28 28) u116 116),Z35⟩,⟨Z887,Z4728,Z887,Z887⟩,⟨(R u36 Z1836 36),(R Z5346 u90 90),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2675,Z5804,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z317 7),Z3947,(R Z7389 u104 104),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),Z5036,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),(R Z5425 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2874,Z6748,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z522 76),(R Z4264 u90 90),Z7572,(R u76 Z522 76)⟩,⟨Z1378,(R Z5148 u84 84),Z1378,Z1378⟩,⟨Z2254,(R Z5546 u93 93),Z2254,Z2254⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6839 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4445,(R (R Z7743 u28 28) u104 104),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z5241,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,Z5632,Z2454,Z2454⟩,⟨Z3503,Z6924,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,Z7185,(R u65 Z68 65)⟩,⟨Z943,Z4935,Z943,Z943⟩,⟨Z1920,(R Z5373 u90 90),Z1920,Z1920⟩,⟨Z2738,Z5827,Z2738,Z2738⟩⟩,⟨⟨Z334,Z4114,Z7458,Z334⟩,⟨(R u71 Z1175 71),(R Z5070 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5469,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2940 57),Z6771,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4303 u90 90),Z7602,(R u76 Z583 76)⟩,⟨Z1461,(R Z5169 u84 84),Z1461,Z1461⟩,⟨Z2310,(R Z5562 u93 93),Z2310,Z2310⟩,⟨Z3326,Z6857,Z3326,Z3326⟩⟩,⟨⟨Z758,Z4562,(R (R Z7766 u28 28) u116 116),Z758⟩,⟨(R u36 Z1724 36),Z5279,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u57 Z2512 57),Z5724,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,(R Z6972 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3826,(R Z7273 u104 104),(R u76 Z178 76)⟩,⟨Z986,(R Z4952 u93 93),Z986,Z986⟩,⟨(R u118 Z1969 118),(R Z5389 u90 90),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u126 (R u118 Z2813 118) 126),Z5849,(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4156 u84 84),Z7504,(R u71 Z368 71)⟩,⟨Z1217,(R Z5093 u84 84),Z1217,Z1217⟩,⟨Z2208,Z5492,Z2208,Z2208⟩,⟨(R u57 Z3021 57),Z6795,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z606,Z4342,Z7639,Z606⟩,⟨Z1560,(R Z5197 u90 90),Z1560,Z1560⟩,⟨Z2407,(R Z5579 u93 93),Z2407,Z2407⟩,⟨Z3382,(R (R Z6876 u104 104) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z797 76),Z4620,Z7800,(R u76 Z797 76)⟩,⟨Z1765,Z5310,Z1765,Z1765⟩,⟨(R u118 Z2592 118),Z5754,(R u118 Z2592 118),(R u118 Z2592 118)⟩,⟨Z3645,Z7019,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3692,Z7078,(R u65 Z23 65)⟩,⟨(R u65 Z853 65),Z4702,(R Z7834 u104 104),(R u65 Z853 65)⟩,⟨(R u36 Z1824 36),(R (R Z5333 u90 90) u93 93),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2662 u116 116),Z5790,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z290,Z3868,Z7325,Z290⟩,⟨Z1105,Z4984,Z1105,Z1105⟩,⟨(R u36 Z2035 36),(R Z5410 u90 90),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2853,Z6725,Z2853,Z2853⟩⟩,⟨⟨(R u76 Z467 76),Z4231,(R Z7547 u104 104),(R u76 Z467 76)⟩,⟨(R u30 Z1305 30),(R Z5120 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2238,(R Z5533 u93 93),Z2238,Z2238⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6817,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z683,(R Z4407 u93 93),(R Z7716 u116 116),Z683⟩,⟨(R u30 Z1620 30),(R Z5227 u93 93),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2438,Z5615,Z2438,Z2438⟩,⟨Z3446,Z6897,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3750,(R Z7153 u104 104),(R u1 Z40 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4907 u84 84) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u36 Z1842 36),(R Z5350 u90 90),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2679,Z5812,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z321 71),(R Z4060 u90 90),Z7402,(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R (R Z5057 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),(R Z5429 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2878,Z6756,Z2878,Z2878⟩⟩,⟨⟨Z535,(R Z4286 u90 90),Z7584,Z535⟩,⟨Z1389,(R Z5152 u84 84),Z1389,Z1389⟩,⟨Z2271,(R Z5550 u93 93),Z2271,Z2271⟩,⟨Z3256,(R (R Z6843 u28 28) u104 104),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z725 7),Z4458,(R Z7750 u28 28),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),Z5258,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,Z5637,Z2472,Z2472⟩,⟨Z3517,Z6938,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z87,Z3786,Z7204,Z87⟩,⟨(R Z966 u84 84),(R Z4939 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,(R Z5377 u90 90),Z1924,Z1924⟩,⟨(R u118 Z2748 118),Z5834,(R u118 Z2748 118),(R u118 Z2748 118)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4127 u84 84) u90 90),(R Z7472 u116 116),(R u7 Z338 7)⟩,⟨Z1193,(R (R Z5075 u84 84) u90 90),Z1193,Z1193⟩,⟨Z2177,Z5475,Z2177,Z2177⟩,⟨(R u57 Z2947 57),Z6776,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4309 u90 90),Z7615,(R u76 Z587 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5178 u84 84),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5566 u93 93),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3339,(R Z6861 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R Z779 u12 12),Z4584,(R Z7777 u104 104),(R Z779 u12 12)⟩,⟨Z1731,Z5285,Z1731,Z1731⟩,⟨(R u121 Z2535 121),Z5730,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,(R Z6980 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3830,(R (R Z7285 u104 104) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,Z4965,Z1032,Z1032⟩,⟨(R u7 Z1984 7),(R Z5394 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u118 Z2821 118),Z5854,(R u118 Z2821 118),(R u118 Z2821 118)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4168 u84 84),(R Z7512 u28 28),(R u1 Z392 1)⟩,⟨Z1228,(R (R Z5102 u84 84) u93 93),Z1228,Z1228⟩,⟨Z2217,Z5497,Z2217,Z2217⟩,⟨(R u57 Z3031 57),Z6800,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z621,Z4356,(R (R Z7650 u28 28) u116 116),Z621⟩,⟨Z1577,(R Z5201 u90 90),Z1577,Z1577⟩,⟨Z2412,(R Z5583 u93 93),Z2412,Z2412⟩,⟨Z3388,(R Z6881 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z801 76),Z4648,(R (R Z7810 u104 104) u116 116),(R u76 Z801 76)⟩,⟨(R u36 Z1770 36),(R Z5316 u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2619,Z5762,Z2619,Z2619⟩,⟨Z3653,Z7026,Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R Z7032 u116 116),(R u1 Z6 1)⟩,⟨Z811,Z4668,Z7816,Z811⟩,⟨Z1808,(R Z5321 u90 90),Z1808,Z1808⟩,⟨Z2635,Z5770,Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3839,(R Z7297 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1072,(R Z4971 u93 93),Z1072,Z1072⟩,⟨(R u7 Z1993 7),(R Z5399 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2829,Z5864,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z424 65),(R Z4178 u84 84),(R Z7520 u116 116),(R u65 Z424 65)⟩,⟨(R Z1233 u84 84),(R (R Z5108 u84 84) u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2224,(R Z5511 u93 93),Z2224,Z2224⟩,⟨(R u121 Z3046 121),Z6806,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z647,(R Z4372 u93 93),(R Z7683 u116 116),Z647⟩,⟨Z1588,(R Z5206 u90 90),Z1588,Z1588⟩,⟨Z2425,Z5599,Z2425,Z2425⟩,⟨Z3417,Z6886,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,Z7095,(R u65 Z28 65)⟩,⟨Z868,Z4712,(R Z7845 u104 104),Z868⟩,⟨(R u36 Z1829 36),(R (R Z5338 u90 90) u93 93),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2668,Z5795,Z2668,Z2668⟩⟩,⟨⟨Z296,Z3883,(R (R Z7357 u28 28) u104 104),Z296⟩,⟨(R u118 Z1118 118),Z5002,(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R u36 Z2047 36),(R Z5415 u90 90),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2862,(R Z6738 u28 28),Z2862,Z2862⟩⟩,⟨⟨Z493,Z4243,(R (R Z7559 u104 104) u116 116),Z493⟩,⟨(R Z1363 u28 28),(R Z5139 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2243,(R Z5538 u93 93),Z2243,Z2243⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6826,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4420 u93 93),(R Z7730 u116 116),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1653 u94 94),(R Z5232 u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2446,Z5622,Z2446,Z2446⟩,⟨Z3472,Z6903,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R Z7164 u104 104),(R u1 Z45 1)⟩,⟨Z922,Z4924,Z922,Z922⟩,⟨Z1893,(R Z5366 u90 90),Z1893,Z1893⟩,⟨Z2684,Z5818,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z327 71),Z4080,(R Z7413 u28 28),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),(R Z5063 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2125 121),Z5441,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6761,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4294 u90 90),(R Z7591 u28 28),(R u76 Z576 76)⟩,⟨(R u76 Z1426 76),(R Z5158 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2280,(R Z5555 u93 93),Z2280,Z2280⟩,⟨(R (R Z3261 u125 125) u128 128),Z6849,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z4534,(R (R Z7757 u28 28) u116 116),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z5268,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z5648,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3525,(R Z6954 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3805,Z7227,(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,(R Z4945 u90 90),Z973,Z973⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5382 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2771 u125 125),Z5841,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4138 u84 84),Z7490,(R u7 Z343 7)⟩,⟨Z1200,(R (R Z5081 u84 84) u90 90),Z1200,Z1200⟩,⟨(R (R Z2188 u110 110) u122 122),Z5482,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u121 Z2961 121),Z6786,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z592 76),Z4326,Z7627,(R u76 Z592 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5183 u84 84),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5571 u93 93),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3355,(R Z6867 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R Z784 u12 12),Z4602,(R Z7788 u104 104),(R Z784 u12 12)⟩,⟨Z1758,Z5295,Z1758,Z1758⟩,⟨Z2556,Z5741,Z2556,Z2556⟩,⟨Z3608,(R Z6997 u28 28),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3670,Z7055,(R u1 Z15 1)⟩,⟨(R u1 Z828 1),Z4682,(R (R Z7825 u104 104) u116 116),(R u1 Z828 1)⟩,⟨(R Z1816 u100 100),(R Z5325 u90 90),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2655,Z5777,Z2655,Z2655⟩⟩,⟨⟨Z267,Z3859,(R Z7305 u116 116),Z267⟩,⟨Z1076,(R Z4975 u93 93),Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R Z5403 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2836,Z5871,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z431 65),(R Z4184 u84 84),(R (R Z7526 u28 28) u104 104),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),(R (R Z5112 u84 84) u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2230,(R Z5515 u93 93),Z2230,Z2230⟩,⟨(R u121 Z3056 121),Z6810,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z653,(R Z4392 u93 93),(R (R Z7692 u28 28) u104 104),Z653⟩,⟨(R Z1601 u93 93),Z5215,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2430,Z5605,Z2430,Z2430⟩,⟨Z3425,Z6890,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,(R Z7130 u28 28),(R u65 Z32 65)⟩,⟨Z879,Z4720,(R Z7849 u116 116),Z879⟩,⟨(R u36 Z1833 36),(R Z5343 u90 90),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u36 Z2672 36),Z5800,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u7 Z314 7),(R Z3903 u84 84),(R Z7378 u104 104),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),Z5019,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),(R Z5420 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2869,Z6744,Z2869,Z2869⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4259 u90 90) u93 93),(R Z7564 u116 116),(R Z515 u12 12)⟩,⟨Z1372,(R Z5144 u84 84),Z1372,Z1372⟩,⟨Z2248,(R Z5542 u93 93),Z2248,Z2248⟩,⟨Z3211,(R Z6834 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z713 7),Z4438,(R (R Z7739 u28 28) u116 116),(R u7 Z713 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5237,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2451,Z5629,Z2451,Z2451⟩,⟨Z3498,Z6919,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R Z7170 u116 116),(R u65 Z65 65)⟩,⟨Z938,Z4931,Z938,Z938⟩,⟨Z1911,(R Z5370 u90 90),Z1911,Z1911⟩,⟨Z2731,Z5822,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z331 71),Z4100,(R (R Z7451 u28 28) u116 116),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R Z5067 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,Z5463,Z2136,Z2136⟩,⟨(R (R Z2904 u54 54) u64 64),Z6767,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4299 u90 90),(R (R Z7595 u28 28) u116 116),(R u76 Z580 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5165 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2289 u100 100),(R Z5559 u93 93),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3321,(R Z6854 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z749 71),Z4543,(R (R Z7762 u28 28) u104 104),(R u71 Z749 71)⟩,⟨Z1717,Z5275,Z1717,Z1717⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z5718,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3546,Z6959,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,(R (R Z7255 u28 28) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z980,(R Z4949 u90 90),Z980,Z980⟩,⟨(R u118 Z1956 118),(R Z5386 u90 90),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u126 (R u118 Z2807 118) 126),Z5846,(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4147 u84 84),Z7498,(R u71 Z363 71)⟩,⟨Z1207,(R (R Z5085 u84 84) u90 90),Z1207,Z1207⟩,⟨Z2198,Z5488,Z2198,Z2198⟩,⟨Z3018,(R Z6791 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z597 76),Z4334,(R Z7633 u28 28),(R u76 Z597 76)⟩,⟨Z1554,(R Z5193 u90 90),Z1554,Z1554⟩,⟨Z2402,(R Z5575 u93 93),Z2402,Z2402⟩,⟨Z3375,(R Z6872 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z790 76),Z4614,Z7795,(R u76 Z790 76)⟩,⟨(R Z1762 u100 100),Z5301,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5750,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3613,(R Z7004 u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,Z7069,(R u65 Z20 65)⟩,⟨(R u65 Z847 65),Z4696,Z7829,(R u65 Z847 65)⟩,⟨(R u36 Z1821 36),(R (R Z5330 u90 90) u93 93),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2659,Z5786,Z2659,Z2659⟩⟩,⟨⟨Z284,Z3863,Z7316,Z284⟩,⟨Z1088,Z4980,Z1088,Z1088⟩,⟨(R u71 Z2022 71),(R Z5407 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2849,Z6715,Z2849,Z2849⟩⟩,⟨⟨Z460,(R Z4199 u93 93),Z7536,Z460⟩,⟨(R u121 Z1277 121),(R Z5117 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2235,(R Z5519 u93 93),Z2235,Z2235⟩,⟨(R u121 Z3060 121),Z6814,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4400 u93 93),(R Z7710 u116 116),(R u30 Z664 30)⟩,⟨(R Z1605 u93 93),(R Z5224 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2434,Z5610,Z2434,Z2434⟩,⟨Z3441,Z6894,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R Z7143 u116 116),(R u1 Z36 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4732,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u36 Z1837 36),(R Z5347 u90 90),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u36 Z2676 36),Z5805,(R u36 Z2676 36),(R u36 Z2676 36)⟩⟩,⟨⟨(R u71 Z318 71),Z3963,Z7392,(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),Z5041,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2097 57),(R Z5426 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2875,Z6751,Z2875,Z2875⟩⟩,⟨⟨(R u76 Z523 76),(R Z4269 u90 90),Z7575,(R u76 Z523 76)⟩,⟨Z1384,(R Z5149 u84 84),Z1384,Z1384⟩,⟨(R u36 Z2256 36),(R Z5547 u93 93),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6840 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4448,(R Z7744 u28 28),(R u7 Z720 7)⟩,⟨(R u1 Z1678 1),Z5244,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2459,Z5633,Z2459,Z2459⟩,⟨Z3505,Z6928,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,(R Z7186 u116 116),(R u65 Z69 65)⟩,⟨Z958,Z4936,Z958,Z958⟩,⟨Z1921,(R Z5374 u90 90),Z1921,Z1921⟩,⟨(R (R Z2740 u54 54) u61 61),Z5829,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4116,(R Z7466 u116 116),(R u7 Z335 7)⟩,⟨Z1182,(R Z5071 u84 84),Z1182,Z1182⟩,⟨(R (R Z2161 u46 46) u58 58),Z5471,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z2941 57),Z6772,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4304 u90 90),Z7612,(R u76 Z584 76)⟩,⟨(R Z1473 u61 61),(R Z5170 u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5563 u93 93),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3328,(R Z6858 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z768,Z4570,(R Z7767 u28 28),Z768⟩,⟨(R u36 Z1725 36),Z5282,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u57 Z2516 57),Z5725,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3568,Z6976,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3827,Z7275,(R (R Z190 u84 84) u100 100)⟩,⟨Z989,Z4953,Z989,Z989⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5390 u90 90),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 (R u118 Z2815 118) 126),Z5850,(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4160 u84 84),(R Z7507 u104 104),(R Z386 u104 104)⟩,⟨Z1222,(R Z5095 u84 84),Z1222,Z1222⟩,⟨Z2209,Z5493,Z2209,Z2209⟩,⟨(R u57 Z3022 57),(R Z6796 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z609,Z4348,(R Z7641 u116 116),Z609⟩,⟨Z1564,(R Z5198 u90 90),Z1564,Z1564⟩,⟨Z2408,(R Z5580 u93 93),Z2408,Z2408⟩,⟨Z3384,Z6878,Z3384,Z3384⟩⟩,⟨⟨Z798,Z4624,(R Z7801 u116 116),Z798⟩,⟨(R u36 Z1766 36),Z5312,(R u36 Z1766 36),(R u36 Z1766 36)⟩,⟨(R u118 Z2605 118),Z5755,(R u118 Z2605 118),(R u118 Z2605 118)⟩,⟨Z3647,(R Z7020 u116 116),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3694,(R Z7080 u116 116),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),Z4704,(R (R Z7835 u104 104) u116 116),(R u65 Z854 65)⟩,⟨(R u36 Z1825 36),(R (R Z5334 u90 90) u93 93),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2663 u116 116),Z5791,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z291,Z3875,Z7329,Z291⟩,⟨(R u118 Z1106 118),Z4985,(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨(R u36 Z2036 36),(R Z5411 u90 90),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2856,(R Z6726 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u76 Z470 76),Z4232,Z7549,(R u76 Z470 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5121 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2239,(R Z5534 u93 93),Z2239,Z2239⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6819 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4408 u93 93),(R Z7723 u104 104),(R Z699 u94 94)⟩,⟨Z1637,(R Z5228 u93 93),Z1637,Z1637⟩,⟨Z2439,Z5616,Z2439,Z2439⟩,⟨Z3447,Z6898,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3752,Z7154,(R u1 Z41 1)⟩,⟨(R Z915 u90 90),(R Z4908 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u36 Z1844 36),(R Z5351 u90 90),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u36 Z2680 36),Z5813,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4065 u93 93),Z7403,(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R Z5058 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z5432,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2884,Z6757,Z2884,Z2884⟩⟩,⟨⟨Z545,(R Z4288 u90 90),(R Z7586 u116 116),Z545⟩,⟨Z1390,(R Z5153 u84 84),Z1390,Z1390⟩,⟨(R u76 Z2272 76),(R Z5551 u93 93),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3257,(R Z6844 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z733 71),Z4466,(R Z7751 u28 28),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),Z5259,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5639,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3519,Z6940,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z88,Z3787,(R Z7213 u116 116),Z88⟩,⟨(R Z967 u84 84),(R Z4941 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1925,(R Z5378 u90 90),Z1925,Z1925⟩,⟨(R u118 Z2755 118),Z5835,(R u118 Z2755 118),(R u118 Z2755 118)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4128 u84 84) u90 90),(R (R Z7481 u104 104) u116 116),(R u7 Z339 7)⟩,⟨Z1194,(R (R Z5077 u84 84) u90 90),Z1194,Z1194⟩,⟨(R (R Z2183 u110 110) u122 122),Z5476,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6777 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4310 u90 90),(R Z7616 u116 116),(R u76 Z588 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5179 u84 84),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2334,(R Z5567 u93 93),Z2334,Z2334⟩,⟨Z3341,Z6863,Z3341,Z3341⟩⟩,⟨⟨(R Z780 u12 12),Z4592,Z7779,(R Z780 u12 12)⟩,⟨Z1732,Z5288,Z1732,Z1732⟩,⟨(R u121 Z2541 121),Z5731,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3574,(R Z6982 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3831,Z7287,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R Z4966 u93 93),Z1044,Z1044⟩,⟨(R u7 Z1986 7),(R Z5395 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2825,Z5855,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z398 1),(R Z4170 u84 84),Z7514,(R u1 Z398 1)⟩,⟨(R Z1229 u84 84),(R (R Z5104 u84 84) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2219,Z5498,Z2219,Z2219⟩,⟨(R u57 Z3032 57),(R Z6801 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z625,Z4360,(R Z7651 u28 28),Z625⟩,⟨Z1579,(R Z5202 u90 90),Z1579,Z1579⟩,⟨Z2413,(R Z5584 u93 93),Z2413,Z2413⟩,⟨Z3390,Z6882,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z802 76),Z4650,Z7812,(R u76 Z802 76)⟩,⟨(R u36 Z1771 36),(R Z5317 u90 90),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2620,Z5763,Z2620,Z2620⟩,⟨Z3654,(R Z7028 u104 104),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3665,(R Z7034 u116 116),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z4672,(R Z7817 u116 116),(R u1 Z814 1)⟩,⟨(R Z1813 u100 100),(R Z5322 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2637,Z5771,Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3840,Z7298,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1073 u93 93),(R Z4972 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1995 7),(R Z5400 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2830,Z5866,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z427 65),(R Z4179 u84 84),(R Z7522 u28 28),(R u65 Z427 65)⟩,⟨(R Z1234 u84 84),(R (R Z5109 u84 84) u93 93),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2225,(R Z5512 u93 93),Z2225,Z2225⟩,⟨(R u121 Z3047 121),Z6807,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4380 u93 93),(R Z7685 u116 116),(R Z649 u93 93)⟩,⟨Z1589,(R Z5207 u90 90),Z1589,Z1589⟩,⟨Z2427,Z5600,Z2427,Z2427⟩,⟨Z3418,Z6887,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3712,(R Z7097 u28 28),(R u65 Z29 65)⟩,⟨Z873,Z4713,(R (R Z7846 u104 104) u116 116),Z873⟩,⟨(R u36 Z1830 36),(R (R Z5339 u90 90) u93 93),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2669 36),Z5796,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨Z297,Z3884,(R Z7358 u28 28),Z297⟩,⟨(R u118 Z1121 118),Z5005,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u36 Z2048 36),(R Z5416 u90 90),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2865,Z6740,Z2865,Z2865⟩⟩,⟨⟨Z509,Z4244,Z7561,Z509⟩,⟨(R Z1364 u28 28),(R Z5140 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u36 Z2244 36),(R Z5539 u93 93),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z6829 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z705,Z4425,(R Z7735 u28 28),Z705⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5233 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2448,Z5625,Z2448,Z2448⟩,⟨Z3475,Z6905,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R (R Z7165 u104 104) u116 116),(R u65 Z62 65)⟩,⟨Z926,Z4926,Z926,Z926⟩,⟨Z1894,(R Z5367 u90 90),Z1894,Z1894⟩,⟨(R u36 Z2685 36),Z5819,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨(R u71 Z328 71),Z4082,(R Z7421 u116 116),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R Z5064 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),Z5457,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6762 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4295 u90 90),(R (R Z7592 u28 28) u104 104),(R u76 Z577 76)⟩,⟨Z1427,(R Z5159 u84 84),Z1427,Z1427⟩,⟨(R u76 Z2281 76),(R Z5556 u93 93),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z3263 u125 125),Z6850,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z745 71),Z4536,(R (R Z7759 u28 28) u104 104),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z5270,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5650,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3530,Z6955,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3806,(R Z7251 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,(R Z4946 u90 90),Z974,Z974⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5383 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 (R u118 Z2800 118) 126),Z5842,(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4140 u84 84),(R Z7491 u28 28),(R u7 Z344 7)⟩,⟨Z1201,(R (R Z5082 u84 84) u90 90),Z1201,Z1201⟩,⟨Z2189,Z5483,Z2189,Z2189⟩,⟨(R u121 Z2962 121),Z6787,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z593 76),Z4328,(R Z7628 u116 116),(R u76 Z593 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5184 u84 84),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5572 u93 93),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3357,Z6868,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z785 76),Z4605,Z7791,(R u76 Z785 76)⟩,⟨(R Z1759 u100 100),Z5296,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2560,Z5744,Z2560,Z2560⟩,⟨Z3609,(R (R Z6999 u28 28) u116 116),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3671,Z7059,(R u1 Z17 1)⟩,⟨(R u65 Z840 65),Z4684,(R Z7826 u104 104),(R u65 Z840 65)⟩,⟨Z1817,(R Z5326 u90 90),Z1817,Z1817⟩,⟨Z2656,Z5778,Z2656,Z2656⟩⟩,⟨⟨Z268,Z3860,Z7306,Z268⟩,⟨Z1077,(R Z4976 u93 93),Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R Z5404 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2839,Z5872,Z2839,Z2839⟩⟩,⟨⟨Z436,(R Z4188 u84 84),(R (R Z7529 u28 28) u116 116),Z436⟩,⟨(R u57 Z1248 57),(R (R Z5113 u84 84) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2232,(R Z5516 u93 93),Z2232,Z2232⟩,⟨(R u121 Z3057 121),Z6811,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z654,(R Z4394 u93 93),(R Z7694 u28 28),Z654⟩,⟨(R Z1602 u93 93),Z5220,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2431,Z5606,Z2431,Z2431⟩,⟨Z3427,(R Z6891 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,(R (R Z7132 u28 28) u104 104),(R u65 Z33 65)⟩,⟨Z882,Z4722,(R Z7851 u116 116),Z882⟩,⟨(R u36 Z1834 36),(R Z5344 u90 90),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2673,Z5801,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z315 7),Z3931,Z7380,(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),Z5023,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),(R Z5421 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2872,Z6745,Z2872,Z2872⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4260 u90 90) u93 93),(R Z7568 u28 28),(R Z518 u12 12)⟩,⟨Z1373,(R Z5145 u84 84),Z1373,Z1373⟩,⟨(R u36 Z2250 36),(R Z5543 u93 93),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3231,Z6835,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z714 7),Z4440,(R Z7740 u28 28),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),Z5238,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2452,Z5630,Z2452,Z2452⟩,⟨Z3500,(R Z6922 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3775,(R Z7172 u116 116),(R u65 Z66 65)⟩,⟨Z940,Z4933,Z940,Z940⟩,⟨Z1914,(R Z5371 u90 90),Z1914,Z1914⟩,⟨Z2732,Z5823,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z332 71),Z4102,(R Z7456 u104 104),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R Z5068 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,Z5466,Z2151,Z2151⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6769 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4300 u90 90),(R Z7596 u28 28),(R u76 Z581 76)⟩,⟨(R u30 Z1450 30),(R Z5166 u84 84),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2295,(R Z5560 u93 93),Z2295,Z2295⟩,⟨Z3323,Z6855,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z751 71),Z4548,(R Z7763 u28 28),(R u71 Z751 71)⟩,⟨Z1718,Z5276,Z1718,Z1718⟩,⟨Z2507,Z5719,Z2507,Z2507⟩,⟨Z3547,(R Z6961 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z141,Z3824,Z7262,Z141⟩,⟨Z982,(R Z4950 u90 90),Z982,Z982⟩,⟨Z1957,(R Z5387 u90 90),Z1957,Z1957⟩,⟨(R u126 (R u118 Z2809 118) 126),Z5847,(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4150 u84 84),(R Z7499 u116 116),(R u71 Z365 71)⟩,⟨Z1210,(R (R Z5086 u84 84) u90 90),Z1210,Z1210⟩,⟨Z2204,Z5490,Z2204,Z2204⟩,⟨(R u57 Z3019 57),Z6793,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z598 76),Z4338,Z7635,(R u76 Z598 76)⟩,⟨Z1557,(R (R Z5194 u90 90) u93 93),Z1557,Z1557⟩,⟨Z2404,(R Z5576 u93 93),Z2404,Z2404⟩,⟨Z3376,(R Z6874 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z795 76),Z4616,(R Z7798 u104 104),(R u76 Z795 76)⟩,⟨Z1763,Z5302,Z1763,Z1763⟩,⟨(R (R Z2585 u54 54) u58 58),Z5752,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3620,(R Z7014 u116 116),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R Z7072 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z4698,(R Z7830 u116 116),(R u65 Z849 65)⟩,⟨(R u36 Z1822 36),(R (R Z5331 u90 90) u93 93),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2660 u116 116),Z5788,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z287,Z3864,Z7320,Z287⟩,⟨(R Z1099 u54 54),Z4981,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2023 71),(R Z5408 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2850,Z6718,Z2850,Z2850⟩⟩,⟨⟨(R Z461 u12 12),(R Z4200 u93 93),Z7543,(R Z461 u12 12)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5118 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2236,(R Z5520 u93 93),Z2236,Z2236⟩,⟨Z3071,Z6815,Z3071,Z3071⟩⟩,⟨⟨Z679,(R Z4403 u93 93),(R Z7713 u104 104),Z679⟩,⟨Z1606,(R Z5225 u93 93),Z1606,Z1606⟩,⟨Z2435,Z5611,Z2435,Z2435⟩,⟨Z3443,Z6895,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,Z7145,(R u1 Z37 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4904 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u36 Z1838 36),(R Z5348 u90 90),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2677,Z5806,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z319 71),(R Z4052 u84 84),Z7398,(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),Z5044,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2102 57),(R Z5427 u93 93),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2876,Z6752,Z2876,Z2876⟩⟩,⟨⟨(R u76 Z526 76),(R Z4271 u90 90),(R Z7578 u28 28),(R u76 Z526 76)⟩,⟨Z1386,(R Z5150 u84 84),Z1386,Z1386⟩,⟨(R u36 Z2259 36),(R Z5548 u93 93),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3254,(R Z6841 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z722 7),Z4450,(R (R Z7746 u28 28) u116 116),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),Z5245,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2461,Z5634,Z2461,Z2461⟩,⟨Z3506,(R Z6936 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,(R Z7200 u116 116),(R u65 Z70 65)⟩,⟨Z961,(R Z4937 u90 90),Z961,Z961⟩,⟨Z1922,(R Z5375 u90 90),Z1922,Z1922⟩,⟨(R (R Z2741 u54 54) u61 61),Z5832,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4123 u84 84),(R Z7469 u104 104),(R u7 Z336 7)⟩,⟨Z1189,(R Z5072 u84 84),Z1189,Z1189⟩,⟨(R (R Z2162 u46 46) u58 58),Z5472,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z2945 57),Z6773,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4306 u90 90),(R Z7613 u104 104),(R u76 Z585 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5171 u84 84),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5564 u93 93),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3335,Z6859,Z3335,Z3335⟩⟩,⟨⟨Z774,Z4578,(R (R Z7768 u28 28) u116 116),Z774⟩,⟨(R u36 Z1726 36),Z5283,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u57 Z2518 57),Z5728,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,Z6978,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z194,Z3828,(R Z7276 u116 116),Z194⟩,⟨(R Z996 u28 28),Z4956,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1977,(R Z5391 u90 90),Z1977,Z1977⟩,⟨(R u126 (R u118 Z2816 118) 126),Z5851,(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩⟩,⟨⟨Z387,(R Z4162 u84 84),Z7508,Z387⟩,⟨Z1223,(R Z5096 u84 84),Z1223,Z1223⟩,⟨Z2210,Z5494,Z2210,Z2210⟩,⟨(R u57 Z3029 57),Z6797,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z615,Z4350,(R Z7643 u28 28),Z615⟩,⟨Z1566,(R Z5199 u90 90),Z1566,Z1566⟩,⟨Z2409,(R Z5581 u93 93),Z2409,Z2409⟩,⟨Z3385,(R Z6879 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z799,Z4638,Z7804,Z799⟩,⟨(R u36 Z1767 36),(R (R Z5313 u90 90) u93 93),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R (R Z2610 u116 116) u122 122),Z5758,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3649,(R Z7022 u104 104),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,Z7081,(R u65 Z25 65)⟩,⟨(R u65 Z856 65),Z4706,(R Z7838 u116 116),(R u65 Z856 65)⟩,⟨(R u36 Z1826 36),(R (R Z5335 u90 90) u93 93),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2664 u116 116),Z5792,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z293,Z3880,Z7332,Z293⟩,⟨Z1108,Z4986,Z1108,Z1108⟩,⟨(R u36 Z2041 36),(R Z5412 u90 90),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2857,Z6728,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z477 76),Z4236,(R Z7550 u116 116),(R u76 Z477 76)⟩,⟨Z1341,(R Z5122 u84 84),Z1341,Z1341⟩,⟨Z2240,(R Z5535 u93 93),Z2240,Z2240⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6820,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4411 u93 93),(R (R Z7725 u104 104) u116 116),(R (R Z701 u94 94) u110 110)⟩,⟨Z1638,(R Z5229 u93 93),Z1638,Z1638⟩,⟨Z2441,Z5617,Z2441,Z2441⟩,⟨Z3469,(R Z6899 u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3754,(R Z7156 u116 116),(R u1 Z42 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4915 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1871,(R Z5363 u90 90),Z1871,Z1871⟩,⟨Z2681,Z5814,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z324 71),(R Z4067 u93 93),(R Z7409 u116 116),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R (R Z5059 u84 84) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z5435,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2885,Z6758,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z573 76),(R Z4289 u90 90),(R Z7588 u28 28),(R u76 Z573 76)⟩,⟨Z1391,(R Z5154 u84 84),Z1391,Z1391⟩,⟨Z2274,(R Z5552 u93 93),Z2274,Z2274⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6845 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),Z4518,(R (R Z7752 u28 28) u116 116),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),Z5264,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5640,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3521,Z6942,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3789,(R Z7217 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u84 84),(R Z4942 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1928,(R Z5379 u90 90),Z1928,Z1928⟩,⟨Z2757,Z5836,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z340 7),(R Z4130 u84 84),(R Z7484 u116 116),(R u7 Z340 7)⟩,⟨Z1195,(R (R Z5078 u84 84) u90 90),Z1195,Z1195⟩,⟨(R (R Z2185 u110 110) u122 122),Z5479,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u121 Z2955 121),Z6779,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4311 u90 90),Z7622,(R u76 Z589 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5180 u84 84),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2336,(R Z5568 u93 93),Z2336,Z2336⟩,⟨Z3351,(R Z6864 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z781 u12 12),Z4594,(R Z7780 u116 116),(R Z781 u12 12)⟩,⟨Z1746,Z5289,Z1746,Z1746⟩,⟨(R u121 Z2544 121),Z5733,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3575,Z6988,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3833,(R Z7288 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,(R Z4968 u93 93),Z1046,Z1046⟩,⟨(R u7 Z1987 7),(R Z5396 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2826,Z5858,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z418 65),(R Z4172 u84 84),Z7516,(R u65 Z418 65)⟩,⟨(R Z1230 u84 84),(R (R Z5105 u84 84) u93 93),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2220,Z5506,Z2220,Z2220⟩,⟨(R u57 Z3033 57),Z6802,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z629,Z4362,Z7657,Z629⟩,⟨Z1584,(R Z5203 u90 90),Z1584,Z1584⟩,⟨Z2415,(R Z5585 u93 93),Z2415,Z2415⟩,⟨Z3412,(R Z6883 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z803 76),Z4654,(R Z7813 u116 116),(R u76 Z803 76)⟩,⟨(R u36 Z1773 36),(R Z5318 u90 90),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2623,Z5765,Z2623,Z2623⟩,⟨Z3656,(R (R Z7029 u104 104) u116 116),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3666,(R Z7036 u116 116),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z4676,Z7822,(R u1 Z817 1)⟩,⟨(R Z1814 u100 100),(R Z5323 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2638,Z5772,Z2638,Z2638⟩⟩,⟨⟨Z247,Z3854,Z7299,Z247⟩,⟨(R Z1074 u93 93),(R Z4973 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1996 7),(R Z5401 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2833,Z5868,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z428 65),(R Z4180 u84 84),(R Z7523 u28 28),(R u65 Z428 65)⟩,⟨Z1235,(R (R Z5110 u84 84) u93 93),Z1235,Z1235⟩,⟨Z2226,(R Z5513 u93 93),Z2226,Z2226⟩,⟨(R u121 Z3048 121),(R Z6808 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4384 u93 93),Z7686,(R Z651 u93 93)⟩,⟨Z1598,(R Z5208 u93 93),Z1598,Z1598⟩,⟨Z2428,Z5601,Z2428,Z2428⟩,⟨Z3422,Z6888,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3713,(R Z7105 u116 116),(R u65 Z30 65)⟩,⟨Z875,Z4715,(R Z7847 u104 104),Z875⟩,⟨(R u36 Z1831 36),(R Z5341 u90 90),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2670,Z5798,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z304 7),Z3885,(R (R Z7360 u28 28) u116 116),(R u7 Z304 7)⟩,⟨(R Z1123 u94 94),Z5006,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2054,(R Z5417 u90 90),Z2054,Z2054⟩,⟨Z2866,Z6741,Z2866,Z2866⟩⟩,⟨⟨Z512,(R Z4256 u90 90),(R Z7562 u116 116),Z512⟩,⟨(R Z1365 u28 28),(R Z5141 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2245,(R Z5540 u93 93),Z2245,Z2245⟩,⟨(R (R Z3121 u116 116) u122 122),Z6832,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z707 7),Z4427,(R (R Z7736 u28 28) u104 104),(R u7 Z707 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5234 u93 93),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2449,Z5626,Z2449,Z2449⟩,⟨Z3489,Z6906,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,Z7167,(R u65 Z63 65)⟩,⟨Z928,Z4927,Z928,Z928⟩,⟨Z1895,(R Z5368 u90 90),Z1895,Z1895⟩,⟨(R u36 Z2686 36),Z5820,(R u36 Z2686 36),(R u36 Z2686 36)⟩⟩,⟨⟨(R u71 Z329 71),Z4086,(R Z7434 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R Z5065 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),Z5460,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2901 u54 54),Z6765,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4297 u90 90),(R Z7593 u28 28),(R u76 Z578 76)⟩,⟨(R u76 Z1430 76),(R Z5161 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2284 76),(R Z5557 u93 93),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3317,Z6852,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z746 71),Z4539,(R (R Z7760 u28 28) u104 104),(R u71 Z746 71)⟩,⟨Z1712,Z5271,Z1712,Z1712⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z5715,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3534,(R Z6957 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3808,(R (R Z7252 u28 28) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,(R Z4947 u90 90),Z976,Z976⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5384 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u118 Z2803 118) 126),Z5843,(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4145 u84 84),(R Z7496 u104 104),(R u71 Z361 71)⟩,⟨Z1203,(R (R Z5083 u84 84) u90 90),Z1203,Z1203⟩,⟨Z2194,Z5485,Z2194,Z2194⟩,⟨(R u121 Z2963 121),(R Z6788 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z594 76),Z4330,(R Z7630 u116 116),(R u76 Z594 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5185 u84 84),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2347 u125 125),(R Z5573 u93 93),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3372,(R Z6869 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z787,Z4607,(R Z7792 u116 116),Z787⟩,⟨(R Z1760 u100 100),Z5297,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2576,Z5748,Z2576,Z2576⟩,⟨Z3610,(R Z7000 u28 28),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,Z7064,(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z4688,Z7827,(R u65 Z843 65)⟩,⟨(R u36 Z1819 36),(R (R Z5327 u90 90) u93 93),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2657,Z5784,Z2657,Z2657⟩⟩,⟨⟨Z269,Z3861,Z7308,Z269⟩,⟨Z1079,(R Z4977 u93 93),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z5405 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2846,Z6713,Z2846,Z2846⟩⟩,⟨⟨Z440,(R Z4191 u90 90),Z7532,Z440⟩,⟨(R u57 Z1251 57),(R (R Z5114 u84 84) u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2233,(R Z5517 u93 93),Z2233,Z2233⟩,⟨(R u121 Z3058 121),Z6812,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z657,(R Z4396 u93 93),(R (R Z7695 u28 28) u116 116),Z657⟩,⟨(R Z1603 u93 93),Z5221,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2432,Z5607,Z2432,Z2432⟩,⟨Z3428,Z6892,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R Z7133 u28 28),(R u65 Z34 65)⟩,⟨Z885,Z4724,Z885,Z885⟩,⟨(R u36 Z1835 36),(R Z5345 u90 90),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u36 Z2674 36),Z5803,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u7 Z316 7),Z3939,Z7385,(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),Z5029,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2093 57),(R Z5424 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2873,(R Z6746 u116 116),Z2873,Z2873⟩⟩,⟨⟨Z519,(R Z4261 u90 90),Z7569,Z519⟩,⟨Z1375,(R Z5146 u84 84),Z1375,Z1375⟩,⟨(R u36 Z2253 36),(R Z5544 u93 93),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6837 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4442,(R Z7741 u28 28),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z5240,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2453,Z5631,Z2453,Z2453⟩,⟨Z3501,Z6923,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,Z7179,(R u65 Z67 65)⟩,⟨Z942,Z4934,Z942,Z942⟩,⟨Z1919,(R Z5372 u90 90),Z1919,Z1919⟩,⟨Z2735,Z5825,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z333 71),Z4108,Z7457,(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),(R Z5069 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5467,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z2939 57),Z6770,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4302 u90 90),Z7598,(R u76 Z582 76)⟩,⟨Z1458,(R Z5168 u84 84),Z1458,Z1458⟩,⟨Z2306,(R Z5561 u93 93),Z2306,Z2306⟩,⟨Z3324,Z6856,Z3324,Z3324⟩⟩,⟨⟨Z754,Z4554,(R (R Z7764 u28 28) u116 116),Z754⟩,⟨(R u36 Z1723 36),Z5278,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u57 Z2509 57),Z5722,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,(R Z6966 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3825,(R Z7270 u116 116),(R Z162 u12 12)⟩,⟨Z983,(R Z4951 u90 90),Z983,Z983⟩,⟨(R u118 Z1960 118),(R Z5388 u90 90),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u126 (R u118 Z2812 118) 126),Z5848,(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4154 u84 84),(R Z7502 u28 28),(R u71 Z366 71)⟩,⟨Z1212,(R (R Z5087 u84 84) u90 90),Z1212,Z1212⟩,⟨Z2207,Z5491,Z2207,Z2207⟩,⟨(R u57 Z3020 57),Z6794,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z599,Z4340,(R Z7638 u104 104),Z599⟩,⟨Z1558,(R Z5195 u90 90),Z1558,Z1558⟩,⟨Z2406,(R Z5577 u93 93),Z2406,Z2406⟩,⟨Z3378,(R Z6875 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z796 76),Z4618,Z7799,(R u76 Z796 76)⟩,⟨(R Z1764 u100 100),Z5308,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z5753,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3644,(R Z7017 u104 104),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,Z7073,(R u65 Z22 65)⟩,⟨(R u65 Z851 65),Z4700,(R Z7832 u116 116),(R u65 Z851 65)⟩,⟨(R u36 Z1823 36),(R (R Z5332 u90 90) u93 93),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2661 u116 116),Z5789,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z288,Z3866,(R Z7322 u28 28),Z288⟩,⟨Z1103,Z4983,Z1103,Z1103⟩,⟨(R Z2024 u104 104),(R Z5409 u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2851,Z6724,Z2851,Z2851⟩⟩,⟨⟨(R Z462 u12 12),Z4211,(R Z7544 u116 116),(R Z462 u12 12)⟩,⟨Z1296,(R Z5119 u84 84),Z1296,Z1296⟩,⟨Z2237,(R Z5532 u93 93),Z2237,Z2237⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6816 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z680,(R Z4404 u93 93),Z7715,Z680⟩,⟨Z1614,(R Z5226 u93 93),Z1614,Z1614⟩,⟨Z2437,Z5614,Z2437,Z2437⟩,⟨Z3445,(R Z6896 u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,(R Z7150 u116 116),(R u1 Z38 1)⟩,⟨(R Z913 u84 84),(R (R Z4905 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u36 Z1839 36),(R Z5349 u90 90),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u36 Z2678 36),Z5811,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4057 u90 90),Z7400,(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),Z5046,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),(R Z5428 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2877,Z6755,Z2877,Z2877⟩⟩,⟨⟨(R u76 Z529 76),(R Z4278 u90 90),(R Z7583 u104 104),(R u76 Z529 76)⟩,⟨Z1388,(R Z5151 u84 84),Z1388,Z1388⟩,⟨Z2269,(R Z5549 u93 93),Z2269,Z2269⟩,⟨Z3255,(R Z6842 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z723 7),Z4452,(R (R Z7749 u28 28) u104 104),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),Z5246,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,Z5635,Z2463,Z2463⟩,⟨Z3512,Z6937,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3784,Z7203,(R u65 Z71 65)⟩,⟨(R Z964 u84 84),(R (R Z4938 u90 90) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1923,(R Z5376 u90 90),Z1923,Z1923⟩,⟨(R (R Z2744 u54 54) u61 61),Z5833,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4124 u84 84),Z7471,(R u7 Z337 7)⟩,⟨Z1191,(R (R (R Z5074 u84 84) u90 90) u93 93),Z1191,Z1191⟩,⟨Z2164,Z5473,Z2164,Z2164⟩,⟨(R u57 Z2946 57),(R Z6774 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4308 u90 90),Z7614,(R u76 Z586 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5172 u84 84),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5565 u93 93),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3337,Z6860,Z3337,Z3337⟩⟩,⟨⟨Z778,Z4582,Z7772,Z778⟩,⟨Z1729,Z5284,Z1729,Z1729⟩,⟨(R u57 Z2525 57),Z5729,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3570,Z6979,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3829,(R Z7281 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,Z4960,Z1023,Z1023⟩,⟨(R u7 Z1981 7),(R Z5393 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u118 Z2818 118) 126),Z5852,(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4166 u84 84),(R Z7510 u116 116),(R u1 Z389 1)⟩,⟨Z1224,(R Z5097 u84 84),Z1224,Z1224⟩,⟨Z2216,Z5495,Z2216,Z2216⟩,⟨(R u57 Z3030 57),Z6799,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z620,Z4352,(R (R Z7647 u28 28) u104 104),Z620⟩,⟨Z1574,(R Z5200 u90 90),Z1574,Z1574⟩,⟨Z2411,(R Z5582 u93 93),Z2411,Z2411⟩,⟨Z3386,Z6880,Z3386,Z3386⟩⟩,⟨⟨Z800,Z4644,(R Z7808 u104 104),Z800⟩,⟨(R u36 Z1768 36),(R Z5314 u90 90),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2613,Z5759,Z2613,Z2613⟩,⟨Z3651,Z7024,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3707,Z7091,(R u65 Z26 65)⟩,⟨Z859,Z4708,(R Z7840 u116 116),Z859⟩,⟨(R u36 Z1827 36),(R (R Z5336 u90 90) u93 93),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2665,Z5793,Z2665,Z2665⟩⟩,⟨⟨Z294,Z3881,Z7340,Z294⟩,⟨Z1114,Z4987,Z1114,Z1114⟩,⟨(R u36 Z2042 36),(R Z5413 u90 90),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2859,Z6731,Z2859,Z2859⟩⟩,⟨⟨(R u76 Z479 76),Z4239,(R Z7552 u104 104),(R u76 Z479 76)⟩,⟨Z1355,(R Z5125 u84 84),Z1355,Z1355⟩,⟨Z2241,(R Z5536 u93 93),Z2241,Z2241⟩,⟨Z3107,Z6822,Z3107,Z3107⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4412 u93 93),(R Z7728 u116 116),(R (R Z702 u94 94) u110 110)⟩,⟨Z1640,(R Z5230 u93 93),Z1640,Z1640⟩,⟨Z2443,Z5618,Z2443,Z2443⟩,⟨Z3470,Z6900,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,Z7160,(R u1 Z43 1)⟩,⟨Z917,(R Z4921 u90 90),Z917,Z917⟩,⟨Z1879,(R Z5364 u90 90),Z1879,Z1879⟩,⟨(R u36 Z2682 36),Z5815,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4068 u93 93),Z7411,(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R Z5060 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2121 121),Z5436,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2888,(R Z6759 u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z574 76),(R Z4291 u90 90),(R Z7589 u28 28),(R u76 Z574 76)⟩,⟨Z1392,(R Z5155 u84 84),Z1392,Z1392⟩,⟨(R u76 Z2275 76),(R Z5553 u93 93),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z6846 u28 28) u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z739 71),Z4526,(R Z7753 u28 28),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),Z5266,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5641,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3522,(R Z6949 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3801,Z7224,(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,(R Z4943 u90 90),Z969,Z969⟩,⟨Z1931,(R Z5380 u90 90),Z1931,Z1931⟩,⟨Z2758,Z5837,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z341 7),(R Z4132 u84 84),(R Z7486 u116 116),(R u7 Z341 7)⟩,⟨Z1197,(R (R Z5079 u84 84) u90 90),Z1197,Z1197⟩,⟨(R Z2186 u122 122),Z5480,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2956 121),Z6780,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4316 u93 93),(R (R Z7625 u104 104) u116 116),(R u76 Z590 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5181 u84 84),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5569 u93 93),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3352,Z6865,Z3352,Z3352⟩⟩,⟨⟨Z782,Z4596,Z7784,Z782⟩,⟨Z1755,Z5292,Z1755,Z1755⟩,⟨(R u121 Z2547 121),Z5736,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,(R Z6990 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3835,(R Z7290 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,(R Z4969 u93 93),Z1049,Z1049⟩,⟨(R u7 Z1990 7),(R Z5397 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2827,Z5859,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z421 65),(R Z4176 u84 84),(R Z7517 u104 104),(R u65 Z421 65)⟩,⟨(R Z1231 u84 84),(R (R Z5106 u84 84) u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2222,Z5508,Z2222,Z2222⟩,⟨(R u57 Z3034 57),Z6803,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z632,Z4364,(R Z7668 u104 104),Z632⟩,⟨Z1585,(R Z5204 u90 90),Z1585,Z1585⟩,⟨Z2418,(R Z5586 u93 93),Z2418,Z2418⟩,⟨Z3413,Z6884,Z3413,Z3413⟩⟩,⟨⟨Z804,Z4662,Z7814,Z804⟩,⟨Z1791,(R Z5319 u90 90),Z1791,Z1791⟩,⟨Z2632,Z5766,Z2632,Z2632⟩,⟨Z3658,(R Z7030 u104 104),Z3658,Z3658⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29002 ok29002)
