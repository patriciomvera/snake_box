import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s35114 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 57349) (lf 57349)) (node (lf 11611185285) (lf 1116978477951549468) (lf 11611185285) (lf 11611185285)) (node (lf 125908377215173) (lf 8265105231896812109908) (lf 125908377215173) (lf 125908377215173)) (node (lf 195719848542244) (lf 8191246156226359771144) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 352267) (lf 3449251) (lf 352267) (lf 352267)) (node (lf 1351104630041640972) (lf 8412724202890844700724) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8634058124478226456714) (lf 1053967665586847844) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826572574823) (lf 6789140490831622602772) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1466515) (lf 125353654730852) (lf 1466515) (lf 1466515)) (node (lf 1482805) (lf 963875879145439290) (lf 1482805) (lf 1482805)) (node (lf 1531272257522516036) (lf 137999044771866) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130743) (lf 6789194543922755797030) (lf 16712130743) (lf 16712130743))) (node (node (lf 119857237680266) (lf 9150593950447406153752) (lf 119857237680266) (lf 119857237680266)) (node (lf 12953559197) (lf 981890279399964736) (lf 12953559197) (lf 12953559197)) (node (lf 9224371956933029609626) (lf 1130514569895690302) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326229) (lf 909835981749305414) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335429) (lf 3342673) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 900814491930394668) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98530627489893313900199942) (lf 1035944470984310868) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007367) (lf 6789068428839538032652) (lf 15504007367) (lf 15504007367))) (node (node (lf 95118293049477) (lf 810733704162213916) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 954863182198292534) (lf 3288719399) (lf 3288719399)) (node (lf 1062962225558880396) (lf 137997836353544) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131407344877774) (lf 909808493958610964) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 117108525703317) (lf 8412417942723020161048) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638441930791) (lf 954875276826345530) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104419557713788998) (lf 1130500274499485732) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1126034063100707004) (lf 6789194546121779052586) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 990895282651873420) (lf 810733703289798684) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115691372719) (lf 1116998268758130752) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825498701911) (lf 1130525565817438282) (lf 69825498701911) (lf 69825498701911)) (lf 3195173))) (node (node (node (lf 4630618117) (lf 3490139) (lf 4630618117) (lf 4630618117)) (node (lf 1450149) (lf 1116987273641852972) (lf 1450149) (lf 1450149)) (node (lf 48933166964805) (lf 9150621006130030886998) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892581) (lf 882782497342226444) (lf 1892581) (lf 1892581))) (node (node (lf 1187979) (lf 864791193341919286) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 864791191529979958) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 1130488178260787212) (lf 14966972619) (lf 14966972619)) (node (lf 2023669) (lf 90165322481696) (lf 2023669) (lf 2023669))) (node (node (lf 14429905049) (lf 8043645190834743672856) (lf 14429905049) (lf 14429905049)) (node (lf 35737953558581) (lf 123152819290170) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348761) (lf 137999850078246) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162371) (lf 7231979461982978293816) (lf 3162371) (lf 3162371))) (node (node (lf 53330676293657) (lf 9150485866255372320796) (lf 53330676293657) (lf 53330676293657)) (node (lf 869299194305118384) (lf 8265123239698251857992) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123160269373646) (lf 882780298318970888) (lf 123160269373646) (lf 123160269373646)) (lf 3211569))) (node (node (node (lf 1122313) (lf 3457387) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 7822320306140008218676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514207752328) (lf 9150639022727563657306) (lf 110514207752328) (lf 110514207752328)) (node (lf 131407411765419) (lf 828739302619283468) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436088337) (lf 918844280247222279) (lf 5436088337) (lf 5436088337)) (node (lf 12953460909) (lf 8412724203990356328502) (lf 12953460909) (lf 12953460909)) (node (lf 1728595) (lf 1130500273425743892) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 1071965570347876384) (lf 2040053) (lf 2040053))) (node (node (lf 12416393365) (lf 8265096191712208519192) (lf 12416393365) (lf 12416393365)) (node (lf 16711622839) (lf 7822338327135587500096) (lf 16711622839) (lf 16711622839)) (node (lf 103972048137830297449857048) (lf 1130514568956166192) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3195149) (lf 882809985938522174) (lf 3195149) (lf 3195149))) (node (node (lf 15235080355) (lf 963856090620674076) (lf 15235080355) (lf 15235080355)) (node (lf 14161633475) (lf 1117002666804641864) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 7305739390291907379208) (lf 6913040483) (lf 6913040483)) (lf 3473723)))) (node (node (node (node (lf 548869) (lf 3457353) (lf 548869) (lf 548869)) (node (lf 15369281669) (lf 9150404810258172526636) (lf 15369281669) (lf 15369281669)) (node (lf 125907840311429) (lf 8265123246295321624660) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789637) (lf 8781559980984648679432) (lf 15369789637) (lf 15369789637))) (node (node (lf 1400971) (lf 3219847) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 1026919678603984948) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 1053968764158951526) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076833871) (lf 6789167512429386874900) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1220629) (lf 128651317035015) (lf 1220629) (lf 1220629)) (node (lf 1387139475112869908) (lf 1035933474257109050) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 117112149942421) (lf 137999849668640) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 7453313359374526644262) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236565) (lf 1026904286380720152) (lf 18143888236565) (lf 18143888236565)) (node (lf 864795044384964764) (lf 8486511185782886891584) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 14832853205) (lf 1130512371275055172) (lf 14832853205) (lf 14832853205)) (node (lf 3293467) (lf 1071965570348023878) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597579) (lf 3473749) (lf 1597579) (lf 1597579)) (node (lf 1035927981531652258) (lf 9150548925446248644652) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118211393167559) (lf 1117009263874408532) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781959) (lf 7453151215494289850380) (lf 16577781959) (lf 16577781959))) (node (node (lf 7526974222789667537028) (lf 85771236016156) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 1035927976698921014) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 1130500272620437512) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 738675003700281370) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 99516339626117) (lf 702645113209454616) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639155) (lf 1117004865827602490) (lf 12416639155) (lf 12416639155)) (node (lf 14430134471) (lf 137999715794980) (lf 14430134471) (lf 14430134471)) (node (lf 8523604031) (lf 828755795293700138) (lf 8523604031) (lf 8523604031))) (node (node (lf 4228128799) (lf 981870486714007580) (lf 4228128799) (lf 4228128799)) (node (lf 105565935550638) (lf 9150503904843137646664) (lf 105565935550638) (lf 105565935550638)) (node (lf 69825364418591) (lf 138004682096720) (lf 69825364418591) (lf 69825364418591)) (lf 3227943))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 12416589961) (lf 819754095744565300) (lf 12416589961) (lf 12416589961)) (node (lf 48933166964745) (lf 117656200806486) (lf 48933166964745) (lf 48933166964745)) (node (lf 2040037) (lf 1071933684510359564) (lf 2040037) (lf 2040037))) (node (node (lf 1695883) (lf 128652189450298) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 900819989488533558) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 1130496974353940492) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 91264834125856) (lf 2007219) (lf 2007219))) (node (node (lf 117659959230610) (lf 864774699795087384) (lf 117659959230610) (lf 117659959230610)) (node (lf 66524279136281) (lf 1053968763756265530) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332287332425) (lf 1130504672948715562) (lf 53332287332425) (lf 53332287332425)) (node (lf 3252619) (lf 7453367412465659838520) (lf 3252619) (lf 3252619))) (node (node (lf 87046201075363972919820304) (lf 9150503880653881835548) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115490054320) (lf 1008916275210747976) (lf 106115490054320) (lf 106115490054320)) (node (lf 53332690018385) (lf 1071931485487104008) (lf 53332690018385) (lf 53332690018385)) (lf 3375413))) (node (node (node (lf 9740205143286557491204) (lf 3285391) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 129204227498147) (lf 900818889976905780) (lf 129204227498147) (lf 129204227498147)) (node (lf 58829979639883) (lf 1117012562812010586) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224435015574619766954) (lf 8781532961585907662860) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 11879456905) (lf 1117004867103031372) (lf 11879456905) (lf 11879456905)) (node (lf 864788446912544912) (lf 1026920778115612726) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107586627) (lf 1130534358286712852) (lf 6107586627) (lf 6107586627)) (node (lf 2023543) (lf 6789149506826970382372) (lf 2023543) (lf 2023543))) (node (node (lf 50029859676187) (lf 9150539907251877609496) (lf 50029859676187) (lf 50029859676187)) (node (lf 136901614280857) (lf 8043735284817523802176) (lf 136901614280857) (lf 136901614280857)) (node (lf 1558297154224275530) (lf 1130534360165761072) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326221) (lf 891817185730150462) (lf 3326221) (lf 3326221))) (node (node (lf 1351717) (lf 1008892085954936860) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 9150539935839179931724) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913024067) (lf 8781478916191355863048) (lf 6913024067) (lf 6913024067)) (lf 3277119)))) (node (node (node (node (lf 286731) (lf 3244363) (lf 286731) (lf 286731)) (node (lf 125906229436549) (lf 1053936877918699564) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412634141899923931268) (lf 9150593983432754987092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029808365639) (lf 999873890375893000) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 42333143932933) (lf 810731505138958360) (lf 42333143932933) (lf 42333143932933)) (node (lf 6936768500368374268044) (lf 1035926878798266420) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1495239061920104460) (lf 126452293828710) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826438291535) (lf 7231952420594004721684) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46732801187861) (lf 136348770959472) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 105561572507706) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098995421161226388) (lf 138001460477984) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056411) (lf 8781478932684030279718) (lf 2056411) (lf 2056411))) (node (node (lf 1279039888305635348) (lf 1116976278525575192) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 69823350956087) (lf 1008911878103760960) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305037) (lf 1130534361507938372) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 122052099637328) (lf 3490077) (lf 3490077)))) (node (node (node (lf 873787397950750852) (lf 3178841) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1368229) (lf 1008900882987483180) (lf 1368229) (lf 1368229)) (node (lf 127008023109831) (lf 981902374027870294) (lf 127008023109831) (lf 127008023109831)) (node (lf 127008828350631) (lf 8781316788803793485836) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 139271) (lf 1053936880133685292) (lf 139271) (lf 139271)) (node (lf 7449600047) (lf 100064014319670) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 1130512367248523272) (lf 7449747535) (lf 7449747535)) (node (lf 62129856716849) (lf 6789149501329412243482) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6641530511650192507012) (lf 8486313005409049673752) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416639143) (lf 116556688949306) (lf 12416639143) (lf 12416639143)) (node (lf 16577650887) (lf 1130500274633703462) (lf 16577650887) (lf 16577650887)) (node (lf 1040481) (lf 882798991359115306) (lf 1040481) (lf 1040481))) (node (node (lf 6375858207) (lf 8043645193033766928412) (lf 6375858207) (lf 6375858207)) (node (lf 35738356162593) (lf 954873079682203720) (lf 35738356162593) (lf 35738356162593)) (node (lf 105785658228184424395685918) (lf 5460866824533992112136) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3162411))) (node (node (node (lf 13221601413) (lf 3391845) (lf 13221601413) (lf 13221601413)) (node (lf 828759099600830600) (lf 7822284277342989189172) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933703852041) (lf 8634085152666482901082) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925227) (lf 6789149493632830849036) (lf 1925227) (lf 1925227))) (node (node (lf 1140957193) (lf 981890281211904064) (lf 1140957193) (lf 1140957193)) (node (lf 62125695672337) (lf 8265096208204882935862) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418185) (lf 1130512367516958732) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023603) (lf 101160438923296) (lf 2023603) (lf 2023603))) (node (node (lf 18143619751945) (lf 8265042148516679974936) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524816023577) (lf 128651317035066) (lf 66524816023577) (lf 66524816023577)) (node (lf 48933972287513) (lf 1130514568553513002) (lf 48933972287513) (lf 48933972287513)) (node (lf 3350935) (lf 891813887195267128) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 8486457122796149047324) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 9150611991234194735176) (lf 5033746499) (lf 5033746499)) (node (lf 6510338081) (lf 7231871349203642138632) (lf 6510338081) (lf 6510338081)) (lf 3506485))) (node (node (node (lf 13490004101) (lf 3359091) (lf 13490004101) (lf 13490004101)) (node (lf 1053936882281627786) (lf 8412670159695316156468) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99740291233317385855918090) (lf 1035951067114553440) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906726061) (lf 7231817312605183361044) (lf 15906726061) (lf 15906726061))) (node (node (lf 3422773267) (lf 1053962166686400519) (lf 3422773267) (lf 3422773267)) (node (lf 3557187619) (lf 1035927978309894198) (lf 3557187619) (lf 3557187619)) (node (lf 14295916739) (lf 1130496975293464602) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 792723700276658212) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738740763) (lf 963853890657894424) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622809) (lf 954868682575216704) (lf 16711622809) (lf 16711622809)) (node (lf 122610379350219) (lf 1130514569493037112) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260687) (lf 891820483728162884) (lf 3260687) (lf 3260687))) (node (node (lf 10773348923200854310916) (lf 1026906485403975708) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042086981) (lf 1026932872743518284) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772475619) (lf 7305793433487435923464) (lf 15772475619) (lf 15772475619)) (lf 3178821)))) (node (node (node (node (lf 548899) (lf 3211601) (lf 548899) (lf 548899)) (node (lf 10846928735012479320070) (lf 864785694911365164) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630279) (lf 1026937271729553492) (lf 1630279) (lf 1630279)) (node (lf 65427854647335) (lf 6051198665889813790732) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 81000834017446539126980612) (lf 1008889885857349643) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 98964503134260) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 1117021358905032810) (lf 121509793800333) (lf 121509793800333)) (node (lf 110621361578709332299202606) (lf 8781478922788425629716) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 99516071190675) (lf 136348771008632) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002839869819446395028) (lf 1053952271081603130) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775721031) (lf 16844980256) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007261) (lf 891803991590617126) (lf 2007261) (lf 2007261))) (node (node (lf 103914386186381) (lf 8412526031313100505116) (lf 103914386186381) (lf 103914386186381)) (node (lf 96111964126363120197550110) (lf 1035933474928508992) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832738461) (lf 1130525565549002822) (lf 14832738461) (lf 14832738461)) (lf 3244321))) (node (node (node (lf 2483101701) (lf 3342681) (lf 2483101701) (lf 2483101701)) (node (lf 1515687) (lf 1035922480751755308) (lf 1515687) (lf 1515687)) (node (lf 1035945575865450695) (lf 1008923972731666518) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 135805189808295) (lf 693631314334793740) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 253959) (lf 918833289358835764) (lf 253959) (lf 253959)) (node (lf 16040468655) (lf 8265006136212335362102) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 1130525561388253192) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 828746999737548826) (lf 811091) (lf 811091))) (node (node (lf 7822230220957683957892) (lf 8264961083723387158552) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16577454263) (lf 1035947767908483130) (lf 16577454263) (lf 16577454263)) (node (lf 66526426882133) (lf 1130511269750145062) (lf 66526426882133) (lf 66526426882133)) (node (lf 991297) (lf 7231979457584931782704) (lf 991297) (lf 991297))) (node (node (lf 35736342732825) (lf 9150449837458353291292) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362543153) (lf 8265105225299742343240) (lf 4362543153) (lf 4362543153)) (node (lf 123710025162959) (lf 693629115311538184) (lf 123710025162959) (lf 123710025162959)) (lf 3309867))) (node (node (node (lf 7231862348606289805445) (lf 3359079) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 58827831877675) (lf 8486367063997741006900) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490512069) (lf 8634112174264247173210) (lf 13490512069) (lf 13490512069)) (node (lf 1630363545429098538) (lf 792710506137124876) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 2214731785) (lf 105560632983563) (lf 2214731785) (lf 2214731785)) (node (lf 91882494649641645491191824) (lf 963870383332311094) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 101553901283135817486237712) (lf 1130534357749841932) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859795) (lf 891820483057057824) (lf 1859795) (lf 1859795))) (node (node (lf 48930482233353) (lf 900803496814116888) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953526455) (lf 8043681241621995257920) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769369) (lf 1130534359763107882) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260681) (lf 1071957873766563896) (lf 3260681) (lf 3260681))) (node (node (lf 11476967587) (lf 8265105201110486532124) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 1035937873914544200) (lf 15235326147) (lf 15235326147)) (node (lf 15101313244) (lf 747672310840082440) (lf 15101313244) (lf 15101313244)) (lf 3211577))) (node (node (node (lf 13490135177) (lf 3539315) (lf 13490135177) (lf 13490135177)) (node (lf 26941055131661) (lf 954862085505450036) (lf 26941055131661) (lf 26941055131661)) (node (lf 129207314784459) (lf 123153758945376) (lf 129207314784459) (lf 129207314784459)) (node (lf 1067481769849749676) (lf 828743699054985236) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10403094675) (lf 123152819290119) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 100064014762038) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 1130511268944838682) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 7305793448880598712356) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590957989897477251082) (lf 9150566928849641881624) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414164371814629402) (lf 8265123235300205346880) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245001371) (lf 1130525564609478712) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 107758045757508) (lf 3178773) (lf 3178773))) (node (node (lf 99517413499043) (lf 9150638988642703196188) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289283) (lf 1035940072937799756) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442787) (lf 8781532959386884407304) (lf 15772442787) (lf 15772442787)) (lf 3342661))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 90117) (lf 90117)) (node (lf 15369347237) (lf 819749694074175532) (lf 15369347237) (lf 15369347237)) (node (lf 117111478853765) (lf 963886876006727764) (lf 117111478853765) (lf 117111478853765)) (node (lf 1603336999258325028) (lf 8781541966586139164680) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 614411) (lf 3473785) (lf 614411) (lf 614411)) (node (lf 1351106279510409228) (lf 1008905280094470196) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8634058123378647646346) (lf 1117018059967430756) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856897071) (lf 738671708655091732) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1728659) (lf 126451354222603) (lf 1728659) (lf 1728659)) (node (lf 31339638579237) (lf 981890277923356730) (lf 31339638579237) (lf 31339638579237)) (node (lf 1531272257522515988) (lf 1130525562596212762) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16577781975) (lf 7010591501604692099110) (lf 16577781975) (lf 16577781975))) (node (node (lf 981870491076804746) (lf 1008889887871205400) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12685058221) (lf 9150566950839874437184) (lf 12685058221) (lf 12685058221)) (node (lf 9224362949183415074970) (lf 138001460625470) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162395) (lf 909835982286176326) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597573) (lf 3375445) (lf 1597573) (lf 1597573)) (node (lf 12282290339) (lf 954857686519414828) (lf 12282290339) (lf 12282290339)) (node (lf 98531217785703672605851654) (lf 1053958868554301524) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 7010429357724455305228) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835717) (lf 85771235573788) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 981884780365168694) (lf 4228259887) (lf 4228259887)) (node (lf 1062970472097464460) (lf 1130493675550572552) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131407344877742) (lf 81369766690836) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516071190661) (lf 8486204919017992585240) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512784544570728498) (lf 981896874993221690) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 12618104422856315822150) (lf 1130507971080994852) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 8523800671) (lf 792726998811541546) (lf 8523800671) (lf 8523800671))) (node (node (lf 8117414155484147122316) (lf 819740901605031964) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105565935550638) (lf 105561572900928) (lf 105565935550638) (lf 105565935550638)) (node (lf 52232909938767) (lf 1130534361910591562) (lf 52232909938767) (lf 52232909938767)) (lf 3309861))) (node (node (node (lf 4630683653) (lf 3162463) (lf 4630683653) (lf 4630683653)) (node (lf 12416491657) (lf 94566456623148) (lf 12416491657) (lf 12416491657)) (node (lf 40136939708425) (lf 1035945570495938646) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040039) (lf 891789696731185164) (lf 2040039) (lf 2040039))) (node (node (lf 1433745) (lf 119856096297018) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 9150449851752004452406) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 137998104789004) (lf 16040714443) (lf 16040714443)) (node (lf 2056437) (lf 828753594659684384) (lf 2056437) (lf 2056437))) (node (node (lf 14429905043) (lf 8412580072309605793816) (lf 14429905043) (lf 14429905043)) (node (lf 31339772813337) (lf 1117015860944044090) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526426882121) (lf 1130525563401519142) (lf 66526426882121) (lf 66526426882121)) (node (lf 3187075) (lf 7305766438277950718008) (lf 3187075) (lf 3187075))) (node (node (lf 87045020344130017658339344) (lf 900805695837372444) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115624304824) (lf 9150566955237920948296) (lf 106115624304824) (lf 106115624304824)) (node (lf 123160269340878) (lf 891787497707929608) (lf 123160269340878) (lf 123160269340878)) (lf 3244337))) (node (node (node (lf 9739988966106397196292) (lf 3162479) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884532267570048622602) (lf 8265042163909842763828) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1663051) (lf 1053962168028708954) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234498250) (lf 828739303156154380) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 5436219409) (lf 1008916274136809479) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 1008906379606097974) (lf 11879686289) (lf 11879686289)) (node (lf 5839167571) (lf 1103483073708097556) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 111056043720736) (lf 2007269) (lf 2007269))) (node (node (lf 12416393353) (lf 8412670144302153367576) (lf 12416393353) (lf 12416393353)) (node (lf 136901614297241) (lf 8265060184905422045248) (lf 136901614297241) (lf 136901614297241)) (node (lf 1794139) (lf 138000521101360) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 882809986475393086) (lf 3244301) (lf 3244301))) (node (node (lf 12013887651) (lf 8265123215508996046876) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 109959619412040) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 7453313342881852227592) (lf 7181475939) (lf 7181475939)) (lf 3506491)))) (node (node (node (node (lf 155655) (lf 3490121) (lf 155655) (lf 155655)) (node (lf 99517413499013) (lf 819749698637578284) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182341) (lf 9150566961834990714964) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369543845) (lf 74772696924168) (lf 15369543845) (lf 15369543845))) (node (node (lf 1663115) (lf 3416479) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 9150611980239078457396) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 9150639029324633423974) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833839) (lf 6789194534027151147028) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 29139004497941) (lf 128652189614186) (lf 29139004497941) (lf 29139004497941)) (node (lf 1387137825643986964) (lf 1053947873035026490) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510330671253) (lf 138000118136864) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693419988264353848) (lf 828753596270444582) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 18143888236557) (lf 1035911484695953432) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 8634085138372831739968) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 138001863278660) (lf 14832853197) (lf 14832853197)) (node (lf 3326235) (lf 1071967769371213898) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (node (lf 11879637157) (lf 8265123224305089069100) (lf 11879637157) (lf 11879637157)) (node (lf 127008023060679) (lf 116556689178708) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 666609716033650700) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046280383705464964) (lf 1116978478823964700) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 1053942375476838454) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 1130504670667014152) (lf 5436465227) (lf 5436465227)) (node (lf 1076488969238724782) (lf 828746997589868570) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 117108525670533) (lf 7379508360984463310872) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091751) (lf 112158642372666) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 1130525563267301412) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826438225983) (lf 828755795830571050) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375612447) (lf 1008892084880883740) (lf 6375612447) (lf 6375612447)) (node (lf 12819284142) (lf 918844283602698312) (lf 12819284142) (lf 12819284142)) (node (lf 105785658228184424664186958) (lf 138003608223832) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3260711))) (node (node (node (lf 13221568645) (lf 3342687) (lf 13221568645) (lf 13221568645)) (node (lf 1515697) (lf 9150404814656219037748) (lf 1515697) (lf 1515697)) (node (lf 48933703852101) (lf 1117010363788755030) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876169) (lf 6789140486433576091660) (lf 1876169) (lf 1876169))) (node (node (lf 1695919) (lf 136348770959418) (lf 1695919) (lf 1695919)) (node (lf 35737416622125) (lf 7822338321638029361206) (lf 35737416622125) (lf 35737416622125)) (node (lf 1071978770998051014) (lf 1130500272888872972) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056439) (lf 891809487940616224) (lf 2056439) (lf 2056439))) (node (node (lf 14362787992) (lf 7527172385566955733016) (lf 14362787992) (lf 14362787992)) (node (lf 35737953542169) (lf 126451354222650) (lf 35737953542169) (lf 35737953542169)) (node (lf 66526963769429) (lf 1130507971483648042) (lf 66526963769429) (lf 66526963769429)) (node (lf 3285391) (lf 882806687403638840) (lf 3285391) (lf 3285391))) (node (node (lf 87046201075363972919787536) (lf 7896161312436369653788) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1597507) (lf 9150593976835685220424) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 7305649318299359805448) (lf 53332690018337) (lf 53332690018337)) (lf 3391797))) (node (node (node (lf 9740205143287027277830) (lf 3309935) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 783720904639398026) (lf 7822338320538517733428) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 58829979607107) (lf 1026943867859796064) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224444022773874507946) (lf 891789697939456012) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 96766755176584) (lf 1008922871206674443) (lf 96766755176584) (lf 96766755176584)) (node (lf 1466419) (lf 9150611981338590085174) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 137999044313114) (lf 6107586579) (lf 6107586579)) (node (lf 8523817079) (lf 6789167521225479897124) (lf 8523817079) (lf 8523817079))) (node (node (lf 50029725442067) (lf 954846692342661144) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953526425) (lf 8265096213702441074752) (lf 12953526425) (lf 12953526425)) (node (lf 1558297154224275482) (lf 1130507972423172152) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162383) (lf 909831584239665214) (lf 3162383) (lf 3162383))) (node (node (lf 55528894341157) (lf 9150593952646429409308) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505183301) (lf 9150548943038434689100) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772459235) (lf 7231979435594699227144) (lf 15772459235) (lf 15772459235)) (lf 3309887)))) (node (node (node (node (lf 548875) (lf 3342667) (lf 548875) (lf 548875)) (node (lf 8412526040113556504708) (lf 94566456180780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 1008922873220038740) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 56631493189671) (lf 1071931485487562760) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 42334217805837) (lf 864774695634010119) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 1053941276368257076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1495237412451287052) (lf 1117019159881777254) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438291503) (lf 7305739396888977145876) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83417800140907063963435012) (lf 8456634379) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 981894675969933370) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 134703462531104) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056429) (lf 7231979452087373643814) (lf 2056429) (lf 2056429))) (node (node (lf 1279038238836817932) (lf 83571340345368) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823350956079) (lf 1026926275673751616) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101304989) (lf 1130514570432561222) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 130849266401360) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3211609) (lf 1089541) (lf 1089541)) (node (lf 12416589991) (lf 8634112148975479734316) (lf 12416589991) (lf 12416589991)) (node (lf 963883583378350274) (lf 9150566962934502342742) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 135805726941383) (lf 6051225687487578062860) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 253969) (lf 1116987274916986924) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 7379562420672666271798) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 1130514566271811592) (lf 5302214727) (lf 5302214727)) (node (lf 7583965233) (lf 6789167515727921758234) (lf 7583965233) (lf 7583965233))) (node (node (lf 7822122132367603810436) (lf 810731503327019032) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16577405111) (lf 117655261069370) (lf 16577405111) (lf 16577405111)) (node (lf 1108007568553951430) (lf 1103483074916057126) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1040449) (lf 891806190613872682) (lf 1040449) (lf 1040449))) (node (node (lf 18144022470681) (lf 8265006121918684200988) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592305) (lf 9150539933640156676168) (lf 4362592305) (lf 4362592305)) (node (lf 105785658223678075989245982) (lf 6789068426640514777096) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3195179))) (node (node (node (lf 11074183301) (lf 3457381) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 7896071253637961613364) (lf 1400875) (lf 1400875)) (node (lf 12101460473106039095364) (lf 1008926170815397978) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 61030076604459) (lf 6789167508031340363788) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731789) (lf 1008911876090232839) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 8412670160794827784246) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62128917192781) (lf 1130514566540247052) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056419) (lf 101160975794208) (lf 2056419) (lf 2056419))) (node (node (lf 48930482233365) (lf 8412616101106624823320) (lf 48930482233365) (lf 48930482233365)) (node (lf 11511308769138242404376) (lf 136347495825466) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 66526426865689) (lf 138000118448170) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178761) (lf 909828285167910968) (lf 3178761) (lf 3178761))) (node (node (lf 2885984291) (lf 954848890426392604) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 1026930674659786824) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 7305658325498614562824) (lf 53332287299617) (lf 53332287299617)) (lf 3522869))) (node (node (node (lf 10268844169) (lf 3391859) (lf 10268844169) (lf 10268844169)) (node (lf 1053937981793255562) (lf 8486457135990288580660) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 99740291233317385788735498) (lf 1035951068054077536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676941) (lf 693635712381304852) (lf 15906676941) (lf 15906676941))) (node (node (lf 5570256915) (lf 119856096477274) (lf 5570256915) (lf 5570256915)) (node (lf 3557187603) (lf 1053942375879884854) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 1130500273828397082) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 828752496758816804) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738707987) (lf 9150548914451132366872) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576115739) (lf 8043744292016778559552) (lf 34638576115739) (lf 34638576115739)) (node (lf 121510733373595) (lf 138001057972280) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293455) (lf 891820484265033796) (lf 3293455) (lf 3293455))) (node (node (lf 11611185315) (lf 8634112140179386712092) (lf 11611185315) (lf 11611185315)) (node (lf 97926090784102505085681668) (lf 9150611993433217990732) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007363) (lf 882780299124572168) (lf 15504007363) (lf 15504007363)) (lf 3195205)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 7822320301741961707564) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 47833655337027) (lf 8634112170965712289876) (lf 47833655337027) (lf 47833655337027)) (node (lf 13208400242012121219142) (lf 6124985642184786214924) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 81000834017453136398098442) (lf 1116976279800709144) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8707709976289488437388) (lf 1116991672091082804) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 136347898544240) (lf 130305886822541) (lf 130305886822541)) (node (lf 110621361574202983892762670) (lf 7305793440084505690132) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 117108257235091) (lf 7379400274593406222360) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857884217955877012) (lf 109958679560250) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641470535) (lf 138003608223776) (lf 52232641470535) (lf 52232641470535)) (node (lf 1941725) (lf 909818389563260966) (lf 1941725) (lf 1941725))) (node (node (lf 846763051944411276) (lf 8486313007608072929308) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 96114251527134608856825886) (lf 1035933475868033088) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1826911) (lf 1130534361642156102) (lf 1826911) (lf 1826911)) (lf 3277089))) (node (node (node (lf 4630585349) (lf 3359067) (lf 4630585349) (lf 4630585349)) (node (lf 1368201) (lf 1053936878321745964) (lf 1368201) (lf 1368201)) (node (lf 1035945575865442498) (lf 1026938370301657174) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9076870067985174806694) (lf 738667307118886924) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385055) (lf 954862086377865268) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 8412580088802280210486) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 1130534357481406472) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 8781478926086960513050) (lf 811059) (lf 811059))) (node (node (lf 7822230220957885309060) (lf 819738702581776408) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16577388711) (lf 1053962166686400570) (lf 16577388711) (lf 16577388711)) (node (lf 48934106603545) (lf 1130512369261789222) (lf 48934106603545) (lf 48934106603545)) (node (lf 925793) (lf 7305793455477668479024) (lf 925793) (lf 925793))) (node (node (lf 53328528777241) (lf 864776898818342940) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362477601) (lf 963880278936961096) (lf 4362477601) (lf 4362477601)) (node (lf 122610245099727) (lf 738665108095631368) (lf 122610245099727) (lf 122610245099727)) (lf 3457325))) (node (node (node (lf 73735) (lf 3408231) (lf 73735) (lf 73735)) (node (lf 58827831894059) (lf 864790092018352180) (lf 58827831894059) (lf 58827831894059)) (node (lf 110514274869385) (lf 1035947768579670106) (lf 110514274869385) (lf 110514274869385)) (node (lf 1630361895557480490) (lf 7231952416195958210572) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3288473609) (lf 1116998270033264704) (lf 3288473609) (lf 3288473609)) (node (lf 11216124835161333678096) (lf 9150548930943806783542) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553901350691461298487312) (lf 1130488178797658132) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859763) (lf 107757508788256) (lf 1859763) (lf 1859763))) (node (node (lf 48932092911641) (lf 7822338305145354944536) (lf 48932092911641) (lf 48932092911641)) (node (lf 106115288719513) (lf 8265042170506912530496) (lf 106115288719513) (lf 106115288719513)) (node (lf 66526426767385) (lf 1130504673351368752) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293449) (lf 999900278654959672) (lf 3293449) (lf 3293449))) (node (node (lf 12013838499) (lf 8634040082585348653084) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 1053952271484534856) (lf 13624729795) (lf 13624729795)) (node (lf 1843422) (lf 7305676339897124077576) (lf 1843422) (lf 1843422)) (lf 3359035))) (node (node (node (lf 900803498022609028) (lf 3252619) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 24741897609229) (lf 963869283820683316) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314768067) (lf 1117015861346893920) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 882786895388737556) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 1117015862219309152) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 1116992771602710582) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 1130512368456482842) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 882795692824231972) (lf 7986667575) (lf 7986667575))) (node (node (lf 85232590957989897410068490) (lf 981868290106933272) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 8412697187890150195264) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 120410684874907) (lf 1130534360702631992) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 999906875724660804) (lf 3195157) (lf 3195157))) (node (node (lf 125905692565667) (lf 1053928083168247836) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 1117004865827897420) (lf 125907840311491) (lf 125907840311491)) (node (lf 8634112179769926238370) (lf 7453376393276635529224) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (node (lf 12148056197) (lf 8633895976193365557292) (lf 12148056197) (lf 12148056197)) (node (lf 125908377247941) (lf 9150548947436481200212) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603336999258325028) (lf 909801896888844296) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1155211) (lf 3539321) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 9150593965840568942644) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634058124478159274122) (lf 125352782200932) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826572574767) (lf 6789149498030877360148) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013756563) (lf 126452293746699) (lf 12013756563) (lf 12013756563)) (node (lf 29140480991253) (lf 1008911876090232890) (lf 29140480991253) (lf 29140480991253)) (node (lf 1531270608053633044) (lf 1130534358689366042) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781943) (lf 7231952430489609371686) (lf 16577781943) (lf 16577781943))) (node (node (lf 119857170497674) (lf 1026904285441196056) (lf 119857170497674) (lf 119857170497674)) (node (lf 12685058205) (lf 981890280339488832) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956382669815962) (lf 1130525565012131902) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195163) (lf 108857557385286) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204363) (lf 3391829) (lf 1204363) (lf 1204363)) (node (lf 12282355879) (lf 9150539918246993887276) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821735768226848774) (lf 9150639019429028773972) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040911047) (lf 7231790286609372577804) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552966797) (lf 954848892238331932) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 1008906378532044854) (lf 7449485359) (lf 7449485359)) (node (lf 8707854107422429315212) (lf 1130494775062216712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1076488969238724782) (lf 999880487445659668) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 117108257235077) (lf 702645112269930520) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512781245968695334) (lf 1035940071326974010) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 122609976631495) (lf 1130512369127571492) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523735135) (lf 7231952432688632627242) (lf 8523735135) (lf 8523735135))) (node (node (lf 990895282651824268) (lf 819740902544556060) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12886466742) (lf 1116998269160849472) (lf 12886466742) (lf 12886466742)) (node (lf 69825364451415) (lf 16845045840) (lf 69825364451415) (lf 69825364451415)) (lf 3162407))) (node (node (node (lf 9463472261) (lf 3244383) (lf 9463472261) (lf 9463472261)) (node (lf 1515685) (lf 1116987274044571692) (lf 1515685) (lf 1515685)) (node (lf 48933703852103) (lf 1053959969005453398) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892553) (lf 76971182915596) (lf 1892553) (lf 1892553))) (node (node (lf 1695889) (lf 128649974464519) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 864791192469504054) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 1130493675819008012) (lf 14966972615) (lf 14966972615)) (node (lf 2007267) (lf 891803990382395424) (lf 2007267) (lf 2007267))) (node (node (lf 12215058578) (lf 864774698855563288) (lf 12215058578) (lf 12215058578)) (node (lf 66524279136309) (lf 123153758814266) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106505241) (lf 1130534359494672422) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195139) (lf 855785090176237624) (lf 3195139) (lf 3195139))) (node (node (lf 87046200935750735069642768) (lf 7822338307344378200092) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115624304816) (lf 981894678385999944) (lf 106115624304816) (lf 106115624304816)) (node (lf 122610177982670) (lf 909801896485847048) (lf 122610177982670) (lf 122610177982670)) (lf 3260721))) (node (node (node (lf 79791760533807327459983364) (lf 3244399) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884532267569981440010) (lf 900818889037381684) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50032947060803) (lf 1117012562409291866) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224444023324234498218) (lf 8781478918390379118604) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 9731940489) (lf 1008916277022687304) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766673) (lf 9150593966940080570422) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107603027) (lf 1130504671472320532) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 1071967769371164704) (lf 2007253) (lf 2007253))) (node (node (lf 101165338624136) (lf 8486457120597125791768) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953526453) (lf 918839884616663104) (lf 12953526453) (lf 12953526453)) (node (lf 52232909905947) (lf 138000521166896) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260685) (lf 8781532989073698357310) (lf 3260685) (lf 3260685))) (node (node (lf 15235113123) (lf 9150566931048665137180) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 1117002667207360584) (lf 1613893) (lf 1613893)) (node (lf 6778806339) (lf 828737103596027912) (lf 6778806339) (lf 6778806339)) (lf 3211583)))) (node (node (node (node (lf 548871) (lf 3162443) (lf 548871) (lf 548871)) (node (lf 125906229502117) (lf 864785690750566444) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 8486511196778003169364) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074083391570215076) (lf 999873890375827464) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 1026919679543509044) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 1053968765098475622) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324303) (lf 792714904183635988) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46731190542357) (lf 136347495825415) (lf 46731190542357) (lf 46731190542357)) (node (lf 1387139475112755220) (lf 105560632983610) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1098999269653364932) (lf 138000520839200) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905708437688) (lf 828753596807315494) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 15944730714125) (lf 1035911485635477528) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 1008911877164236864) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853149) (lf 138001863344196) (lf 14832853149) (lf 14832853149)) (node (lf 3375389) (lf 999910174259609674) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3539285) (lf 1597587) (lf 1597587)) (node (lf 12416508069) (lf 8634058105779951190060) (lf 12416508069) (lf 12416508069)) (node (lf 118211393151171) (lf 1117009264277127252) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407143526599) (lf 666609716570521612) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046286980976582794) (lf 85771236130844) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 100063074795574) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 1130507969201946632) (lf 5436465223) (lf 5436465223)) (node (lf 7584211025) (lf 882790193923620890) (lf 7584211025) (lf 7584211025))) (node (node (lf 117110136348821) (lf 7896017195049270280216) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819308727) (lf 1008922871206674490) (lf 12819308727) (lf 12819308727)) (node (lf 14967038151) (lf 1130534359360454692) (lf 14967038151) (lf 14967038151)) (node (lf 1040505) (lf 855777393594843178) (lf 1040505) (lf 1040505))) (node (node (lf 4228112411) (lf 85770363158556) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 7896161336625625464904) (lf 1581121) (lf 1581121)) (node (lf 105784551419033653416149022) (lf 138004682096728) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3309863))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 1450121) (lf 819754096684089396) (lf 1450121) (lf 1450121)) (node (lf 44535120437257) (lf 8412724223781565628506) (lf 44535120437257) (lf 44535120437257)) (node (lf 2040009) (lf 7231862344203410636812) (lf 2040009) (lf 2040009))) (node (node (lf 113261375783050) (lf 900825483422728199) (lf 113261375783050) (lf 113261375783050)) (node (lf 62126769446959) (lf 918834387058524214) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843434569) (lf 1130504670935449612) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023651) (lf 891813885987192864) (lf 2023651) (lf 2023651))) (node (node (lf 14362787986) (lf 7822320290746845429784) (lf 14362787986) (lf 14362787986)) (node (lf 66524816023605) (lf 126452293746746) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332287332377) (lf 1130511270018580522) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293443) (lf 882806687940509752) (lf 3293443) (lf 3293443))) (node (node (lf 87046201075363972785569808) (lf 8265096193911231774748) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 4765294659) (lf 1008916276150272072) (lf 4765294659) (lf 4765294659)) (node (lf 6510338129) (lf 738665111048454152) (lf 6510338129) (lf 6510338129)) (lf 3424565))) (node (node (node (lf 9731907717) (lf 3342703) (lf 9731907717) (lf 9731907717)) (node (lf 8633859947400709554314) (lf 918833287546896436) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99739700883462732043010058) (lf 9150612004428334268512) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726117) (lf 6051225691885624573972) (lf 15906726117) (lf 15906726117))) (node (node (lf 1204243) (lf 1117009265149542484) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 1026920779055136822) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 1130493676758532122) (lf 14430150867) (lf 14430150867)) (node (lf 8121147495) (lf 765702102512386084) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738724379) (lf 8265105198911463276568) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711688377) (lf 954868681635692608) (lf 16711688377) (lf 16711688377)) (node (lf 1558297154224209946) (lf 1103490772705525816) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211535) (lf 104459510874174) (lf 3211535) (lf 3211535))) (node (node (lf 55528894275589) (lf 1008892086894460956) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042054213) (lf 981896877409255500) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 7305766411889671651336) (lf 15369789635) (lf 15369789635)) (lf 3350935)))) (node (node (node (node (lf 286739) (lf 3457357) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 8633941012189639344172) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 1026937270790029396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 65428391780423) (lf 5682263784414951669772) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 80999653353768227677749252) (lf 954846693215076376) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 1053941277307781172) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793849541) (lf 1117021358502314090) (lf 121509793849541) (lf 121509793849541)) (node (lf 110620845065368920025317422) (lf 828743700665794580) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 83418980732527781374738436) (lf 9329164400) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424759972) (lf 1008916274136809530) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653250196) (lf 138001997414432) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056413) (lf 7305793449980110340134) (lf 2056413) (lf 2056413))) (node (node (lf 1279039888305586188) (lf 1116976278928293912) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 69823216705591) (lf 9150611986836148224064) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832804045) (lf 138001997496390) (lf 14832804045) (lf 14832804045)) (node (lf 3178785) (lf 1071978764487606360) (lf 3178785) (lf 3178785)))) (node (node (node (lf 872488965) (lf 3227993) (lf 872488965) (lf 872488965)) (node (lf 11879637129) (lf 1035922479812231212) (lf 11879637129) (lf 11879637129)) (node (lf 1035941177416278210) (lf 1008923971792142422) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 135805726941351) (lf 6789095450437302304780) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647185) (lf 94566456066055) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 7822284278442500816950) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 137997836746760) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 8781415875692177211418) (lf 974931) (lf 974931))) (node (node (lf 7822230220957885309074) (lf 9150395792063801491480) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819292339) (lf 117656200593466) (lf 12819292339) (lf 12819292339)) (node (lf 53332287348821) (lf 1130504672680280102) (lf 53332287348821) (lf 53332287348821)) (node (lf 991345) (lf 828759094365454384) (lf 991345) (lf 991345))) (node (node (lf 35736342749213) (lf 8633941003393546321948) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592289) (lf 954873080621727816) (lf 4362592289) (lf 4362592289)) (node (lf 123710025195735) (lf 7305577260705321746440) (lf 123710025195735) (lf 123710025195735)) (lf 3244331))) (node (node (node (lf 13221666949) (lf 3506533) (lf 13221666949) (lf 13221666949)) (node (lf 32438747504683) (lf 8265006135112823734324) (lf 32438747504683) (lf 32438747504683)) (node (lf 12101460469257547055112) (lf 9150593986731289870426) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 58830516477995) (lf 765688908372852748) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288473613) (lf 1008911876090232843) (lf 3288473613) (lf 3288473613)) (node (lf 11216124835161333678124) (lf 954863184077553718) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 62128917192777) (lf 137998105182220) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056403) (lf 1071957873766367264) (lf 2056403) (lf 2056403))) (node (node (lf 48929945329673) (lf 900803495874592792) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719541) (lf 8456634426) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526963769417) (lf 138000118513706) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211529) (lf 909828285704781880) (lf 3211529) (lf 3211529))) (node (node (lf 2886000675) (lf 9150539909450900865052) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 8634112164368642523208) (lf 13624713411) (lf 13624713411)) (node (lf 15101313244) (lf 7453232278088559411208) (lf 15101313244) (lf 15101313244)) (lf 3359031))) (node (node (node (lf 110511187435657) (lf 3473779) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417261) (lf 954862084565925940) (lf 1417261) (lf 1417261)) (node (lf 129206509478091) (lf 1053965465624068192) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906676909) (lf 8781343814799604269076) (lf 15906676909) (lf 15906676909))) (node (node (lf 10109185075051814354963) (lf 1117012563684425818) (lf 10109185075051814354963) (lf 10109185075051814354963)) (node (lf 3959873587) (lf 1053942376819408950) (lf 3959873587) (lf 3959873587)) (node (lf 14698602707) (lf 1130504671874973722) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 828752497295687716) (lf 8523800663) (lf 8523800663))) (node (node (lf 85231410240267290920763402) (lf 963853891597418520) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 963875880890449984) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066955) (lf 134702523154488) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326223) (lf 8191246189211708604484) (lf 3326223) (lf 3326223))) (node (node (lf 12148056227) (lf 1035913683719208988) (lf 12148056227) (lf 12148056227)) (node (lf 97926681115943860034904068) (lf 1035940071998275660) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504007331) (lf 882780299661443080) (lf 15504007331) (lf 15504007331)) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 1138821) (lf 1138821)) (node (lf 10847144912192639614982) (lf 900814490990870572) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687899719) (lf 1035944470044786772) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400238163494748198) (lf 6272559594774731063308) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 95118293082253) (lf 83572212875288) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 864791188308705334) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464516) (lf 1130480481410842632) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131407411994831) (lf 882786896731209748) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 99516339626131) (lf 7822122132363240767512) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 1117002666804314170) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 138004682096672) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1941693) (lf 909818390100131878) (lf 1941693) (lf 1941693))) (node (node (lf 990878240020267148) (lf 810733702350274588) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 96114251527134608588390430) (lf 1053947873438023744) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690034775) (lf 138002265931850) (lf 53332690034775) (lf 53332690034775)) (lf 3326241))) (node (node (node (lf 1409392645) (lf 3391835) (lf 1409392645) (lf 1409392645)) (node (lf 12416589989) (lf 9150638997438796218412) (lf 12416589989) (lf 12416589989)) (node (lf 1646665) (lf 1026938371241181270) (lf 1646665) (lf 1646665)) (node (lf 16711999717) (lf 747674506507845644) (lf 16711999717) (lf 16711999717))) (node (node (lf 647199) (lf 1116991672963498036) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 8486367065097252634678) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 1103463281961631756) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 891797394520850458) (lf 679987) (lf 679987))) (node (node (lf 12282175635) (lf 819738703521300504) (lf 12282175635) (lf 12282175635)) (node (lf 9076653869361651925158) (lf 119854284357690) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348809) (lf 1130514568285077542) (lf 53332287348809) (lf 53332287348809)) (node (lf 925761) (lf 882802289893998640) (lf 925761) (lf 925761))) (node (node (lf 53330676293661) (lf 7822320292945868685340) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691421873) (lf 9150548940839411433544) (lf 106115691421873) (lf 106115691421873)) (node (lf 1008928926708973774) (lf 747672307484590088) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3522861))) (node (node (node (lf 319495) (lf 3359083) (lf 319495) (lf 319495)) (node (lf 58827831861283) (lf 9150449850652492824628) (lf 58827831861283) (lf 58827831861283)) (node (lf 13490512009) (lf 1035947769519194202) (lf 13490512009) (lf 13490512009)) (node (lf 131407411962059) (lf 7305739392490930634764) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957257) (lf 105561572507659) (lf 5435957257) (lf 5435957257)) (node (lf 11879702701) (lf 963870384271835190) (lf 11879702701) (lf 11879702701)) (node (lf 101553901350691461298454544) (lf 1130493676355878932) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1728691) (lf 909835981346619424) (lf 1728691) (lf 1728691))) (node (node (lf 48932092846089) (lf 9150503878454858579992) (lf 48932092846089) (lf 48932092846089)) (node (lf 136902151184567) (lf 900825486107148352) (lf 136902151184567) (lf 136902151184567)) (node (lf 103971162662587912732344344) (lf 1130507971886301232) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326217) (lf 1071957873766629432) (lf 3326217) (lf 3326217))) (node (node (lf 15235063971) (lf 963856089681149980) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 9150639012831959007304) (lf 14161600707) (lf 14161600707)) (node (lf 1843420) (lf 7305703361494888349704) (lf 1843420) (lf 1843420)) (lf 3391803))) (node (node (node (lf 106507) (lf 3375481) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 963869284760207412) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043708269824413548682) (lf 1035953266137808996) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856929895) (lf 81369766297620) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161191059) (lf 125353654616164) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 900825483422728250) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 1130514567479771162) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 891802892078989348) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407060603027) (lf 8486511163792654336024) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559221) (lf 8486484164185122619456) (lf 12953559221) (lf 12953559221)) (node (lf 9224371956933029675210) (lf 1130511271360757822) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227925) (lf 999906875724726340) (lf 3227925) (lf 3227925))) (node (node (lf 125906229436579) (lf 1116978477548830748) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182403) (lf 112158642667596) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 891787498379329544) (lf 1876069) (lf 1876069)) (lf 3211591))))) (node (node (node (node (node (lf 286725) (lf 3408201) (lf 286725) (lf 286725)) (node (lf 15369412773) (lf 819749697698054188) (lf 15369412773) (lf 15369412773)) (node (lf 117111747289221) (lf 963886876946251860) (lf 117111747289221) (lf 117111747289221)) (node (lf 195719848296484) (lf 909801897425715208) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1269899) (lf 3187075) (lf 1269899) (lf 1269899)) (node (lf 103915728511147) (lf 1008905281033994292) (lf 103915728511147) (lf 103915728511147)) (node (lf 1679437) (lf 1117018060370149476) (lf 1679437) (lf 1679437)) (node (lf 69826438324327) (lf 747678907909849108) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161240211) (lf 128650377510919) (lf 14161240211) (lf 14161240211)) (node (lf 1387139475112869924) (lf 1026926274868150330) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531272257522401300) (lf 137999715434528) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16577650871) (lf 7305739406784581795878) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286173) (lf 9150611964845915668504) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 8412724209487914467392) (lf 12684992669) (lf 12684992669)) (node (lf 15101305051) (lf 1130534361105285182) (lf 15101305051) (lf 15101305051)) (node (lf 3277083) (lf 999907975236288582) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335435) (lf 3424597) (lf 1335435) (lf 1335435)) (node (lf 15503646887) (lf 963864885774172204) (lf 15503646887) (lf 15503646887)) (node (lf 98531217821735768159698950) (lf 1053958869493825620) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 7305577262904345001996) (lf 16040911015) (lf 16040911015))) (node (node (lf 6346382602072256233604) (lf 1053928084040663068) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 1026920777309962294) (lf 3154468903) (lf 3154468903)) (node (lf 1062970472097415308) (lf 1130496974085505032) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 131407344681134) (lf 1071938082557329428) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 117110136316053) (lf 9150287705672744402968) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015777091763) (lf 1053954470104891450) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967038163) (lf 1130514568150859812) (lf 14967038163) (lf 14967038163)) (node (lf 8523735103) (lf 7305739408983605051434) (lf 8523735103) (lf 8523735103))) (node (node (lf 2214846491) (lf 918820090991296540) (lf 2214846491) (lf 2214846491)) (node (lf 12886466734) (lf 918844282663174216) (lf 12886466734) (lf 12886466734)) (node (lf 69825364418639) (lf 138003608223824) (lf 69825364418639) (lf 69825364418639)) (lf 3211559))) (node (node (node (lf 10000343173) (lf 3277151) (lf 10000343173) (lf 10000343173)) (node (lf 1351817) (lf 7084369478396991160372) (lf 1351817) (lf 1351817)) (node (lf 44535120453641) (lf 1117010363386036310) (lf 44535120453641) (lf 44535120453641)) (node (lf 16711983305) (lf 76971719786508) (lf 16711983305) (lf 16711983305))) (node (node (lf 1433739) (lf 128649974464523) (lf 1433739) (lf 1433739)) (node (lf 8781505959783715651750) (lf 900819988549009462) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040714439) (lf 1130494775330652172) (lf 16040714439) (lf 16040714439)) (node (lf 2007251) (lf 909818389160312864) (lf 2007251) (lf 2007251))) (node (node (lf 14362542226) (lf 9150449835259330035736) (lf 14362542226) (lf 14362542226)) (node (lf 35737953558553) (lf 125352782102586) (lf 35737953558553) (lf 35737953558553)) (node (lf 66526426882073) (lf 1130500274902138922) (lf 66526426882073) (lf 66526426882073)) (node (lf 3219847) (lf 7305793459875714990136) (lf 3219847) (lf 3219847))) (node (node (lf 87046201075363972919820312) (lf 8633995046589074866204) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 106115624272048) (lf 8486511190180933402696) (lf 106115624272048) (lf 106115624272048)) (node (lf 1843297) (lf 74772159660040) (lf 1843297) (lf 1843297)) (lf 3309873))) (node (node (node (lf 9740205138888510980100) (lf 3260783) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204361732267) (lf 9150485879449511854132) (lf 129204361732267) (lf 129204361732267)) (node (lf 58829979623499) (lf 119855224062042) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444023324234301610) (lf 7231979437793722482700) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11879456909) (lf 1026932874555457612) (lf 11879456909) (lf 11879456909)) (node (lf 12953460881) (lf 1008906380545622070) (lf 12953460881) (lf 12953460881)) (node (lf 6107619411) (lf 137998642053140) (lf 6107619411) (lf 6107619411)) (node (lf 2007221) (lf 130849266335776) (lf 2007221) (lf 2007221))) (node (node (lf 1269787) (lf 954846691403137048) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 7896161332227578953792) (lf 16711622837) (lf 16711622837)) (node (lf 52232909840411) (lf 1130525564072607792) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 891817185193279550) (lf 3293453) (lf 3293453))) (node (node (lf 8338730055520019054755) (lf 981870489130188828) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530236715075) (lf 954875278705459276) (lf 55530236715075) (lf 55530236715075)) (node (lf 7181492323) (lf 828737104132898824) (lf 7181492323) (lf 7181492323)) (lf 3244351)))) (node (node (node (node (lf 155659) (lf 3195211) (lf 155659) (lf 155659)) (node (lf 125905692565637) (lf 981879282807029804) (lf 125905692565637) (lf 125905692565637)) (node (lf 7822338331541218279556) (lf 1008922872280514644) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 1071931485487497224) (lf 1892455) (lf 1892455))) (node (node (lf 42333143965709) (lf 702645114081869848) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739076749) (lf 1035926877858742324) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 1117019159479058534) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324271) (lf 7010591491709087449108) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46732801155093) (lf 136347495825419) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996995749) (lf 1116998268757737530) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098999269653364884) (lf 138001057775648) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056427) (lf 8191183122324250886182) (lf 2056427) (lf 2056427))) (node (node (lf 18143888187405) (lf 9150638986443679940632) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956091) (lf 9150593972437638709312) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305045) (lf 1130525565414785092) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 1071967769371279434) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597603) (lf 3359063) (lf 1597603) (lf 1597603)) (node (lf 11208532105) (lf 1008900882047959084) (lf 11208532105) (lf 11208532105)) (node (lf 127008023044291) (lf 8265123247394833252438) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526567) (lf 8191020978444014092300) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046286980775231620) (lf 918828891312324652) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 1116992771199549494) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 1130511267736879112) (lf 6376005711) (lf 6376005711)) (node (lf 7584210993) (lf 84668301180954) (lf 7584210993) (lf 7584210993))) (node (node (lf 117110136283269) (lf 8412526029114077249560) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505339063) (lf 1053958868151468090) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577716439) (lf 1130496976098770982) (lf 16577716439) (lf 16577716439)) (node (lf 1040497) (lf 7305793452179133595690) (lf 1040497) (lf 1040497))) (node (node (lf 6375596059) (lf 7379562406379015110684) (lf 6375596059) (lf 6375596059)) (node (lf 35738356228145) (lf 8265096218100487585864) (lf 35738356228145) (lf 35738356228145)) (node (lf 105785658228184424664121374) (lf 1130534363252768862) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326247))) (node (node (node (lf 11074117765) (lf 3375461) (lf 11074117765) (lf 11074117765)) (node (lf 1515657) (lf 98964502691892) (lf 1515657) (lf 1515657)) (node (lf 48933166948361) (lf 8486511200076538052698) (lf 48933166948361) (lf 48933166948361)) (node (lf 136354878750920) (lf 738667310608580620) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1187857) (lf 981890277923356679) (lf 1187857) (lf 1187857)) (node (lf 62126769446957) (lf 918834387998048310) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395977) (lf 1130507969470382092) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023635) (lf 909828284765110304) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 7896107267041817853976) (lf 1253401) (lf 1253401)) (node (lf 66524279119897) (lf 128650377510970) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526426865737) (lf 1130512369530224682) (lf 66526426865737) (lf 66526426865737)) (node (lf 3318163) (lf 891813886658396216) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 8412670146501176623132) (lf 1335331) (lf 1335331)) (node (lf 5033730115) (lf 1026930673720262728) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 6789149491433807593480) (lf 53332689952801) (lf 53332689952801)) (lf 3473717))) (node (node (node (lf 110511187370117) (lf 3482023) (lf 110511187370117) (lf 110511187370117)) (node (lf 1053937981860438154) (lf 918833288486420532) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 99740291179273090748661770) (lf 1026943868799320160) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726093) (lf 6789095454835348815892) (lf 15906726093) (lf 15906726093))) (node (node (lf 1812111379) (lf 1035947767908483083) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 1035927977370370102) (lf 3959857203) (lf 3959857203)) (node (lf 14698586323) (lf 1130494776270176282) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 6789194542823244169252) (lf 8121147479) (lf 8121147479))) (node (node (lf 50029859659795) (lf 8634040080386325397528) (lf 50029859659795) (lf 50029859659795)) (node (lf 136902151184537) (lf 9150539929242110165056) (lf 136902151184537) (lf 136902151184537)) (node (lf 1558295504352788506) (lf 1130512370469748792) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244303) (lf 1071961172301512766) (lf 3244303) (lf 3244303))) (node (node (lf 10773132750418740527108) (lf 1026906484464451612) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55530236715013) (lf 9150593979034708475980) (lf 55530236715013) (lf 55530236715013)) (node (lf 15369789603) (lf 855758701897170952) (lf 15369789603) (lf 15369789603)) (lf 3547567)))) (node (node (node (node (lf 548883) (lf 3178833) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 864785693971841068) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172896167501956) (lf 9150611997831264501844) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029808136231) (lf 666609712812425228) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000833945388945089052676) (lf 1008889885857349639) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 1116991671688364084) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713566560397) (lf 128651317084266) (lf 112713566560397) (lf 112713566560397)) (node (lf 110621361578709332567638062) (lf 828743701202665492) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 83418980840614172431630340) (lf 136347898544139) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759956) (lf 1035937872303685690) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 138002265882656) (lf 1761367) (lf 1761367)) (node (lf 2056381) (lf 882796792335859750) (lf 2056381) (lf 2056381))) (node (node (lf 86322065875085) (lf 7379508363183486566428) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216705567) (lf 1026926276613275712) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832803997) (lf 138001997561926) (lf 14832803997) (lf 14832803997)) (lf 3211553))) (node (node (node (lf 1409359877) (lf 3277145) (lf 1409359877) (lf 1409359877)) (node (lf 1450151) (lf 9150620983040286703660) (lf 1450151) (lf 1450151)) (node (lf 1035945575462789314) (lf 9150593984532266614870) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 131407143297191) (lf 7231817308207136849932) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385035) (lf 94567329153068) (lf 385035) (lf 385035)) (node (lf 12819243183) (lf 8043645207327418089526) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 137997836812296) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 7305739400187512029210) (lf 974899) (lf 974899))) (node (node (lf 7822230218758660702340) (lf 810731504266543128) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819292327) (lf 1008926169741606970) (lf 12819292327) (lf 12819292327)) (node (lf 48934106603593) (lf 1130507971215212582) (lf 48934106603593) (lf 48934106603593)) (node (lf 991329) (lf 8781478938181588418608) (lf 991329) (lf 991329))) (node (node (lf 53330676293663) (lf 864776897878818844) (lf 53330676293663) (lf 53330676293663)) (node (lf 35737953509409) (lf 8043744296414825070664) (lf 35737953509409) (lf 35737953509409)) (node (lf 123710025195727) (lf 666607517547266056) (lf 123710025195727) (lf 123710025195727)) (lf 3260715))) (node (node (node (lf 13221798021) (lf 3539301) (lf 13221798021) (lf 13221798021)) (node (lf 32438613270563) (lf 8412580087702768582708) (lf 32438613270563) (lf 32438613270563)) (node (lf 12101460473106039095304) (lf 1008926171754922074) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1630363545429098570) (lf 6789194529629104635916) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5435957261) (lf 1053947873035026443) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914795126800) (lf 954863185017077814) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553310987325458780586000) (lf 1130525561656688652) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056371) (lf 891817184522125344) (lf 2056371) (lf 2056371))) (node (node (lf 31338296188937) (lf 9150485864056349065240) (lf 31338296188937) (lf 31338296188937)) (node (lf 101717107974297) (lf 136347898544186) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287234073) (lf 1130525563669954602) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227913) (lf 101160975990840) (lf 3227913) (lf 3227913))) (node (node (lf 3422871587) (lf 954848891365916700) (lf 3422871587) (lf 3422871587)) (node (lf 14161584323) (lf 1035937872975020104) (lf 14161584323) (lf 14161584323)) (node (lf 15101313244) (lf 747672310303211528) (lf 15101313244) (lf 15101313244)) (lf 3178809))) (node (node (node (lf 13490069641) (lf 3506547) (lf 13490069641) (lf 13490069641)) (node (lf 26941055131685) (lf 9150539922645040398388) (lf 26941055131685) (lf 26941055131685)) (node (lf 129206375243971) (lf 1117015860944175200) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906480301) (lf 738671705165398036) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220755) (lf 119856096591962) (lf 1220755) (lf 1220755)) (node (lf 12282405043) (lf 1116992771199991862) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 1130507970409906202) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 8781478931584518651940) (lf 8523800631) (lf 8523800631))) (node (node (lf 85232590831888008332066826) (lf 8265123213309972791320) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629418) (lf 963875881829974080) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245066907) (lf 138001058037816) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522835) (lf 8781541999571487998020) (lf 3522835) (lf 3522835))) (node (node (lf 15369281699) (lf 1035913684658733084) (lf 15369281699) (lf 15369281699)) (node (lf 117111478853827) (lf 9150621000632472748108) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772442819) (lf 8191237149027105013768) (lf 15772442819) (lf 15772442819)) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109417990) (lf 9150485875051465343020) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56630687883331) (lf 9150621005030519259220) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040911075) (lf 6493920523659648335884) (lf 16040911075) (lf 16040911075))) (node (node (lf 112711552868493) (lf 774704907143184412) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 900819985864540214) (lf 3288719403) (lf 3288719403)) (node (lf 990904631520952460) (lf 1130488177992351752) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131407411994799) (lf 891794095985967124) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117108525670547) (lf 7895909108658213191704) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 109959619084346) (lf 1499191) (lf 1499191)) (node (lf 12618104422856315822162) (lf 1130494776941264932) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1810621) (lf 91265371340838) (lf 1810621) (lf 1810621))) (node (node (lf 990895282651873428) (lf 9150395794262824747036) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 96114251522628260181950494) (lf 1053947874377547840) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701915) (lf 138002265997386) (lf 69825498701915) (lf 69825498701915)) (lf 3178789))) (node (node (node (lf 2483134469) (lf 3440987) (lf 2483134469) (lf 2483134469)) (node (lf 11879620745) (lf 1053936879261270060) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453701) (lf 1035945569556414550) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504023753) (lf 828739301008474124) (lf 15504023753) (lf 15504023753))) (node (node (lf 81605370723245044590002182) (lf 98965375664180) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 8633941017687197483062) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 1130484879725854732) (lf 13893198023) (lf 13893198023)) (node (lf 1666396739890462770) (lf 891802890870751264) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14429659283) (lf 1008889885857628184) (lf 14429659283) (lf 14429659283)) (node (lf 1515577) (lf 119855223881786) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 137999850012710) (lf 66526963769431) (lf 66526963769431)) (node (lf 794689) (lf 891809489148756016) (lf 794689) (lf 794689))) (node (node (lf 35736342700049) (lf 900805694897848348) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691389105) (lf 963880279876485192) (lf 106115691389105) (lf 106115691389105)) (node (lf 123160269373654) (lf 828737101985218568) (lf 123160269373654) (lf 123160269373654)) (lf 3178801))) (node (node (node (lf 581639) (lf 3391851) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 864790092957876276) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490495625) (lf 1053962167089184858) (lf 13490495625) (lf 13490495625)) (node (lf 131407411962027) (lf 7453313345080875483148) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288604689) (lf 105562445430848) (lf 3288604689) (lf 3288604689)) (node (lf 12953460911) (lf 981884782781349942) (lf 12953460911) (lf 12953460911)) (node (lf 101553901350691461164236816) (lf 1130496974890811412) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9224480056518695862450) (lf 108857020432416) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268876937) (lf 7896161310237346398232) (lf 10268876937) (lf 10268876937)) (node (lf 12416639129) (lf 900825487046672448) (lf 12416639129) (lf 12416639129)) (node (lf 103972048137830297584074776) (lf 1130512369932877872) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3178765) (lf 7305793463174249873470) (lf 3178765) (lf 3178765))) (node (node (lf 11476983971) (lf 9150548916650155622428) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 1053952272424058952) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 7231952413996934955016) (lf 1859683) (lf 1859683)) (lf 3440955))) (node (node (node (lf 221195) (lf 3408249) (lf 221195) (lf 221195)) (node (lf 1351106279510458404) (lf 8634058110177997701172) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8634004080183119200394) (lf 1035953267077333092) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826572574827) (lf 1071938082556870676) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1269907) (lf 1117018061242564708) (lf 1269907) (lf 1269907)) (node (lf 12282388627) (lf 954868679756480570) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 137999044706330) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130775) (lf 6789167522324991524902) (lf 16712130775) (lf 16712130775))) (node (node (lf 85772310036618) (lf 1008889886931681304) (lf 85772310036618) (lf 85772310036618)) (node (lf 12953559213) (lf 8634058116775067467840) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956933029675162) (lf 1130512370872401982) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277077) (lf 1071964470836396100) (lf 3277077) (lf 3277077))) (node (node (lf 12148121765) (lf 85770363600924) (lf 12148121765) (lf 12148121765)) (node (lf 117111747322053) (lf 1117004866230616140) (lf 117111747322053) (lf 117111747322053)) (node (lf 195719848542276) (lf 891787498916200456) (lf 195719848542276) (lf 195719848542276)) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p35114 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe9283fccfb1fc233f216cc2d9017d41f63298d70a0f7025416990798ec21f0644487c0a0ef1c3c5d18b9d0d0e2e6283ac87b0edd0b663b982d90f8f1d3c3e350738012108a838c07f010233c2837c0e301b632d281fc2c10e2e40fa835c063203f02fc80f8752a0af21a43c350478e2e403a816c70f20d51d2e38b87130e1e1d2c82b8085205a40bc1609047052641ae0ef8272a08f1d2c8358337205d0cae1df832b074940be8179046a0db0c7c1d69060a0d33f6416950478e96411c8348d68a0d70b841d25069856e419e17083a6a08f40b46968d4503a2415c042874b04ea1c5c389870f05920a4c15e827300564024682807f208e418c06f8d1ca0cb14cc0a35047857a415c042904709520332831c2a100ba02fc812876f075a1d241d287a9063e0862816d0570e960a3438b902d058240fe1d583a706560f22816cd1d20ae1d2c1468d69051635646a2805d053e020413a902d20c60e941d6903e943328643d25063a0ae1d2c1468d69051635640ea805d01be0a7c13a831f04321e943a1832d0f7e35ec1db82d2a0c30b4c7ec8218a0bf221c3d2505d8e2e416e1d59041074d41664448784a0af1d2c82a82b7074e1d2c17090558e2e1c4c38782970536022415e9050a08f1d2c38b87130e1e030406183a705ca411c14b9053853641460ec8272a08f1d2c06183a705ca35a41d69013018a030413a87170e221c3c04f80e5090236a468e83c91976368c816832b00b6020c6a282a120393efe24387110e1e3f8424b8d9b1b2236a402f84ad079a10fc81c8daf098217042e285c70a2e3efa822c8870ff540e6256805f035e02fc3b5876f0e861d2440b87ff09ae16742105019817e1e14808c8890ed9227e3ca81c48e9734743a587172022227c0c3904720760f2468283a701864062808c74b1a3a35ec0ad8dac914f02fc81c877291471c5c808489fa07a35643a5901b066e351415381d500ba0c7c68e902d113e030c06783a7075a414244fd03d1ab2227c451874b20360cdc6a282a703aa017418f8d1d205a35ec040904520a6413c15b8d6891471c5c38a870f010a021c0d088a704b2228a829c05d076e414610c81c30f4a221c3ca504f874e03341d684a90386413605f904ba03e1e52824c15f00f5411e0c3903b1a0a40640c580e719b140ee3888181810e060280cd0190316021466c501b8e2e0e941d582b707911d2e3a58ce9865a0eaa3a5c89f207a356404080c3018e0a7416082b71a8a35a413b82791a5a336402780a7030e0cb41d283ad1a3a1d2c1218cba8e971d2c0a7815119d21f1607b81448e97037c816805d03861e543cc879b0e861d243a5876b0eae1f1405f806b05b613346d44a19910e1d4a45bc797116b22243bd489fa05e40f46ac80810e1e406c45a88b7142628fc12d8a19075a227c06180cb2075286681e8d5920360e941d38a19056e35a41968d7b076e3472821c88d10e1227e81e889f1ab141061ac83c8a07b1c3c818c0892061406e81e83ad205e020444f80c3018e032c14e82c1056e35146b4805d2035227e04083ab063e0cb419b8d4500ba075415382190f521d243b79041205e0b9c68e889f019a12a482180be913f347438b8715010a021c66c81a11a0a062c44f50459a3a410e0708da8a0831c5c1e4503fa03a36a281ec3a5074e0c7c19b829d056e0af46a28d691ab201740ea82190f4a1d0c3df87330e5e0b527e4c08b1f9140ee15b8d692037406c68e5039843240de3a787ac90bf222c42f503581c2070a819c7ad017e1d3c3b950278e22409a818c2bd04dd40be68e902d8e22069c682902b810e409a05cc0bb017240a60ea8218a04f03fc0c2502585a6408e05f90218f7e407e443876aa03b1c4438780e305a61efc3a1876b017e12ac2569014a0371c4406f82d30f7e1f143a1874b0ed61e6c05f90171b5e17042e381c9030e40640c08d04a033061c0c4818b19d2336402680a6a02f1c4438784b9096a40566cd8fe11b45404e06183aaa023030c074900f87920e9a806d005201729143978a40a0131c44803c0870309401639687351485400e26285d4a0031b941ff85950a193fe67fc87da9fff1b943864ffd82da06423e5c88b0f95147637c841d0a390d7638086e106ba1c327fdc1dd00611f5644687d49ff322343e4488189ca140a413c881104d20ee446883a9fef14747fac823105f22344174ff386123fc63c787cd91021f327f7c4e70ad53ea6015802d0bf51b1636986c51f513fb61c087209fd70af41354fe98b2a19cc202849c9fcf14dc7f2c4e30a013f8e00f802d081d3ed61ed8fb49fc3022c25f83db09093f7e373836506fa0c527eec0f702613f6e16b8fd98f4a3f5e44387be9fab131429685bc9fa70dfc3904fd1886a1c0c2194fcf886a3f3631086290dbd07760ed81dd0dbd3f2e25f84329f9313042424fc7899203327e2c4ab09b5210e44388429f8716442534fc18e1e2d427dfc4211f7b135c7ddc7fb1f73221c40b4119823207e60fc80309f6f0ae43544fb5811612fc23e4fb38e2a17727d8ccb30ace32e27d7c3d3086907f610881fd00613eb62cc83870e413eae36a86c71f530e042cc87209f4f0afc1374fa583be09aa428c88b10a13e8e2c887209f43119c2b74f9f89e213cc0184f9d83be0aec1144f9b89ce15a27ccc53d099e3e5a5f7c4d109aa2fba7cbc41d08a5) (ReplayFast.packedGroup 6 0x93c14982bd201d0b4605886c3210e1d2c6ad82a5207e0b44432865320ea33bc4788d42a0eb020402e81d5213e409e1308a2d8f4e241e44487b291e31d2c81f8d5b01620b444328653096e094c04082a50e2e1c4c388870f035e159c4788c59145a190c14981ff048a31841238a7f20de02fc812876f069a1d2469a87a9213d219604086c30e1e1c447f0908719fa34f46d081af03aa12f486742d181021b0c38787111fc2421c152827710ca1ac416782d1120e33f469e8da1035e017484f84bd206528ce83a87a8920f1c4438786531b4e241c02e902711e1241e25b86531b4e020438b87110e1e241c3a487a9213e33bc68f8567048a0f245bf49078ede02fc0d781ab19d521963619087054a28cc25b86530d2a21943a487a9120e350c82ac05d213d241e388870f120e317c84f90278ace33ba519c0810d861c3c3888fe1210e0a9467e8d3d1b42017484f84bd035e1ea43a4876f210a02fa361c4c5212902c6843874b1ab640fc36986cb0c761b0c0588a33054a1c4438786b1218a0b4412c8c59010242a469f8d9519fe427c25d90990f5128ce3879027191102c6361903f21521b2c369863b210e1d2c6ad82a5016233bc84f87a50e861efc67f80e30d6242b2058c7170e261b0c1298a330526415404080b1207e42a436586d30c761d2c6ad82a50e22434486990a70d62431469f8d9503aa427c25d82470f4e41bc3a390630f6605c413090d58cfe3172853c085210e0a94388870f217e322462d8b4b1922027485580a50d1a41bc24080cb214d434e04087111b3a430c69e80e30d6207548318c5b02e22d2a868c70f0ca61abc6444a33a07e1b2c369863b14661d2a867d063210b037c68b50558d8640fc85486cb0da618ec843874b1ab60a9482a90cf210a02046638cc11986427c06f81a72065433e25d8cd1210b09e4519c70f146628e433f9084a19b1dac443875ea19711246aa50b98e1e022415e826f21724152361c71720b61b0a864c0d504fa0b5a863c085008a029a862c70f169a19fc5a450bf8e22316c5a5816d13e942ae38b8715215601ec0af819ea1571c5c38a8045008e068a361c74b1a9e02c481f86cb0da618ec6ad8d530d622f5c2228d54816340fc85486cb0da618ec3a58d5b054a10f40589055207a42ac6648d2f1a9e035425d90b1194e354c35886c2a16300d4839806704361d4c00c87430ff6108a855d087016240fc3a58d5b2162037c06a8cc2816310f481f90871ab61d2c05890bf20de42aa861c4b70976364a84cc74902e242ea3a7d0c3213e1eb4839874f1966200c84c50c38e221c3c6778d3d0ca60f445a48c59084605c4860c8050ea302fc3a88774a0e71e943d687430e9e1d4c4019072a17f40fc85c90a90d961b4c31d90870e9642dc6ad50bd8e9242ee3b780bea173021438782bd04de0eac145832d04a142de83782a50e2241c46788d4f1aa6329c25d86b118b62d2c0b890a1817e1dac3b787430e921d4c3ff9073a0e6019a058c085207e1b2c369863b210e1d2c6ad80e500f202c485890a10d8542d643d87fea14f421c1d383ab075a0c7c16d87bf0e861dac3d280bf043e429a6bbc28b04dd1b0e03c898b0e2e1c5436b86d50d86093c123845f0c9a0c542868c8f151e30741a785531aed428621e90a9054a1c3c36a86cb0d6236546a984bb057a42841398533216700ac0a350b1887a42aa857c7ad1092200a855c08121521b2c369863b054a4274855909f0f4a1ea43a187490f7e1dbc85686b11b2a33fc6d384bb035e02fa856c70f19122d2c12c82d6a1570204152870f1a7e33bc6a184b10d6206bc6448b4b017e09643b987c705ad42a602e805f1a75427604082a50e221c3c84e84b10d62322462d8b4b04b20b5c3df87430ed61e9405f909f214f05c4677509d8e2234fc6ca909f0976429a058c0e5010a10f481f874b1ab60a9438880b1016a038c84e90a11a7e365484f90a78f5a1d3c4018423084a0f4428b8d9d09821712850cd531a7e365415e83ab019a0c7c260821f1b3a1eb41e8874f1006108a84ec0e301620214152870f2142369c84e8d531a7e0af4852c21b2147073c13950a181c6369c07180b1054a427469f909f83aa086a84ec0e3016a02c43d6874f1006365421e84250a3236926adcd5b1ac6426e0708d0c9acb14646b2509987a2108a849c3d1084d406e18f901aa1230364686502784b22d2a6adcd5b010a40fc698874b2122424c6a3905d01960754157805d0e221c3c8438cf3204e086c30b8d5f1fc2358432990951ace159c84bcc630d02317a84ac711211d409e84582af00ba1ea43a4876f204e02fa849c71720b70af482d50918e1e01fc0408cf31a8e402415e908d805609ca844c05d0e1e086481481cf1a8e0af41394d5b8e96422c81f8d31055e017482a8ccb207a01f46a39089211a356c05f83ab018e409e68681a7204e33ca847c52d0b89356e0ea807d055e0174388870f0ed61db43b787430e8e1d243a987b30f52086c30b8d5f1fc23584329826104f6348412282471ab632a401a806302ba3592846d08d1995422681f874b1a62415481e8d4703aa0abc02e831f04321ea43a4876f199601f48459089017e42360698d0ca1171c4438784b7097635847f08d5ea113421c67981a71a19421e0439026a10b1c3c51a8a3b0d0e290a841cfe11b31420638b83c9066e)) (q (ReplayFast.packedGroup 6 0xb8416e8b0b074e421c125890b19ed09568438fdf21f209d481e82cf0e1e095446388c519e208dc67782a703aa09941d587b5063e417643d87a920513f7e1678255210e092c7ef4aab87222aaa7efccf70e1e232413a8cf512162c2c16f826f19e241747ef832119da4434677505d8e1e09d44648cf712162c2c16f826f19e21b5c3658aab220208ac19e490b9f821b5c365870f072243fc55542cfa10e33cc12a83970e1e1c5c5a782cf078a2c2a484d09f0faf183c3504397a1f2417212ad087220e33d412a910b19d5095638791091216242413a8397207a33c412a910719ea43e48408cef20521e941d38887075a1f5c1a9910f8e6a325a840c2372101443613b823719e5442613a8397207a33c412a910719ea43e44858ceb207a33c41d583a7066e0eb4677805d20521e9444387d72212442e0ad8d00a2131cb41a95107872e441687c8ce8a2070bbc1834397872e43ea485d087121532066c084b71b0d242e18f839719ee43e41d5439784ea1c5c387838b19020e5c18f8395071a242c5cf908719e209c4137802b05660f041b58144872f320484382750e1e33c41cb808921fb073c138439784ea1c443878cf1011209c4137802f03be032c14e82b3057e12146778cf31a0a33f402e8219010612dc3d688490ee633fc07186b1017e0e5c64b4c818716421c64090fd071e440412291010482440438b86d70d961c3c1e08abf04620cf2880c6d70d9633b413b8cf3049643fc38b870f07862afa87ec38b0e1e2bd487e8ced04ee33cc12586d70d9643fe11b833ca1fb0e2c38b86d70d961c3c122833d19ea08ac67983c1075e2e7a640d0870e1e0e541c68b9f190209147efc38b0e2e0f0467a822b064233ba640c6d70e1e33b47ef8277152a33cc0f58c810496192467a8345193143ee8438cf6a1f30b1415b80b08ef71dec4448754a1ef33c43298cfc9f633ec464f50f58c4a1aaa879c70f0d4d43c614f82a11a5d43be26485c0a1db0f4400d50eb81ca431a874c0f92011439e16480b0a1cb0cb40a250e39a16069c870d08719e1437e05f90110f65437644387b0a1b71c443878d511fc2353a86cc089057a1c3c137827304ea073c83150d783aa185c11050d380ba40a410f86171a9d434605f90b9946640a2853c87b0f5142663cc905b90f61d5a811c7110e1e32cc7f08cb085ab017416a501b8ca634f2807c7110e1e12dc25d8d3d1fc234ea6adc0e3017d1f6e44687da91e311246cf48658e221c3c7f08d948e87093c65042d5806e018a058c71720b602c212bcd3d0c2e364a058c0b1210e1d2c6ad82a5207e1c443879071201e23c463a82d51a7a3f848548d3b09761d0c12b867d0d0e1d1a3a4c8890ec11d1e3888c6716aa09640b88689a0460b5a12bd03f1ab61d0c3a5868904ad1d0e0718d3e84af1d2c81f870f0e223f8469d84bb2152356c152825705ae1efc3a190d118bd095e38787111fc234ec85482771a3e091c1228ca51a6a34fc62f8b4f088e095c5ed90d30c9a1d0c64a87530f7e01ac1a882da8d131ac469f42d58e9640fc84380b111e231d480790711ab60a94388870f00ba0b547f086c310ca368413b84bd035e349c12382451966036c05f876f0e921ea480d902885ab1d2c30b81d500ba356c15290990d1209843d887b30e861d1c3df87a720520c7c1d283ad05aa1ac46ca46898e96185c344867d0d0e356c3888d9518ce2d54071817120c542663a586171ab60a9413b8d25048e365483784b10d624264343825916a942660ea805d0e221c3c62f8b4f21a605c43a180bf0f7e1dbc16d8749075a1ea41d29097863e40a263ac7110e1e33bc67e86171fc233ea478d00f210e41c40588d5b207e1d2c38a87110e1e194c84b8cef0c2e33ec3618d0311e209dc67682452132317c64b859f0baa31d284cc7170e1e1a0416783c9173d23c684381d500ba0a9438782610f621ecc3a187470f7e1e9c814831f074a0eb416a82d30d02036c51f88f1193d425e3a5900f1ab640fc84b908720e2194c388870f21321abc32987110e1e350c36190a918be1abc32984b7054a429c86887430f7e0b5439990b8a1a31dac3d8826104c6074c0b88d1f017e091c06d8ca4a14f1abc32984b7054a1c3c13b8d1f048e09146528d3501b60ee416d87bf0e86434c12b8b4ea12f1d2c8078653096e421c83880b11ab60a94387805d03aa185c85390d1212e434c3a187bf0d5e0b6c3998c96a1a71dac3d880bf02e2099284bc7110e1e425a868c0e3219f36543618da6a1731c3c64b50ad8c02410e35f9043109d429e3a5900f0ca61c4438790998ace1c963928c62a01f421c83880b10e96356c152903f0e221c3c6978cf100ba185c6a78fe10d8642646a88d57096e06bc2b380bf0ed61db43b787430e8e1d243df880f0f52403c10c831f074a0eb416d90858d0219f4631500f8e1e1c4430b8d4f1fc2354425b801908e619f43438c6685a3013c05340b1a10e1d2c6ad82a5207e1c4438780b11fc21b0c168900f1a5e355c6788d51097a020c84c805d0d86355c0d79085017e40943b783ad0e920e943d4831f043d42163618d570ace06bc041805d210a02fc84cc0e31aa5421613a808300ba1db43b787470e921e1440787a9043e086c18f80150032404c1d5817708da031c0c38487012602b4664500f8e1e022415e826f217223c638b8713048e) (ReplayFast.packedGroup 6 0x19428b917b829e051a8a2c05b2289334e0c387150e2609d466980a7015a014424e4cd39b3a12bc38a87130946334c0498b2b0b3e135a8b7c567035e01fc8b7917122d345a486d516f8e1e36746a884af0112242c1399167039e45ba876c4c321e533a60b9817119d243b46c282c507560cdc6a19175858a0eac18f83a700b61c3c6d380dd22d645e46d0516b9b4e01fc255916b22ea355a8b5cda7095601fc387808904de43641708d66a1db01fc38783751aae022448582bf22e209cc6a18da1039e07641568d2b0072369c02d870f01ba12ac81980bf0c1e1db43558889098e1d148768d9899d345ac8bd9163058a159c0b8807f0e1e33a48bc91779b3a12bc8bb4ce9a2f645ac2b3817119d2458425791711b3945ee0b8856722d612e4674807f0e221c3c8bb808b098612042428487079645ec14e82c52072360a8bdc70f00fe05c42b384b922ee45e626186a6a2ef016c6c08d9d058a03741d5831f066e34f48bac2a721a1411e16286a699d31c5438887130e1e45cc04584c3090245c42428d4b07aa0b1467484a7019a039c823517380fe1c3c6a88d811b3a022415e9063921609bc1d380dd04e634f413a81cf20c60b846b0516b8ace05c403f870f06ea45ac8b0808912160afc13981cf22de45c6044870f057e09cc0178711098612128b7c05b0e1e364c6ce8d3d098e037425782ad0d5645b63079032a2d70dd40b891698972159c03f87150e221c4c38791670116130c2408485090e00bc1e583d5094e45a481c8d53057e09ca81cc07f01ba111c81c51698e1e0a7415180cd04e6039c6a3516780b61c3c68b8d511b3a0364044890b057e09cc2238d3d03b20ab4693915b817e00e48ad51658962219288cc72b22311dd63ba80bea2970dd4387914aa2bf445c8af50158e221c3c80a51638e221c3c6bf8d851fc2159c6c05161a1b6159c6ab515f9a960aac6c3515d817e456e3b588870ea6019a8acc4870901337e685818919bd455e24384d6a2ab016c0198066a2a708b487b8d04a2a3194c23949e78e221cac2b389e6a22f0aa488b514f8076110c0334fb98b9e3ee28a6d05b1035452e329872716a1446e387911a88d70aa41ba8017003205ec2358264a143016c85051499fc23682861d0c31b3612cc6d151478ed602fa8a2c00700cd28361d883751419450e88e82a31a9545068388cf1227f0754819507f8e221c3c25a84b920fd408681082daa27b0dd459b513ba2760abc1588d36a27735141568d86a107420c6d051338ea644ca889c617222544e63958375076a0e6a89bc653167540ce819821a8e4b194c392513590921eb410d5133886a10f40335131911621ce43986bea25f07541ba827504bd2a8e3888aa3071a0e4459f4ab78e222adc5c283951605448e02d9122a25b0dd41cc512ba0b61f0a894c0d9224f016c03551258a2e171c2df51238072018a890c60f0d55447e6ac8fdf1a594476154829f1ab9446e31b86aaa233194c6d051178562356288ac3b105b5444e2218422a223173c26e510d8c4e1aaa80bc4bd202d2b7e519821e95471c4456f838f1545442e43487e89a0f342c7ef8d06a09702fc82581caa0a312d405f5011803602fc80887448f7321243dc4d218e1e34846a3808920a144268848d049fbf07647ef510986ea35623fac87b0fe9441e0ec8296a20303dc87250ff8fda2012851c0850e1e0a24137508185721a9a3c4c8490f1141d686680bea0cf1db405f4fb9817e13747dc876aa05b351c1ba8d5ca04f02244854fdf8e1e022414282709faf016c6848cc701b2070c01a8fd70f353f063968c8499c3016c0688fc099bb00d401b8cdd197e0b446704fd780ca21a43ac4fc1812a0194622d05b0ec52e7e040825e95eb235c05f4aab856609ca485c70f12151f7644587dc8f6f21a43db4a3f8e5a311251dc821142b1fb43b44a118e5e2e7a168c08501ce0a3416847518ea22082485c1df057609ca3a6c8490e99235e4348770907b222c41e48c78ee602fa412d08719e91ec644588248d230bbc184439785de0de2116d087045909561278cac845b0e5c3878cf7045a09541d688c715563f02167c7b11fae0b4a12ac717059e0e5c67b822d078a1c3c51d422d845a0b3c679839719ee0a8c12a86d70d961c3c18f822519de0cf402e83590d220afc6828ceb03520ec406f88d7173e409439584bb1a0622c63618cfa8d230174678907103aa409c814422d872e0b3c12a822d0d2233ba116ccf711621c5c387902d045a242c5088a3f071e28541ac83c092171c5c3898231052508b66798cf70e2e1c4c387890b052608b467a83c1075e28ee4638b0a92171c3c4858a108d230b3c1cb8717042a0f1434848b18e2e1c4c3878089010a0a5c45846918d2233aa502c05d0e1e40a410c90a319e11a461cb8cef00ba0b3c6798cf70546095438781a90762037c58588d7173e0b4c81283950f8612a443d87a9043e43cc3488d04872f0e5c167d08704aa281416790f90e1e2bd4170903d147633c411b870f19de0a9c83a860f0d021a8c8174af584aa0b3c55fd0f9074d281616790f90e1e419c51f42cf859e1b5c365908719ee281417088c7049643fa502d08719ee0b3c36b86cb0e1e28fc1c78395142a28141ac90fe921728fc1ca8a04918f1c3c463838d072a2e7a463c70f15ea0e3c55f48c58e7a325a167c70f1422))) (q (q (ReplayFast.packedGroup 6 0x1dcc424886b0556185c8c750bf863e0eaa85ec2ab00b634fc6c181d50c2e0eac18f8220a12335fc1d383ad039234526c3c16f0d961c3c38883b31fc21b4c31d8373035e01fc1ba8d8720731cac8cc4fbf87aa039c2534d879b0e03746d44d879a8a0754154870f0e223f84045901700b602fc3b5876d0ede1dc4443888910f621a43a988170f661ffc3f4825f1b0e35a430a827907aa336424b84829b0f1c3c3888fe11b36405c1cf8da90acb016c2238564873f0e7c190824b1af5159604587110e1e16942cf842109ae0f2c243848286e70dcc2b290271a9627ce16091928acb05bc1b986110766022c80b81af00fe1c44387856513e6032c14e82bd056612148b18d371aba0f5430b80db22de35f24f9c56502de0dcc30883b301161c3c87c826f13e644ec15282af074e0b8469849f38e221c3c0458273005e120c243826f04ea1b2c7f086d30c76405c0d7807f00b602fc3b588870ebe205c8cb9187092e02947df859f13e642fc26d8d3f0c2e36524f9c70f0cfe1a04862816d13e518463a58d868acb0dcc387871107663f840b79017035e01fc02d8d591a5e352c157856521f242f4308456582de356469782af22c20ecc04587110e1e032c2408485090e0f2c2b246118f520abc1d5831f21a50dce1d9808b02de405c0d7807f00b61c44387837301960a7424283d50c22409c15a91611a9a351c01d844301b64572308c3b301161c44387837301961214017829d0c220acc138903901b6424281cc16f0d961c3c38883b31fc21b4c31d808b090a0f542409017035e01fc02d80bf0ed6221c3a986150e563efe38a87130e1e129c052919b0e1e462230ac05b1b36453c6c846118766022c388870f06e6032c24283cb0902121c14e91610acb40e46a9437382de43e47df902722c215942b390271aa635643958373046e46446a34373a04e354c80b807f035e016c88b80bf0ee621244358d590e561c3c1b9918f0c22185435f887510de218411b8d470d62196c64b518f8d5a1a6287cc0db01a203746a98d63214633527dfc16f071644ec365870f0e220ecc7f086d30c76022c80b81af00fe016c05f876b110e1d7c7df872b21f209bc139802f0906463c8cdc16d23332d445a6867d16a9465e01a8098a31f121c13a805b017e1dac443875f0d961b4c31d870f0136461c052918993fe27ec33e89f6a30f33546638cd1088e44e630b90a0a1f31cac0b7901700fe06bc1c5913b00b602fc3b9884910d6458469786170d321ab46a94fbf811601fc388870f1ab209bc1398275005e07642418d2d090e3efc01c809919b10ece0b78567202e06bc03f805b1b3a037489c829d017e1dc443487e9076635448c490f91b010ece80b807f035e367406e805b053a02fc3b588870f7e368c15e82b31b02358435883b2a273159c6ce80dd02de368c80b81af00fe016c8c391331aa20aac05f876f0ee221ec43487a90fd244e48c791959b02464e19b83aaa31f368c1ba872b231d46463588b54a31f367438a85d91a2e46362e78b44a2730aac69e91391b020eac18f918aa2730aac0d79138a267016c3878089121609cc69e802f039e07641578d27017e00e43b59033110e183c8998256a30f159c6ce80dd02de368c80b81af00fe016c2658419230e354415580bf0ede1dc443d88690f521fa48c4916307560c7c8c583371a79462e02d9028a313159c6d181af0556159c89cd1391a2d461e064816f0ace368c80b81af00fe016c387890b04e634f401581cf03b20abc69380bf00721dac3b7888710f61d4c3d480630432363e0a78175863e05120b7c7110e1e05d40b7808b1fc2130c2428d9907aa363c01d84431b4e01fc02d80dd095a43cc14e82c51b0a06b48ae416f82ea368403f805b0e1e369c06e84ab02de032c14e82c3058a0afc6a18d851aae07540d69062a30b1efc1d9416f82de43ca695c4ab00b60f44695518380b634ae223842282df05d46d08da70192131c6cc83d1088e460c6c2816f1aae34ac8c0c1a71a3545ae814916920e534ae1d5844702ea36841e884ab00b61c3c8c08da10956037403f805b0ffe21ec3b780bf054e0cdc6a1416f87560c7c1d38da701ba01fc02d870f121609cc6a181cf03b234ac01c80670ea6221c3a0801b02de45aa8c1c175098e366422383d1019212ac06e807f00b61c3c0d691451aae0aa405f876f10f61ffc8c0c42322d3183c351514580b61c3c48582731a860764156915b1a5533a602d84b9217a016c3ff87a90846110c84f8d3882eb05d4162829d0196031c2b387110e1e33a48b18d811b0612042428487079640e2674c17505860ae414e80cb018e159c0d7807f0e221c3c67491451fc21204242848707960f543eb9168a2ef205c26c5169835e01fc8b48d631b2a362c06d84b922df110c8505169835e01fc02d80dd095e40e489f8d3aa28b016c3878d9d1a7a037425781d520c71f5c81943b387660b6a674c175057e159c0d7916882eb43cc0ba8ce90ace06bc03f84c322ed33a62b381af0e1e1a9c03f870f019212a42618d811b3a418c6a84a0d84f228320bacce922de0aa4876870f02ea1a9a669c4af01ba016c22384dd0b3a10920bac07f0ace367406e81af00b612bc05f876f10f61ffc3b688890f661e143b58887102e1d4c06480c5098e364c223914504be334c0ba917f81da005c002917d8842) (ReplayFast.packedGroup 6 0x1c441e8918d2322032c2e28517231e10828c8c0890ed6221c3a9805b0e1e09cc0ec8d1f0072019c8c7c4491a8146361e8808900b602fc3b7887b0ffe1c443878617084e145c2e280cb04e60dce0e7903282d7022403f805b017e05bc38782b31fbe35ec137827304ea073c0b586c306e6364a693c5dd0b810dce3b688890e8a1dac443875f00fe016c6928cd100720dca0b5c07f00b602fc3b688890e8a1dac443875f1a4e00e48c48d3d198e0f440b5518980b6428a693c76d11121d143b588870ebe01fc02d8d27198a0f4401a816b82d602528c2c2b100fe06b402d80bf0ede21ec3ff8d511a5e458c8b7c6c31a9d458e30b8d2b1aa5455e0b78d7d1b46455c8b0c6c32185455e6ac808912160e2c89d81ad00fe016c05f876b0ede221c43d87530ffe35dc8a7c6c31b3535de1e88d77223f11246d64d778112016c388870f0842019c28b80350072171466c8d2d019635da0bac76f10f61ea43b588870ea63564044890b1a8a0e2c89d805b0e1e447c15981d1224609cc10c814f005605d26bec70f099235f4886c2c3221935f61cd90bd1afa1b0c87cd0f51b2612ac6ca50f5896612b46ce50bd85460ab46984d7d899206b403f805b0e1e02fc3b7887b0ffe1ea46be86c31a9e4244852c2bf2241428638782bf21e9424602d870f1a76353c04482bf214935f638884c90b8a145c02d870f22ce0f4421384210c1e112435582bf1aa90e6e264832b8e1e42020b7c7110e1e05bc195839b1fc2366485e9091214236148c08daf1afa0aac25d807f00b60754851c61720654286848807f035a0dd46d782ab21461c3c3888fe11b3212ec87c8d672142369c889c70f0d622d543438b4ea1f31c3c3888fe1214636bc6cc84bb0556016c05f876b110e1d4c3b7887b0ffe1ea411b8daf0556366425d805b1a86075430b82210846109418f80090a2e0194868c14f029542f60b7832b1b5e1c3c388839b1fc2366425d808b00fe355c4858d43055e185c86884651b0a06b485e50d18656355c06d90f90566359a85ed0a30e1e1c447f090a11b31428e38787111fc236642238da687370cac1cd909181b2346a81cc63b1b0f185c5a44d7b8566428a1cdc16f065636bc6d084b7073636146bd8d7d93e6350a6bdc16f065636bc2328d57055602c4674c07f00b60adc1d58d1b063e069c868446580fe016c387808912160af46a1827307560abc0e7831f04321eb44248773230202fa1cdc16f065636bc1cd90272296355a1cdc16f065636bc25b807f035a016c15880bf0eda22243d98d430736355c329837503aa09921cdc32b02de36bc25b807f035a016c15880bf0736359c357839e87670ac41ca8681043d0e7e15880bf0ed6221c8c2439b81121db444487450ed6221c3af832b00fe016c38782b3214609bc1398cd704ea073c01a8373a32e0254232816b82d6006a195ccd306e605bc1d9839f073618441559017035e01fc02d80bf0ed61dbc3b9888710f6212440b87ff10d60cac81f8d5d22c6360c2b2c5650d621d1c34b432b82de405c03f81af06e60ecc1cf839b0c220aac02d80bf0ede21ec3ff876b110e205c3ca82b5065633a48c98d8299d31c3c3888fe10e2a463c5a8918d0e8f022c02d87110e1e111c3f4867d0e8d1fa6223808b00b61c443878ce886570ad403f81af0556016c05f876b110e1e540b687e91b060e9c1958d19075a45bc6b947e9856a016c05f876b110e1e5438787111fc2424402d80bf0ed6221c40b876f10f61ffc04587110e1e111c356874789ba13642ce848708420f2c241439b835e01fc1ba839b01b6037411b8d6287370aa480b805b017e1dac3b78771110e21ec43488170ffe1fa411b87470e560e6c6bd8d63075e08e46b94d7b8e1e2d443888fe10116405c02d8b550cfa1ac46af844719d3460c21283cb0b3a455c2414747a02e0aa402d80bf0ee221a43f4876f10f61ffc3b58887102e1c3c3888fe11b3635a46d4856507360ebc11c8d7a873f0dcc1d9816f0e8e0e7c67480db01ba360c15b8d6299d305bc1d983730e8e0e7c308808b0e221c3c065848507aa0f2c14e8fe1202e06bc03f805b017e1dac3b7888710f61d4c3ff8d7d056e46246748617229e34e26bec16f0c22016c8b18d37222635f21cfc08b0e221c3c065848507aa0f2c14e86cb1fc21b4c31d8253202e06bc03f805b07160dd4163839f017e03744328da90e562d3430b8d3e873f0a7436586d30c7606bc38790390ee221a43f4876f10f61ffc80b805b1a8a366c6c8839f0886169421047478e8e334e06c80dd1a311d1e1b9816f1b0e1844155870f0e220ecc7f09017035e01fc02d80bf0ed61dbc443887b102e1ea48b09189232242f480b807f035e1844155805b017e1dbc43d87ff0ed6221c40b87470c2e1ab466947478c220aac03f805b0e1e34c43588747192d46463d487ff0aca42f28c4c0b11afd45860b7901700fe06bc1b98d870c220aac02d80bf0ede21ec3d487ff0ed6221c40b87950d961c3c38883b31fc21b4c31d87152312463c8b08b4d16a219f48c8918d9a2a17648c65191888e185c8888d08a2c301fc0d782ab00b602fc3b588870f2a05b48b09186a31f1c3c3888fe10b3e15946bf83a7075a0efc68a81cb02ae35ba8c4d0bd1b2945863b588870f2a4584848d0910b9e34528c3cd37074e0eb41df8d091a6a45be0ab81c2a2c3)) (q (ReplayFast.packedGroup 6 0x185c28b8d310b7e1ac489f474f84c605bc26080cb0e9e465485b826302de132430887570e1e194c5a890e30e1e111c3228b18a16f1d3c0b784c10196098c8ca84a900fe098c0b784c90c221d5c155805b02e202fc3b7887b0ffe1dac4438817088e1c441e884210a2e16fc2e386ad09b91d3e131816f099218443ab82ab088e130426284a900fe059c02d80610da61b2c31d90b72226095c3a7511382de132436584c50da618ec13186110e1e194c5a890e3969243163408b4ea16f098c0b784c90c221d5c15584c10952032c03f805b02e205b405f876b0ede221c43d87950ffe1ea48c381d50c2e34ac11090bf1b011d5e1318757216e409c81f8d4aa16f05bc2648757088e098c30884c1098a12a406580c902ce1b4c365870f0c761d841378275169605c45938617222634c25a5cb2500fe016c8c68d610d621a22592c2a5055e34c23b0c05b00c2351c6978617216d1d5e06582630eae409c8c98d4a8eaf098c0b784c90c22130426284a900fe016c36986cb0c761d5c5958b250ec235ec69782af22c6438c86047618ec2069c6614b258e2a1c4c046848b09462c92595c257164f43145a54b258e1e2c9c595868716491d5e131816f0992184425480c50196032403f805b02e205b48b287570ec235ec6a58d2f074e0abc1df8d0b209e055c6a4476184c605bc2648611098212a46648761198d4596131816f0992184426084a91aa234f43b0c2af02d51d5e01a83d10916025c3b1876110f622243ff881921d9098e0b7826301b21d5c87ac6c31a292c5e2628d948eaf098c06c80d101ba330c04280db1a1a40e41ba80cf00c21c4436986cb0e1e10643ab910d065643d46d4863b090234fc24b86171b1a118458b510d856a03323abc16f09821d5a87ac4190da61b2c387832b0c76345c68e8d090ca6361a26fcd9d1b52194c26f50399a1635ec6614d3999aa35ec6a9475784c6037406880db02de44946ce8d6319aa35ec8a58d5289bf106436986cb0e1e40e469f426384c643d469c808b0e221c3c0b784c1090a0f547f08d890b82171c2408487221a0cac6af88650076016c22680670eae21ec40d86b309bd443623191649a7343d40b78263098234e438784bb095a36a48868d8b81161c4438784c1090a0f541e5802d055201fc02d8d3f1b16075401d844300ce1d4c44387410f4a006c81480ef063e0c84673814502c235ca8c8c44d09ad43d6131808b0e221c3c0b784c1090a0f547f085c10902121c1e585c50a2e34e4154807f035a016c05f876b110e205c3b7887b0ffe43d42e388651b2e114426b50f580b610846c6c44908863632131c16f04c643d48ce9190a2370b0c88d519d82de34e413190f506ea12dc23484a9233a0cac8a7519d8d860e2c38b870f1abe34541e2919b87622c2a8c2c06b2132072a131cd3902de098c8c2914b23231b0c6c9518584c605bc840914f230a463e387910ca30b05bc8408d39055201fc0d6870f233a07548a7916f8d42458602d916ca10313142648d9a84c734e4131914b21020dd46ce82371ac21ac43938b54a2af016c8aac00900cd44fe2e384dca103098c20c8d39055201fc0d6805b229634f412b913e84c705bc387908104c6368c264910c84c734e4154807f035a016c05f876f10f61ffc3b688890f661e140b7871108d6098c06582c322de1712840d0811a720aa403f81ad00b602fc3b7887b0f5205bc38791551b4634f42648908a2ab34e4154807f035a016c05f876f10f61ffc3b688890f661e143b58887102e0dd4129838b02de1c44387846b22c244948ab85c5058e145c3eb8426a10305bc3879081056a098c6d188c989921a9a131cd39055201fc0d6805b017e1dbc43d87ff0eda22243d987850ed6221c40b875306ea05bc388870f08d6455c22390ed0842121c233848b0a2e455446482630b8a09d406284c901563362840c16f0e1e46146d184c92101461669c82a900fe06b402d80bf0ede21ec3ff876d11121ecc3c2876b110e205c1ba816f0e2211ac8b0912522ae171415c916f8a2e447c210516180b61c4422390ed0842119c28b82650b8a07542648d44a2af016c388870f224a171428b8421084e112430786ab1b5944962648da8a1db016c38884470842449426b4d39835a05bc03f915708c634e4876917122c245968b29014a2c312ec2568da8a22f311404c50ed88c6436c865c4ad1aa526be1d889ae9a731c4426085c50a2e022c387848507aa0f2c0178fe10716016c865890b22e209cc89d82b3017e1dac3b7888710f61d4c3ff86151a72464469d4d3980b6108421384430c2e34e2865c7110982022c38784850796118c02d90db21961ffc43d876f017e0a748769116a2af05bc6be916122ae0ac40d6816f00fe016c05f876b0ede221c43d88170ffe46148138d5122de409c02d871107a208dc6a98d470d62111c26e91250841432e02d87110b8a145c8658420a30b455c15881ad02de46140b5918f02de06b403f919b233b1b0c69d519b8562016c05f86c3232302243b7887b0f521dac44387bf0ea60ac402d870f1abe464413a82710056073c0ec82191a4a0c7c8919199829e05128c8c2b105a60ec468a518f856201fc0d6805b017e1dbc43d87a90ffe1dac44387530832463469e82570436087c00c8007063e109c03190d18a2e43428c6c07f00b602fc3b7887b0ffe) (q (ReplayFast.packedGroup 6 0x95c2d98ccf17da361469b8d7f035e3f846c0832b2276184405f876b0eda221c4448753101e36441e5801922ae10f48974ccf8e221c3c25784ab21052fb60d685b304ae05ac03f805b065644ec05f877110d2211c89e91670e1e1c447f0807f035a016c05f876d1112203c0b58ccf08a244fc5f68375167e36ac6d64bed8ee221a4423876d1112203c0d6816b00fe2fb40ba513f887a01fc0d6805b07960064897d16d0869333e3b688890f0a1dac4438753035a05ac03f805b22aa333c1ba90e382f600140334daba2a2461a667c70f0e223f843b88869108e1db4444880f035a05ac03f81751b561cac2d785c91aaa0acc899846d09a6319a631d12f18c51c9602d80bf0ed6221c3a98067000e40ca2d9c25702d601fc02d87110e1e032406584a90b6636146bf81af1fc2131c6c0913b0c2202fc3b5876d110e22243af880f1b22002466787251a95333e3878d7b04de333c13a848b013136468a8846d1a96122c6bd8cce8b6712a412b816b00fe016c388870f035a438c89d80bf0eda1dc44448869101e211c89f8fe1228a36442d98bed06ea454459f91878e5636825f6c7150e221c4c6d5872b0b5e133c2368bed21b635ec2514dab9b42355c2368d7b0916335a2d9c25700b605ac87184a900fe06b489d80bf1b2244fc3b88869108e461c8a28451087a1dbc43d87a9079600642d98517086e183c10d45b3835a12a42d98daa9b231db444487b30f0a06b403f901502ea11ac6c85187835a12a48b3cd4322ca35128a2c70f0e223f843b88869108e1db4444880f035a12a40b591551b2245148b2c72b22c717342d75145835a12a406580c902d601fc8a24d918eda22244078785035a12a406280c902d601fc80a817508da0dd42438489091605e46c88cd9030e01440545145a28a36848a88d568b671cac2d951558ed6221c3a99156a27f05ac89ec7110da61b2c3878d991b3618ec3958c6318ba44be33e8c66a1c706b425480cb019201fc38784c3098e364c69d82ad017e1dac3b6888711121d7c3c287b3101e2014236800908d636266a78d7b04de334413a8098900b0ab406280c900fe121c244848b1b1233446bd80511a9e44bc055425782d601fc02d87110da61b2c3878419095a111c402832b227618ec12b8d851a6e18440d78617017e317462c876b0ede19fc443887b102e1ffc26e85a119b9095e402832b227612b403f805b035a095c05f4d41a2a2122c6978d7b198d107e3958c5c84af016c256844708320cac3b7887b0ffe33743b68889101e1e143b58887102e1d4c0d686cb0da618ec0b587110e1e350412b808b0902121424383cb09b242148c142578e2a176422384ad083205ac03f841f2306095c30b84731a86342433e91109a831c542ec816b0e2236bc68e81750b9e44f220fc16b00fe016c3888009002e0f4420f806502ee345c0dd8c4e99bb1064210842507960f4459382571b45201622384ad083205ac03f805b0e221b4c365870f100a361469b81af19ba184489d863b0c2e02fc62e8c590ed61dbc33f888710f6205c3ff84dd0b42109266ec0cb095a05ac03f805b0e1e130c6c083d119ba337e8b48d2a99bb1ff43ff888910f6203c3b7846d017e122c1538ccf1af6352a402c447095a1064164807f00b606b4402913b099602fc3b5876d110e22243a987851a82145c0b5816700b61c5c38a86d70d96337c0a68147067a053c0b08065033e00e466e4d418ede21ec3ff876d11121e143b58887102e1d4c0d680c9088e12b40b5807f00b61c443878421084a0f2c0048017090601940bd8177090e0dd426b81750376185c6844805835a12b403f805b100a438c05f82ad1a86285628c8d40900b130c0d680cb0192111c256807f00b61c3c88980bf05520ab48b38d2f07a235ec1378421198e09d4402848b142a465a889c05b0eda1dbc444887b0f0a1ffc0b78420a1c7130c06584ad0e1e1db43b7888910f61e143ff816f22d2460a66fc1ad0196032403f870f005603b407b827302f605dc1ba8cde82df06b40b5807f002e0f440bd837522cd05ae669816f02d63ece3888fb30b81434e3618d7ea18b1c3c82350b7817e1dac3b7888710f61d4c3ff80650012108284ec0bf0ed61dbc443887b0ea61ffc8aa84209f77111c256805b21e60a7416282bf1a9634dc0ea8fbb08420f2c1e88b271b013eee387880310921eb43eb821a84c7183c13148f1834e34623a7c4bb08321c442e2851700b61d3c1e583d1164e095c4788424964f1c443878757811612123a7c4bb0e22171428b805b0842109c22486171a81098e2128fbb09b905ae131816f098a13243a78d7f0162032c131816f098a1d3c6bf83ab066e05bc262874f04c635fc68a81a701960eac18f84c90c221304254807f00b634ec157816b017e28cc869474f84c605bc264874f1b0602c406582630e9e360c1d583370e9e05bc1318d19034e132430884c1095201fc02d8d3f055e185c0b5903303aa354a3a7c26302de132430884c1095201fc02d870f088e1d5c155874f164e40fc6c08d5d0ca61ac45a78c9702e202fc3b58887102e2d4639884dc964f05bc264874f04c618443ab82ab088e130426284a900fe059c02d86d30d961c3c31d909d0ca62c6405f8171164e43145a8509d80b6358412b909c96331dbc43d87ff0ed6221c40b844700b61c441e88d2b0842) (ReplayFast.packedGroup 6 0x2fc3b7887b0f52337c8c58d3c99bf01fc02d80bf0ede21ec3ff870f19bd33760658cc509860324223817500fe016c3878cdd04e607646838d25054234f468f803900ce1d4c44387fb19bd3496065817500b6358469083d10072019c3a988870ff635942104d078e1e032c0648447074e0eb466e826f04ea016c05f876f10f61ea48128ce981960eac18f80c9211234c266ec70f1a8e34bc1508cdc998b1324065844700fe1c3c6628d431b0a0ab466ed1690e49331626180cb0192111c0ba807f00b61c3c66e8cc504e607646668d371aba348c150915a999b05d403f805b0e1e42f46664cdd8986032c0ba807f00b61c3c668d11d199b02fc8b4816e998b130c0ba807f00b6351c6a58c4f854602fc8898c2f8a32355258bc71106ea1cac59f4adf8992369a515c52d1a9d2856388870f1b32355c6d78fe106ea44dc6d049e787a245420bac23702e923c66bf8d4f0e52366212bc1ad035e36120b7c76f10f61ffc3b688890f0a34ac8c1816f1b0105d60ba825709521194195874f8e96405c347c4bb219d119625484ad1f66333a12bc4651a7e1194478846504ae05d415b83a7077e01fc195874b13ce35ca232c25702ea0adc0b587150e221c3c7d985d908ca34246a185cf18ae31443538c530cfe1d2a232c74f056e0e2c38784650d4e184212bc68f11e21a3c0ba82570e960adc1d383bf00fe35cc69f89e7856e0eac18f805b055e02fc3b5876f110e21ec3a987a9142a23de02d89e68d1f23dc34781a721ea1d3a347c8f702ea095c3a582b7074e0efc1d6816b00fe016c38a87110e1e28ac69d8d091a6a1b0c0ab85d91a86173c62b8c5103961a3c8264a2b856e0e9c1df83ab063e01fc02d82af017e1dac3b7888710f61d4c3d48a1508ca1b0c6b789e782ae018c003821888cb0abc03f805b017e1dbc43d87a9142a0adc1d5831f0e2a17644f38ce908ca355a50ac2b707560c7c02d82192052074468349e780fe016c157816b0e221c3c2e78c5718a21a1c3cf48f782ea095c3a582b707560c7c02d844711ee02ec0d38d090c2e41cc10f48f78d96095c36984190c76111c0ba874b056e0e9c1df83ad02d623dc6848d3502ae279c2608d3d07a228541558d2f1af6331c0c58fd6942b05d468482b7074e0efc69a815704ae1d2c06280c902d601fc02d80bf209e1db40c58889198e203c6bd91511a5d279e68487150e221c3c2ec8d430b9e315c6288687189d23de0ba82b707560c7c03f805b055e185c3cf4257819205d415b83ab063e0e9c03f805b0e1e13243a782571a7e16cc3cf82a71aa60b84137479f95be02fa12bc17509921d3c38a85d9098e032415b83a702d61c4438782571b3234542e78b3718a20b841378a2b04b2353a3a7c1af2301095e0ba87150992176415b83a7077e0eac0b5871104ae350c6848d350b9e055c4bb8141142a30ba12bc4c902ea095c8ba42d1854e40a212bc17509860adc1c5807f04ae0a9c2d9917307a234ac15b83a7077e0eb40b5807f0ff61ff444388890ea61e54407846d09160b447ef8d7b198a330c666815722450b466858d490b9e055c0e54257856e0eac18f805b017e1dbc43d87ff0f52095c8c180190441095e15b85b282eb095c6c1825702d605d425482d106561d3c3618d948e9f12ec6d442d18e221c3c16890171b5e12ec25b914922790b46254832a82eb05d412b879f035a01fc02d832b227602fc3b7887b0ffe23dc3a7876b110e1e543a987110b82171c3618d151b2e05640e29123030e062c69282d119a123de38885c50a2e016c8a7911f19b91e7e0b587110da61b2c38784c50992449458b8d3f0c7636420bac2571a7e06b403f805b04ae1e7c195913b017e05ac388870f02ea3f846d488f706ea2cec88c8b3e91ef1c3c3888fe1083206b403f8da711ee436c159913291ef05ac388872b11ee279c06682b31aa5279e0b387170e2a039c69c8d190342062c4f3417582d61c4436986cb0e1e18ec89e81751b23185c62c8c5d0cfe316a3cfc1ad04ae05ac03f805b0e221c3c06480cb1b2244ec05f876b110e1d7c3a9879f1b4e36a43958b3f06ea354c69c8fdf04e609bc01a8d29004200ac0e78275224607bc04a814f0602042c0c3813119cd05d60b587111b5e05d4394c3750e522cfa6c8c0cb035a095c03f805b0986131c6ce8d3f1b2a0f4415680bf0ede21ec3ff85b3084611246d245b38e1e45a212bcdab0b6634dc12b816b0e2236442e285c10656145c2e3861121a61c4436986cb0e1e106422388050c2e18ec3fd8c5d18b2221c33f881709b936460b5807f098a13242608d7f0c22360430b83d11a5636443fe90839112203a2d9c5b31b5712a425684b109560cac80a45b384ae1c5438885b31a4d362604482b3019935060458480900b016c2238cdc8b6706b412b816b00fe016c26284c9098244ec05f876b0eda1dbc443888910f6205c40787ff0b6634ec69e8d4507a2350487645b380fe06b402d80bf0eda222440787b30ed6221c3af84c1098a032c064816b0e1e16cc22390811b262014238846d0ca600246c445b380fe06b402d80bf0eda222440787b30ed6221c3a984c9098a13040b585b31b2620145f6d15708d916ce03f81ad00b602fc3b7887b0ffe1db444487850ed6221c3a9816b0b660dd48bf817a8b6701fc0d6805b017e44e40ba425782d601fc02d87110e1e))))) (q (q (q (ReplayFast.packedGroup 6 0x1dac44387bf01e605ac38887610d62319c59e838f05b51d863b0808901e244ec03f805b017e1dac443875302de03cc80a8d451116019c2288dac911701fc02d80bf0eda2224407878502d600cc0048005000e00d42368177100a3364243818704ea02ba3b0c0f122761c440b5816f01e6098c439908f0ec121ce07980f102de05ac439902722be23c40d6888a91e31c4438786111afe352c3588fe116a1222e03f805b017e1dc443488470eda222440787b30f0a1dac4438753204e03c40b7816b02ce1c4444584c5142a4594235488b8e22366c6a786b106ea2cf2439c0f301e205bc0b58263098a095c387871102d605bc07880f304c63f8489d80cb019201fc02d88730c2236043588c5f0d12194c13a826f1a9521ce0b5816f01e2098c26280cb01921c3c3b0827304de073c13a88051a8a19546a1480580fe016c05f876f10f61ea40b5902504320c7c551476180fe016c05f876d1112203c3d987850ed6221c3a980f102de05ac0b38711142a1954235d0151ab244242358c4f167a134423646558e221ac430ac72b18cd098e36986cb1b3618ec62d40f382ea03c40b7816b0e221c3c6ae8d5f1ad22d2c7f08d6101e642546b3872b18c606b403f805b056202fc3b9884910d61dc443488470eda2224407876b110e1d4c0b5872b0b5e1a6426a84d317d903ce0ba8089121634c415881ad02d601fc02d87110e1e032c26282731ace073c3958c63206503c60b780f1058a0eac19b817501e6431416283ab063e01fc02d84c9098e34ec6cc82a1035e436405f90b91a9d03ce6af84c7218903c60b7816b0e2203c4813918f0992131c47840f182de1c4430a80f1035a095c8478d7e81e305bc131861500fe1c3c0788d7f1a6e42841508d4b03aa45ba078c16f04c619ec0b5807f00b61c4438782a3017e1db444487850caa0dd459d8b3f02f6005407980f10ec22ce42f386f30faf186c898885a8ec318948b08d3a8cab01fc02d816f04c60a8c05f876f10f61ea430a86551a9e1f5c312843d089a10d41e98d4c8cab1c3c15f90a10d56183c848461580fe016c38780cb0992131c12b8d3b1afe0ab405f876f10f61ea48b48d3b00b6427c84842638cf605d40b5807f00b61c443878d5d1abe06b47f084c72142358488d8d47205a34c485e81d516762cfc8b080bf0caa2ce43b686f31112186c3c2885b02f6222c07980f110e505be0ba816b0e221b4c365870f083205bc131903f205e18ec62d8b251a62185c86a8c5884c705d40b78615088e05ac02d87110ec2409c5a58805035a095c30885c50b821ac462d85170b8e098a402c16f0ec2409c8af816b02ea2d2c30a844700fe016c388870f017e1dac3b688871112205c40788050c22352c35889e711e613648ac8d80900b05bc3b0902722be01fc02d80bf0eda22243c2876b110e205c3a9816b02ea2d2c30a8447100a0dd462748058e2235643588c6709ba1cac2e385c11aad1d860ba816f0c2a10640b5807f00b61b4c365913b0c761d8405f81ad0c22316c6ae476188321b2c369863b2276111c388876b0ede221c43d87530ffe1ea440285170b8a1d8458c8c5b8d622c9258cc51700b63514033806b000e053c10c831f02951d8620c86cb0da618ec3888d5d1a6235a46b3872b0c2e31720b7c6150e1e411c30a918f0e2205bc0d682570b8a145c7dd416f888e05d403f805b02de447405f876b0eda1dbc443888910f61d4c3c287ff0f52313c1ba8d372052019c035831f0012053c2108517029505be0ba876102de42f41508d3682df1854223807f00b61c3c05f87d722e20afc890816e8faf01fc3878d2f0fae1c923b0c1751aba351c8b882bf199918560ba816b0e221c3c30a90270ec240fc5a58b19035a095c3088d4b09821ac45a8cd810ca6317a58cc16b02ea18548138761207e2d2c8af844700fe016c38880bf0ed61db43b78887111221ec3a988170f0a1ffc58c8c4f06ea18443588b5118cd313e0b5807f00b6438a5a5c7110e1e40b46b48b3b167e2cae33f8b3c96331c443878d4b1a8e35643588c6718be1cac3438d571a5613046a847618c2a032c26487612326095a3b0c6150196464c26180cb02ea01fc02d870f19a2130c2648615204e111c0ba807f00b6352c6ab8c4f1a8d1856223841902ea05ac36986cb198a18ec3b08615035a184459286b116323572592c7110e1e319c62f868718b52c6602d8d3119d2185c839461582ea33140588175198a1d8430a825300fe016c05f84190d961b4c31d844716962c946a18d371a8a13041ba8b1916552d2e12981750ec205ac5928d37162e3512592c07f00b602fc3b688890f0a1dac443875302d6059c39280670c2e0014308910902f51d8689d8b25205d1856389871702ea1c3c06580c902ce111c662876104de09cc0ec829b04ea00bc20c807f00b602fc3b5876f110e21ec3a988170ffe337430a84cb169635dc6d14615888e1064388870f0906121c24b84d90d6218523b0c4190d961b4c31d87611ab133766988d211ad207448c44cc58196111c0ba805b0e1e132466280bb035e095c6a18d67074e0eac1d6831f19ba45ac6ab4cdd81960324387827304de073c13a9060998b1324065817500fe016c66283ab063e33746a18d67054202fc85c8d0699bb05d466e825319be43c41538d3099bf33740658cc507560c7c261807f00b6) (ReplayFast.packedGroup 6 0x1467e918f07a212cc078800519e6036c0c28d010e22171428b800500b6112421087fb110e1d4c035815919d506160028cef21e60afc67881d50966020c15180db00b61c3c347906282df03c4843816e82eb44748a18d4682df0014264868f19a6131c25480cb0e1e33cc67e8cff19f60a8c0ba40f1800a43ec07887150e221c4c387841f02de409c15a868d1116022c24084851f7e44320b7c41f000a1c44387816f05c6022c7f0848519f600b40c242e381e2107c843870f11160224159826f05c603320b7c0f12276107c002805b0e221c3c0b785c50a2e23cc231808b090a00bc01683cb201234146778c750976109c40188490f5a2aac002805b213e33c2479c41f0e2205bc2e2851701e244ec84387478832430c002805b1a0a33bc67e888b0c2e0f447ef842719da200c0e8913482df1b2c07886d3083218ec89d841f000a016c388870f0d1e05bc231808b090a00b41e583d5201233e46828d0318ea110c25d872b084624143ff887b0ede334c05f416f8e8e03c4002868f2276421c06e8419218600146828cef19fa185c0b7468d8e2e1c54388868c911700148a9480f81960324002822d0e221c3c89284c119fe36740c28653005609cc6a9441f883e1d1e002888a883f08dc002841f101e1a3c078913b0e8d203e06580c9000a08b484086c30982203c3298d928e8f421c06e84a901960324002822d00b61c443878cfb1a0a3f8487b8cfd1fbe35ec137808319da330413a80bf0072122c8668098883f03c484380dd09520014116805b1a0a0ac420f902720e243dc260868f1a0602fc395876b0ede1dc4443887b10d2205c3ff88470e8e458a20fc0051a0a0ac4223841901ba12a411687110da61b2c31d8cef0c2e1fa487b84c11a06132c20f47e9800a016c6bd90b11981132e0028d0519de185c20c86cb0da618ec15880dd0952016c34784cb1a061cac48280bf0ed61dbc443887b102e1ffc3f448f1855a34ba078c0f1000a43ea346c0872076061407c88f1019903c6669832b000a132434784c7098612a407882a9057223cc346888a91e70014461d08719f51a36002868d210e33f2078c0f1204e230a478c0e70349230e00290e090e71084432d0450ea503c619580f10572001406484c30992131c439880f10ca1a3c15684a905720014346888ba10e33fa407c0050e221c3c67d880f1a9d21ce00287110e1e33bc4078d2e90cb0014388870f19fa3544407d08d03091a3e0d890871a051a363878175a2d205be02d8083218234aa002ccd3000905ae69b86110e221b4c365870f0c7635fc30b8c5881e3034406c9038800b05d407880b1000a03c438784a9208d03c6002817502d61c5c388870f02de1a3c0bc80f106ea2cec59f868d078a3474402c3b1160503c6002868f01e21c443878c810c223f8425d8d948d1f05bc00280f10e221c3c6c1868f1b2a3f846ce84b5219d1a3e00284a9231e03c425984b91b3a362c6d344cd95462ada0b7c00501e205d40b5816f202e05e434784cc8ec30ec455b44cd8e2e1c4436b86cb0c223564044890b078a34746d683b102b22adc4a0826386be0cf20bcd08b1ad105be00280f31a96432c86d8463096a35f46ab40f3895245c485090f8800b05d400280b1000a0b1407883ab01e60cdc69f40f381e605bc14f8005058a0eac18f80f100fe016c38790290f5a21243b980bf035e2b7c353416f800a0b1407980f107560c7c1d383ad00b61c3c6a98089121640f41398d3f04ea073c1509060800b03c46c1800502de03c40b583750e222cfc3878b3b165636a2002c16f04c601fc02d80f302ea00148139143017e1dac44387bf02d635640bc8d4b22861c5c388870f078235241d78b7f170a19fc16d4179800a409c6a5817502d61c5c1988aa3078a2ada0b7c0f104c601fc02d80f302ea00148139143017e1db444487b30f0a05bc6c180f102d601fc3888375118605ec0bc801501de061c12f827504f209dc6738cd51a52463c02980c5014d05be8138d52800b03c4131807f00b605bc89d80bf0ed61db43b78887111221ec3a987850f5213343b08d8302d603c489d87110e1e0dd459d8865000a406c6a2400584c601fc0b5837502f60014076805b2052363c031476181e2360c0788d3f01e2098c03f805b02de44ec079816b0e221c3c6a98da90ec2183c8428b248ec3022405f876b110e1efc387879f20660c7c0e78aa304e209d416944cd81e205bc0b586cb0da6106431d87110e1e34fc6c88da884c706b40d38d1082df098c0b7446b8e1e2422131c175223a03cc078816b0e2e1c4436b86cb1a7e360c0ea81ad06ea201413b8d29048a0cf41e08aa3160505be07980f10e1e34fc6a98d83055a022415f827304de06b40e78275100903ce07881751ac503c607884a9095a12c42559015218a12b466786c3095612b425890150e1e12a435382bf21b61a840b587111afe0dd459e84cd0c8a2c4a078c17501e202c4078816f02d61c44079887304c6409c478846b0d62195459e8a1506ea28ac2e2446b81e2098c813915f00fe016c0b5816f01e623c40d680bf0eda222440787b30f0a1dac443875302ce1c44235426390e603cc078816f02d61c441318761211e095a3b0c0f1227603cc0b7816b00fe016c38787610c2234dc47886b118b602243078689206609d487e476181e244ec03f805b017e)) (q (ReplayFast.packedGroup 6 0x95c240c05d035a01fc1cd837503aa15943b688890f66097c13a84808acb132c6b18d191b4e037c82844cb895602fc071909a8903011407280850e2e1c5436587130daa431c055819f2156127407b815f08b641921cdc7150bb21c446a38d0b1aae354c171c3b10ace173c5bc41858e2e01ac1e287150e221c4c25181a104ae1c5c38982970e2a1c442ec82e306ea06142b389a916462cdc5818a0f012606f466142e38e2a17646a38cc91a16355c6a9848b0762173c5b142d5800a329c1ba87150e2205ac12bc4c91a4d09262b38b1705c5061666b8d1b1b4e062c24589a682d71c542ec80050e223ec465c8cb51942173c59b406b800a01ac1268c9e80d700140c2807f049201ac3878089056609bc13a8d7b1fbe06b412680051966001465d84b7194a01740b5424980d61c3c04482b304e6001416a84c9098e095c1248c9e84af01ac16a84c709921c3c04482b304e6001412b824919590b5638782b30d4d095e03f82d50e1e01ac04482b304de09d41398d7b1fbe42a41cd90f9049200140b58cb2849300ac36b86cb0daa092419e8533029905ae0028ca5196a328c64e82ad007e122c06b9075013101ae36986cb0e1e01ac16a9153035a095c6c08d371a96184436186530c7635fc0b5861702e22d2216ac2d519ee0e6c34742d58736095a078d14b1a8901ae078806b05aa454a232c5cf18a10b8e6d7871505c50cae16f80cc85c717641718da885ab093416a42e38e220dd458b8b370b9e347216ac0050e221b4c365870f194a32b46598cbb06ea194c59d8fb10d8618ec6c38cb0817341743f3406b81720b5467f8ceb01c201ac19542d5865603c405c84c900d60b8c23282d51a36038456f44659b3a038468b42e39b06038468842d58ace1c443944175800a32840708cb481e300141268ca6817302e415482a71a6d02e64788d4a80d7131c85484c9095241c400280bf00d603c405c817519ee327c6778321049233d20bac4c9000a05d40c2c24d195905d618f8005099a3ec412481750ace350c1908d7882eb34f41908d70817312a426390a9017e1dbc43d87a901920ae405c8a0519dd02e625484c7215202fc3b7887b0f52132436b86cb01720cf48148d371a7a350c2b384cc817312a426390a9017e1dbc43d87a90eda22243c284c9000a02e41ba8175049208646524175802a07540bd8d3d0ace350a078c71704960f0a05cc005049232b2035c77110d2211c2548d5119e2353c6a98d571a16159c2e78c2f0b59001607889f300d6001407880b101e21c3c1629178800b421c00240b790d21dfa002c06b016e02cc05d80f1000a016c3878cef19e602e4044903d057a09cc13a83a70756073c83640b9800a33f405b80f10e1e222c67882c507560c7c05c87ad0d4e1a8c42484c70c1e200c67f8d2b19f501ae05b80bd016602ec07880050e2201ac8438cef19d606ac68186c319f60e6c3a5888b0e8e185c3f48517088e203c2e240b781e2334c4f99087016e01ac078800519de33cc15082d5016101ae38787111fc2022c078800500b60adc1d383ab077e0c7c843882519de33ec6758cff088e055c0358753110e1e9450282a7055e33c48b88d04816f03c44f98cd302ea421c078829d074e02dc0028cfd19de0a841538cf319e20efc7ef8d7b207a33ac67a8ced198209d467f81570072448c245911682eb421c0ba800519e633f46778185095633fa0c2c00519fa020c078805b017e43643b7888b19e221ec16287a9212e0eaa0bac0f1000a016c15b83a707560efc18f9087104a33f46778ceb010605d405f84a908ca43cc3a741758ed61dbc443887b0ea61ea447b40f1800a03c487d416f8992463a078c0f1000a05bc0c2902702ea0b8c24081a9210e33aa240c70f0e223f8400284811185121635884d88903001402d908719e641c468280db097602fc3b5876f0ee6221c43d88490ea6205c3ff886b09022c9c01683cb07aa33e401d844322f912060028d05097633cc06d84c119fe340c2b2865485c7130c8c741858e1e1c440b78fe1000a016c0c280b3017a1a3c26085c5164e145c1e583d5210e33e467d8d8d007621cc03341858e1e1c440b78fe1000a230c078816f210e42f416a8463000a016c6828cf319de31d425d80db2282061459383d519f2110c39290730022086a0c2c0051a0a12ec2318c7519de1c3c3888fe10d961b4c31d84c1030a33fc26588ee85ab1c3c3888fe1000a016c2619171164e00b41ea900919f233cc67d8cef19e200ec22180db00ce1d4c44387a5121105be0b7848105c605bc078913b210e0014682888b19e633f467d8cef010612dc16a86c30d1d0b5606d805b017e1dac3b78771110e21ec43487530f52211c06d80050d86340c395848501ee336c16a81551a011216044800500b61214891806319da00cc01d81d900620f4c67c4485800a1b0c681805b029e05140a3831f0a2e08642d88d01000e155c03342e382de0b8c240d027210e222a20fc3b103850b8e0b780f12276421c20c90c3000a341467e8cef05c606a467542e38c2e020c0028cf301b6016c819879f03a20c84676824519e90616044800500b61c3c0658273039e40cc10d868f20e6111c407416f82de463c0c2816f01e2421c85e80050e2233f467d8cef211e001467d90a119e207540418cf301b61c3c3478d0320fe45ba0c2d08702de) (q (ReplayFast.packedGroup 6 0x435a16ac0051f62001465c8ca10e2a1c443878cb50bb21192163c0051942327c38b87150e261c3c0d08c9d031632d4251848b138d095e0028ca7193e32840d3870f04ae194c06486a71975097e443878284af00146528ca7054e194c0788cba80d7421c035425580fa035413e803f012906fe00d874d0f5905e639e81ca81e3020c02e80050e1e0ae465a8175095602fc3b7887b0f5203c411081cf03aa09cc65340f1857216ca035c00500d603c411d8c9e82df00bc20a40f180d603c4002823b195903c638b80f1078a01ac813870f037e358468b8d5107620dd45888b0b0e9e05bc0bc8da2837f01ac0788717078a08ec813800519521a340b7825681e301ac002825500d600140df80f100d608d481380051976452c65340f180d60ad438788c900d600140788255846a32b20dfc235196505ae86f826481e301ac8138235000a329c1ba816a80d703c4677805d19fa020c0358cf7217a33cc116870f19d606a41d880df037e09548a98d05011212dc05f876b110e1efc812911504ea19f41b9827084ab33dc6778255096622c212ac0df0352017404180bf0ede21ec3ff84c90e221c3c350860f0c4a17141638cfa837f01ac0788cf319d6037c67b83b103521c5c1e28cef00ba33f404190bd0dae1b2c3878d0320fe02fc3b5876f110e21ec3df87a9037e0cf467a8321222a2a7456288c1140a1e7c1d980cb0c1e1a8468241bf800a093c64f40f181e234dc0358d5d054201746c0807f1a22069c06f81bf0c22320405f876b110e1efc12a8d6b076e0b6c3588d8284ab001412a41bf9aba344406f81a70e2e0f1469b82a100ba01fc0df8d6b076e0b546c2825f05c602fa12fc4c90e1e097c35382bf1a950b5603f87110e1e12d42b3902511a22c0c5bf827504b23e9c6a541bf9aba344469b81bf05aa0b8e25990d285ab001465682431a46074426480df034e0a8402e807f0e1e40cc8528d4b01be069c150805d00fe02fc12fc76f10f61ea4264825e858f145c849425f8542017423541bf9a2235746c285670e2e0f1438a87111b0617642e783bb16f1061605f86b1204103c638b806b078a061485e81ad00fe1c5438880f11a7a358468b805d0762037c0df825f1b42349c25482c684bf345c6d181ad00fe1c4480b872b017e2e14588876b02da221c3ca81c90b96367a0dfcd611a2e0ec46d18717078a1c3c6a8837516162c440bcc67f161903c638b806b078a06140788179037e097c16a83af1a1e00143a142d58d86347468486d30d9618ec16a8d1484bf42f438a87110762097c6938d450da61b2c2628d3f0c7611a212fc0df076206b403f87150e22097c25b8d27058f0174044870f019609bc13a902484bf0ec40d6807f0e2a1c44693805d01121c3c065912504de09d480e41bf8e2e01ac1e281850e22097c17183b1058e35148078d430ace233c0df42e3899a346a163c717078a0b1c06f805d096e1c5c1e281bf096e01740d6807f1b4e1ac41cf42d58c2e1c9c5cd42c781be017485e81ad00fe36bc80b8567017e0b543b0876f063e21ec3d4824304320744696425f800a1c4465d8ca11f6232e41d8872b170905e638b83c5217a06b403f80050e2a1c446548d311a1a05e46b4805d037e359c12f8d268437017410d425f80ba3434044870f019613141398d631abe073c07090a28493022438b87130e1e414c13741bfa17a06b403f87110ace1cac16a8b8502c625ec0e081bf0b5e02fc46b884681e31c5c03583c5030a42f40d6807f0da61b2c16382e30492095c1cd808501ca033426290a90c7612041ba84df0caa1db444487b304be0754078425f84be099413b8653048e34b2240cd591a16354c1d884698d6241da1cdc06b030a1c5c1e282e30e2a1c4c14b81a108d20e6c03581850e2e0f141718715034211a412487111a4e075402e8375217a06b403f84c5090222243b684cb09bf137c6ca448186ea01fc3d9914b04be09e466c4469a17a34bc6858cc900ba0ec40c584690e6226ea12bc0050e1e32ec6538ca10ca60dd48cd424980d6061438b83c504ae1ca434690bd090209246a142e39a8e452c6b44185830a0afc387808904de09d403590bd035a01fc1718d3d1ac2345c02e83b101be03cc81242e380d6061438987170e1e022415f826f04e6076414d81cf04ea42f40d6807f000a03cc17184c9019a03943b98ca885c71c5c1e290bd035a01fc38a87110ee21dcc07280cd098e176485485651a7e34241718d428acb01fc0d690bd0aca1dbc43d87a90e1e45a410d4773800a3294650906f00ba0ec481247718e2a1c446868d670ace17646b185cf16f22cdc1c78c56873734245068cc684af1c5c03583c50735061603581851aa20dd46b087170e2a1c441e28d170762095c3a7c71116062c4438a8da10b3e175c5824469835a01fc388870f1a8e3324685818b01aa0ec40e489b513621e6c2348af48e8f1dc405f47298e2e1c54389829703421ca41ba87470e9e159c68d8a0d19ad1d3e3888b03141e0ec413c8cc28e8f1c446868ccb1ace062c2b389a88e531c446a38cc91a16355c0c583b10ace26c2346c0050e22329c6548ca11f620dd44024185830a34bc1ba806b1a621c5c38a8711078a34241d88b030ace095c6a146558956356a266c567049e0b5638b86d70d960cf41e084cc830b01ac16a90bd0e2e1c5438883c5030a) (ReplayFast.packedGroup 6 0x180266cc7c1109d335e2f090ac99ab164c2eb4cd38b1e143209dc4f50afd04d609d801f02693346277850c999f0dbc3864ccd87b610d220bc6bb0c0910362068023082d332e028849707aa103a664c7d3060d24162da85d6920724143978902998f1624277850e998b1ec442885ff0d721402661c4ef0a253306276851099770df4103831c997313b42874cb786fa0c5a65ac4050c1932ce7fc8690996317ac3314caf8b1611e42be4cad857a0e9a655c5ef0bda00c2654c4ef0af9329e096831a994b048428747e187661f82651c11103253286177837a84db07641364c9f85c20f0264ec4e50add320615e83aa98eb017440190b5206e42ec008821a98c7020c25b880898bf02140d04c5d80a202a262dc7490ff931662118c5790ca019a628c5f10cc5313e2c981a4985f00ec221842317db21940324b7f96fe3cfc2278f3a96ff110c2248f3c96c7161c2c88183003e02a25a8c045015116ee2dd84f50af92d2e07f817e969319dc2524797812a1e5c0e24b3f820a05fa59ec35f02992cee30584150b12143a59cc4f50b0e16d42be4b2b82ca0512592c3d3118714b446148d18cda2342591c17f0302041c2be4b198ea6019a453c07f00ba0ab40d688a688d317e423446338c5a18cc36f4b178bf61b7a589c5970e410f761ef83dd0dbd2c2e87f842096070e1418a416b81020aa41ba816a95eb286410d4adf87b2103a55bc4ed0a192aae8858398954707448918a1904312a7617b83149467131421d4a2b88b210d250ac4af1011283e01a844d091e0194506cc45012d28163ae87ad09b905860b0813093cf19bc33449c78a5a170a424c2a703aa020402e90bb214e21224ddc5e10c0926d678d85d31e3926a635486a70be219a24d3c4ed200125ee2e984d692830f34210490b88be103a484c0f7029923de30784348f2f1d243cb48f387b2104a478c4c910e523be262886a91af0b147e348d18bd619a2467d127229a135a464c4510ba6449c84c81c49187131421948c185de0dda458c48f012d227e2ca850e911b174c0e2488b81860e9a444c02f0821221e228912690f71b8439048799012227a43bc80922ed21d627f811490e70b1435448718ba63e3a437c3d3087521b60ea905f1093212410c486b8a5a10ea434c5950e41218e82d806690c3131c7d74295879a108a148c2950e3a0a4242ec81709ad21660158101062e084a429c3d3082521363388296859f020413b81d3059d212e16b873d05a5212618f83a887b30f641eb86de908f06bc40448418faa1f2241ac0d5007e09f441a483984ea121c0554837a15e108a235c05b08d50b3e14f82ce906b01f483d482b80ba40ca3cfc05d0f3d209602f90728233048c08c482181ba464240ac4af2221204e1519114901f01f4670480d895a460a033c05b00cd018e02d806280d3016c034406580b6019210cc05d0431026603e809884c30204130417780fe05da0bdc07f02f5108e02f8422812b01f404a446f810611ba210c05f0841109e02f8426884b017c212421d80ba0872110c05d0441087e02e821e88db020c2364471810611c204bc07d012d026e03e809a84cb02041324473810611ca405c87b10691df643d877c9013221c8a34741910e1d02402c88710c51fbe443880c81eb1fbc07a47d38fde1f4a3dec7ef0f791e4e3f787928fff213442047fb909a20aa3fcc84d10151e4642687908fe721bc43047ed90de20523f5c86f10111fa643788528e8b22343a247e7911a21723e0c88d10b11eee3f6886c8f6f1fb442547b38fda20e23d6c7ed10411ea63f687f88f4b212443547a390921e8a3d0c869108d1e6e43488368f1321a43cd401b9112006a3c3c8890fe51e1644487a08d7f21e435f478390ee1afa3bbc8750d7d1d1643886be81eb1ddc07a401b8e8a006a3a0c74100350e661ba81ad05520e62168c05d05a11dfe37f8ffe8ee702247f5447d811611f2057c085015d02ae04280aa86331b9c18c431b8dce0c6a23fc08b08fd120e04584828ccb1c3c3324273811209ca135c08904d509b6044826c84df0224137477181123e92138c08904e1143e372850e8aff1c442bf46698e1e19a22c0c7110b01160e38885828afb1c442be40a9810a02a2053c085014d02b604280ac8c1b1b8c30645158dca1452288c6e50a211436372850c8a271b9428946678e1e199a335c70f0cd5198e3878662862f1b9c18b431d8dce0c7218ac6e706291c36370870c82ff021c0bf4183810e060a2c2c7110b0902fe23180be8d1f06b4347476f800a408a3b6c16122011dae1ed8fca8ec3001465d474f800a32da3a6c00519691d0e0028cb28e53001465846c3800a32ba346c005195519560028ca88c23001465245b3800a328a2b2c0051941137e0028c9c899b001464f44cb800a32b2167c2cf04c112060ac81c488d7174c228918488d317dc01844658cde1c821ddc7cf076721bc3dd419d8ce61c820cdc19d0e3e066a1cfc67705250e6e15180df07620b4a1b9c7c10f650b8e33b849c85ab01fc0bd82650f6e1e1a163c8490fd502e6156805d035a02e489642578f121eb20bac71f078102fe843806b056e02fc1d540f18fda204a05fc24d00d60adc1d380bf05c240f205fc005194a017464f806b1942069c15b831f0106329c1538257058e021407380f1019a1d2c25482d50d8605d465880bf1466)))) (q (q (ReplayFast.packedGroup 6 0x1cc43978b8c97472e8c39d8b90a17b2ccc39e8b0097b70fb47f34a5b8e7a1cfc5414a1194aa1cec52d48c594221ccc46245778aee2f6a508ca11173942e619f870ca16f0d046aa50b18812083e107860ca15f27f40888c28a15b42b4397872d192942b68878c98a15742ac397873d14bd42ae54c873314b542a639687351531429684a90a38e5e1cd454d50a198de1cbc635509f98f21ccc5c6509b8a92152c4e05097837a06420efc1df057609ca84aca990e5a2a5a849c0f9027142462a4854b0a6a2ef2847c5490a6a253a4f6c72d13d942363968a869b3703746cd4b3b80ae2cea3cbc0d30f2d232606e88c882d706b40b5446b81ba11aa42cc0f710b1045e02181168a431bbc2904ff58de63fd26d4c0dd1b5133b60718cec9a1f0174687448181b21202686c4af1a19315e06e8c56a0e30214838500f807e403a6c6c1af1b1936063728d8083df00e40f74d178976345a458c0d7116135362718d4c96c7164c5b14a0f81ae283a40ac0e11029204e06f8812901f00d440750558956415280bc03d202d3e962cc8fa49acb16446b24cbb86ca32ea658c66d19611dc615d8770a117185c41250898e361752842c4c921030afc06648dd8e5e1cf446e507f83d60a026a7c10f1a9d41ee1f28cd2822f13fc08b4cfba16e000c0098cfaa0ef052c757c90902c938e613b839a98b3130c15f86610d49209662c8824844307541104d4780a604e2290c4e30a4214e46a345218a72138c2904d239c72348c75750758b1e143a839c6f90dde1bd46494bd58aee2f6433e8bde8aef1a0433f8bd4812b00d404a4107820e15da838c0e511ad41b60e882ad04312d460728b50a0cb011c07b815f0265418e277857ea0c317d4018505d927a24dc1a28994a0ab0f3c244846ca0a718946ca5051855a0c843cf409581a20254031504f865a320281fc0ff21c91a8e33785f708ee198a350c6a101961a8a81cc051014d40ce025845f00f5367e30b8d9ea05f1654289502d887e3832280c4e50a0140a63d38218a04715e40c14e39831e062471c5021998e103a80ec3ed0a6e3dca80dc58b0945405e0c780d3012d40562cb8cb89b8f1b642894dc19b82371c21f8dc2a01f09f404c5001863e1e7a3a8c75109b53ffe0e882189feb1a0430d4feb8b36175a7efc4471ead3f5e2288f4e9f9707544154fc783d60c346ac86069db70a9c82a4743817e1d0a76cced9088e3b6a7dfc64108253eee3e5830c9f67165465c4fb18cee3f4a7d7c4431e953e9e23c86629f4b19dc05284a69b4f07446d34f8f87a211b27a3c1eb0c0d3cfe79d8de098b300640038c589e7b17842ff451d89c6147279dc447089a3d1a78ec753208a108262dcc5b012d3c6e33a87209c8f043c2834daf8e020d8c3864c2f879a30ba6d6c7010e1936ae69e86909b531d644008447084200240324da7854220aa412c8250435369636c86dd03cd368e1e68441084136860e88d9f855e086a6cec5970a19366e26b886390c6206a6ccc04501ca01ea6cbc023005200bc7cf85109b2b131c21a4d93818a030c3554d9187aa11f22bbc577200d36362b3817a9b170f8c36f4d8781820f5402a803084430a9c1104d858dbe29c6261865d07c611fa3f3c7e70f91273e3e988850e15258e53889631242043c4e74963821604444b14a71925e26640868a709b07051c01280cc9b0313b46bfc7070dbd35f638083610e1935ee1f68d798bc617fa35bc6b50d6e350a6bbc3eb0bfd35ce38385329adf01440574d6b9dfe3c243298f1091f71cec47d4cc98bc61804664885695eb2bd4033451f904620bc28f4d69818e0eac1e14d678d9e1c3248ac72d1229359604580850cde128a3c1c7831ac71fec2804d618ff61e0a6afc5990945357673c8e6f031638826adc6011ab31fa43e74d5785da042c1844d5585da0c22693c3811a4d354e2c78cb8917739dc0c58e18914b0e2c1e248a18bc6180244ac5e304b21962448c4670ad1223e44788a11122044444a48a1821a042c45d488f911e228408788a49aa31bec1914d4f89c614ec2814d4d8df614ec0868d4b8a3e351e7fa85029a8b119c32d4d438a0634fe1848d3d8fa620b230fc61f0dbd34ee46d8733123134e61b88d209a6f0dbc6904d318fd217fa697c7f30cb1245639a89149a5b1bc417a83450612210642083229a530e041e14d27810a021c2c981a091bf1ce439688de9a4b1c7c1e44d23831a391a690c6ff0e19347e02880aa9a3b078c0f286de9a37020414f88c69a330f5c27684150c7e103a3a0c05d03a21d02515c3d31455345e30b84249a2b11fc3ab858b0275344604184b51011343e15681b1217507be0e881ee8247048c18e4d0d8b9216c2685c0e7051202aa684cf4d089a3d5a683c4c708710a1615982851a0b07641354d038e6a1cb45f14ba19a02340c39787331741340e64d873d1749340639a872d0e722e8a67fc5e30c0933f624584891c4933ee5f6842098af12b42238c57084933e601a848b012d31162b3846c812b311404a4875808621d267bc089057a03323bdc44f09fe01943bd811499eb04148034cf380ae00c2678c5f30e0a1b7a353c0c501861a9a1b9c29f05a60dcc5cf4cef853e074c13b826099db1ac416d4ceb81fe0532674c4c50871333625f8ccc99cf039c0554ce1856e0eaa66fc4c91f6d0da61b4831699bb163c2ee4cdb8bc2) (ReplayFast.packedGroup 6 0x1e0e2f382ef0f053bae20e8c4a9cb30ff427885129ca73c84775827d1ca5395604591d889eb1c4427a4e4f9c9e3c8c72c827b1de1393e727827704fa3952727ce4f04f23bb2501c391071e280a27ad08f09e935fe0be91ca89eb13d46bf51dd856609aa1bbc25906ed22c602088b0a3b703fc0a250e9834243a40d251d987aa00c28ebc0cb04d5475615e8272a3a7194c1304b27964e01aa8dbc3e108f931068398c40823b0e1408e5191a282160a8c5c19702c9448e16286aa9817131421a41fda322448c605411d83fa451408e51438e0a423c36f4ac3a3a62b0a08ec11d062d2a7e1c78a9e929f253c8a1516582061b7a8a3d08f067913de38384f6a28b0be417d8030a11f0bf417f80308ab3423c4a68559175d423e2a9854b12a123260ac88c895872c3c1ca8ac2986716846194cfba28e45148b28c1094bf165c7cf8031023e143a4a4c94919f6462c54d494992922e941a78a5e99f70d348db4bada11e2eb257fc05f19f52ad657f83951569474e1c8838f155d474607d80fd0dbd473e338870f0e412b6e3758ada969316645a451cd85de0bb455251cb89f615fa376c6ed1885472686e8794a38f47248e385510a6e25d28e4cc0712d615145da51c7977e14ec4ac51c386da34824a2c9450e7a1ccc4c94945928a1cbc4a451c1a38647042a8853b1779471661489910a76311a8e1cc0512d215145d951c192ae14dc4b951bf8e6a2be21a4ca4d069224da8dec5e31aed46ee37586ef18911bc637586f115f146e6675819ea36f297c1a88936973b1cd45ce465b84a6196a8dac27d012931063798c408cb7118c32d51b38912366a8d8c3d3086d46be43f870a986313942718c30a35b01e40b24b7389ca138c5b9519387e2464a8d5c72f14d146a65f1873316b9469e52081eb152d46965f2872f17c1467e8cf8c68a3470d8469051a18e5e311a8cfc72f18c92b6e37a86f715b546762c985dca337420c40c517f8bc607ac176917ea32f03142e251958e661cf46334b81970a1cbc5c0519387da2ea28c8c4e509ce30128c7c5970a1d418638186df0be717cc830518d87f2144a35ec6bd0ad5462e5d2834b132910c6218863aa31328ec26b518790764542344c0e30d620a9434450a1a1421cc439d8c8495c71cbc5715185a2be1f225d3c3f107da2e9a8c1c2ed068644426b0cd610a0946063a387a10b5945fe3a2884f114145f60b3819ea2f31fe442a51778b2e2ada8bac59f0b4230c28b9c5e30cb10a060f58f4705021ef442b4cc983d633222dec4c10b7945c628290d71af144660f59118a2df0f7421d516da1ae181a8b5c649150d350e2728d42a2d3067c0d0804d026d456e37c878389c61e0a28fc4e30a3d2eb68ad8bad0a8225324b6c96d177214ec4a85167818a170a8b2c5571765458e2608d40a2c322d43fe515f907615aa4b6c5370aa225b28adc53d0aae257a888c10f22214566260847ea2af0fa47f3515586d605928a9c36b1a514546272856aa29f0084017840ea28f451c8a2514b8a96153c2a98950a2933f8429951478a9a15445e551459302255c2a48968a28313042e150cb810a022c2514341a2820d02848d1472122432c8a25147a29645248a3514b980230442a18baea29314e42a78bb8a28f2f2c29b8c36a28b301429e8bb2929f156429f8555129d450e8a185470ab62ee28a1c9510a8625b2572c087010a068a1a0cae506822e3a82ec34f20b944ee2cb913aa2830d141a68ab8a27f0f54241513d809a029a7c3cf7b1f0e110c706513b82421452668c58919a144e6202850ca26f1aec18551358e0a17d436f51338b4a167c61b4ff385da042c1a18ff3032544c639f89eaa25f0f94286512d80ae014c2894d6387da35ec6b18854a24b0fc467f512389c630ca890c73718dd447e084830aa11b2f943988bca950b42345424cc587e23312570c54b15c1447608689369a7f34fc2834cff822243ec67f50f9a1f2215288dc36b0791427e2f38687213d44661768306a22f3564186511589ea35ca48dc10f1235444e1f68506a22334fc6a7510f809e02ba886c2ed068a0c1a6c5c3e11b15124e0498492a11b1cdc846510b8e5a309a4f6c73713d944263e9830a98db321c3988c6ca203356418550fb90aa215c3e987fb21f60c2a87ec203052543ee35e8504a1f31fec28350f787e217fa542ca9b0e622a1273fce751cfe062c71850f587b612fc23f49d98a72276286fc37f21bd43ce1a28ae890f70dfc43d50f198261cbc3968c28982730ac39a8c2c981f304c3978731181d304e615873b18252a1e54390f10e5e1cb463b50f1950e31e439a8c7a950f1cc439d873719352a0e8788a830e5e2a1a878c7310e762a62871d0e321db1cdc39c872d1721438e87187330e7e31ea871cba50e622e3a52ad0e30e6e1ce452a50e3950a1cfc52e50e1805600b413980cb0ead2e7639c8b9ca1bf0b8414d50db9ff2230286cc50521af1fec42a50d58db21b3429950d390fe1f2c3d883090d7a140a611c2e104060a6a60dcc230d02306a867c67f0d0e2f5a866c67f0d0e3072494c111021e24a2847c54d211d432e29f8555175913de27b86de9a1334246f3483f8f9a20fa863c6c10e410b96172829aa18b43145b8872f16d94316399873d1855430e33e8c20a18329e43978a74a13f107430d4ba3871e2cca5c6cb8d0e7a1cfc84f4b8d9746)) (q (ReplayFast.packedGroup 6 0x1ac425682311c3200e4033875b0eba1f1c3d6925d05b52e9611d82471c3638648fb8b4d888a38b25a3ce2d088a38aa433c1631b62112471643a39c2e069c0d581a91c2a38bc71191db10ce386c160836b0745219e675852d209e387471391db02c636c471684490a2e053c4338e31058a0eaa433d2571a2e00245f64699856212c421984350a2e14b43078e2f1c5a1cac0d886991a1a1e84433483999660e5a26dc0e309621ac426d883905ad2c1e25880dd0d622814893461f8c46187a582c45920a515662ac8df5088e3de22acc43f0886382a2aaccfb0ab2452c2ad855512c12af671a8d5c95772af45a6838d15e12aa65768b97071a2d1a553caa715760e545834aa787220e3c5534a13957a0e441c78aa89407280c505838d14252ae655c839516092dbe5b88b910a962e9252ecb6f1372044452e528f925225aa298c5310dbd3a869478ea1091a38aa947c48f091238a2431c0dd10c6136288ec4ad0ba6111426e4fad80ae1052754c04d0271274624484d90ca62064841846e9343015409c44d9891213624cdc0dd08a213748a680649247248c4e8810f133524a6494911d13412a961c7839115492a7e1c88a9e9cff2b5c598838d16e12cd659a8add071a2dda2b8c4950ae2491a73bc12d1ced2cf659e81649cef0e142cb8ae49ce7138c29c85029cdb044473f4ab78ce62ada691cd231ce52ade2ca8405094910062008ab6984719d4611484d810a02244264e3b8cee3eb26b4c36b070235a2420c6fb108122ee45d8e6c8fcf38ec754818d1ced0eee1dd87e6a51b19cc865528b92221cbc48c52898b86161c2c149018e5e2402943c18b03894a1687f8e7a9b8f16542028dc719694a0e044808b11a1083e33a840b041d4a0614c80e7015107ee2f781fb196949fe2e781ab03950d461a88a56a4fb1cb45bb41d783a2075c183421d83a2087293dc73513b949e635d8306a4ef1cb44eb486590ca481a49bc9330e5e24da821d0430bfd49d612683c8a4e741143f84c5b81ae481c2458c5aa4e303748f2526f8222277a936cc830e5e321a4cfc3590679257e2dc85d48e331c642ee492d93aa043c4cf491f925a247c088895ea3ff010c8ff418581c606121bdc2ef04b20dea589c6e5070e2c4a1f0c3e10aea1d5a935c6e522ca36040a3488980422222934c04d015d44e62ca913889ef13dc01852678992130462852658b9e0722931c05b01b60a7c3a3526187620a8c41a525f8dca1c442c48720a4271c6c38f8296a397165c909508b808a472a593cb2707aa01aa0b0c4ed1972058428650479aa6163c7fbc0550a193f967f284e31fed3aae26490469c6b422c71a818d1d55497639f84dc909709f406a90a70f86212a92dc0f901fa15fa92cc5970a25422e0c78e3496130ab410f4abd97362c241ca8abc9d5b12ec8454e7d81a2019a73dc1a901c21dd2720c2bf04e538de2ca851497472dd45d18c48915b22b40c681891c8122b671b818f1d5922a6456872f115139ce7168e73031639f2738ce71031639ea71ace3f031238d292bc1d5106f12ec41b48b391fe22cc0f588bca4ab00e403252538e5a494639a8992a49f1cb439a89fea49b0e040d0524b9a3a09aa924c4c10af23642923c4c11b2149162c785d6a487183c478524184f20a7c169523f9a3a1dca0b0c05502c140ee81d84cca47b1e240e5416181ee058291dc3d10966108a91cc03500c948de4ca872f132148c600f9230a46b0bd41bc5233866e0cc41e34185854a06121b9c1d304ee0dca918c02d08211ea63d48768a45f19346cc488d81c22232916c0ff028d48ae0238fdca453011c09b5227897e0f6c21d4c7598ea108c0099225803220aa4bdc44512f5488e1ea9158a44312f434d432580ba0c9290fc36b193f0dfc64f521d9b32094290dc0f7029148662db85d882df015c0b7821289b312ac26c52178db215fc2c183e322b14856260847ca4273e7c286435586fa0d52908c37d040e0d52907c47b0af945261ad83c686ab0d5454e4fc99f924522906c0571ca9482e25a84af097a3e2a904c5671d6112160718484a2bb016c8ae5133806e03bc0c480d902ee44cc0324da38972368a903c4b307a21082902c0ef034e05da0f2c26f04d6079433152038b9606ac240520181fe408a3bdc0370ef547fe1e6844123fb13fc1f950638b12418a403c7b1100d47ee06d8066a3f33fc40c851f78976074441b51f58cc211fa8f9c6510d4947c606c81c32132019258cc2ef0e891d0601c8741163147be054829aa3db347413951eb87060bdc1ab8316837f07440df906c98470dfc6114da9895a36a2676c2a519d92d260528b48a3d316442ee4ca58b2e3292858c677216132d63398cb4a01f0354807413b8b0e04ea6bfc58d1afd21b615c82e889430a9c436449f89421c6c24f51e7864241b241bc617106e367a8f2c44d007601928f1c0491ff54786023807aa3bf214430351d982221a4262fc055081d25267fe8ff10d210b9604e82e491b7021c62f44a5810a022c25244f7a11e13da44dc9490e5a226c46d834b1179472e07280aaa38339542c14eed8b1a3bb20cdcceb033544ce82c87549e47470439691c698831bac62046358c6a1b7a627c381189d3bc627285049ddb16ec0664c3380aa04da376d13318663152108d0730dd90476108811c8fcf096413f413b8b6a04ea32cc7e70cb1) (q (ReplayFast.packedGroup 6 0x18e6296927e8c630cec19880ff1c2a06b41638e1b00ba01fc08181010c4e32fc65e87470c2a38bc71584ad0956389c714852d0c66489a317c66104e518562578e2a86770cc419d43998ca209cc70e433b9c6203fc70a81ad058e386c02e807f0c4e0e641d7874721761e8485a833b0a2e18547138617244a109a30ac51701fe38540d6852d1c5e38b43958d0d1c550cee07f8e1500fe189c0d682c71c3601741d7877501e2231c3d2802d0c2a38bc19d86171c4e489c21b8e2908b238ac2b390551c490cee39586272442194419d4615858e386c07f8e1500fe06b41d7802d1466389c30b861520a2388230ac2c71c36185c02e80ff1c2a01fc31381ad2176416c85a86150296053c0b18867256a36c230ac2c71c36185c07f8e1500fe189c0d69000875f12f425d84b71c5e389c714852d244d0e6671882c71c36017407f860f07321b34381870502960cec96386510c1e38c470a81ad00fe189c01588c70e8e1e9482b87890d361cac71783af0982499c335867104d50ebe0a781ad01da17142e185630b8e05ec70b838f03950cee07f8e15035a0b1c70d862700560cea1ccc60f1c6203fc70a81ad058e386c08181010c4e00ac65f8cbd0dbe17c419dc2731c3a4b1c71a42c7858e0cc695c8e2a858f1854713805f01fe385431783371c4606b41988e210202040c65f8cbd06761b7c18f807f0c4e4a847188e2b095a231c1638399075e387c1158235169a38646d8803922b90e6601583991c3a197c720461581fe385431783371c4604040818cbf197a0cec36f8143005a18c493f9227087638c471484c51c5638bc2c292a50ace1852317c103020200ac65f8cbd045218bc71386310c721b7a317ccbd197e040c080802b045218bc71892a1847636c47158237196545be8b784728c6b069c70b4627853a18d4718802b25964a843138228a5434b2c11b8e1f05464a8231ad2cb054a4a8a317c62f0c694b2e70d82a71c3a0ab471182af1c620a740158cbf197a0eac13982ff0cbe0ce48b24d158986197468a51e5999a36c42e484af2572116471291e525821d4c3ae88430f5a16b44108563090e3ed2964cc591c394b060d58e168c43016c2e484af257232fc65e90bb1012416c40b91e510424b040a7848701160f6c25f8fb50ac6460428b843b2592052c310801f09f6450a964c05b257242ec82d917b23c93ee60d58fb89fb301747ec52c7896238aa962c05d1c3a02043a988091c4606a470b52c38976185c21152c1a57238a475084ab09ad474e06c904d82b201921dfc3ad25720efc70b8e21035641340ab48e18556474a0b5c16b046e386a0b5c60f095a4ae402f86171c62132415c86a511e219447118d89019a387404381d502d63852461c8c3049a387c92b8e1701be0f6c714808307a638940168e2b093e3a842558e2d0ba6112c26b88e11032205c841880920aa069c2b192bfa00e385295ec4511c594aee011807aa573038470b52b79456389295ac0650012108a4a0c43f12814ace0ad8e2ca563037c70b52af84623862955ce2d255636c470b815b255b093c71052ab9c5a056470b52a981ba457293fc4c70875055e06e815724fd456611d82370462189c6d88e1f1c321a64713915905861aa234cc0390c4e131c51586991c4a19442268ba50ea643743f78cef1c3a31647148ea1254f12ac1e7846ea54b1ac4951c2371c3d1a6616184c70d4910be71886b1019610ac2178698a5430cdc711529f8202459294ec1d3054e086a50cca1900cd4a6e28b8e171c5a174c2968e2f095e06ac2d852998a2e053294bc52d1c5d3ee62578fb8a52b385c6d88e2d252705648935291a51217128b7c65104e5090e1218e20967b018459e514783520a8c404463782fe3852199c081055242ea037c3331c56058c0a084ad095612c47138e291c62022c1ed92270ed64a44382863700de451a199c1650662386c6d88141029e0c7c05a84a91c5a32fc65e816506660ca41968e231c5612b42288e27224e45bc3a9860f20be2c22948c4a9011612b425784b11c4e38bc71883db086601d446b4cf387b233ca344cb4d01c20f4402f84ab0106093470f92570d12204440d90bb035206ac0d38e231c5e3854948911d1c594a4604384ab0d6238c446b86a70ca211cc92ec56320553f6619b8e1a8d1342d49038fd924ae42d49038517214e1a240d481a71c463854675831f066e386c7ff92428d131a24921c2471c311a2604184ab01c20f44853824f04761a247108e1b1c62479c6d392431c45495e150904e9f970a84256805f01c613242618e2f1c52020c70b81ab217642d45a68fcaa2b32d3470f80e30072019c3a99045196638c426484c31c5e38a47e5cfcb240d452e1268e1ea09f08ec70d4fd99f9638ba5d2c0dd00cd1a265d286889f97146471643e189820f827bcc05d0eea20ac078801908e538d60408fca9c17185c25d90b5214e108c6fac0191b3d357659d8cfb848e36c25f6cfd9043d2cee07182af088e3ab257ac00300222bd243bce150f7703fc2bc90068d132fb46d845cd87a238a41e68e2500260f2c15286b101c612b402f8775118e21dc3d687bb0f72121c26e85cd0d2a185c70d8cfb1c5e491c2ba8b3b1c3233bc70e877104ea1a2267dc0e30d6213742e48e2c8b9b121c1e88e29079619448ac85cd1c5d32ce70f8bed854a038c2238ead1c36) (ReplayFast.packedGroup 6 0x53c2438147028a29c427a847c8587385c2e98e2c856b385c1db86891c5200640b18e25009639540e784ad24ae0ad485a90a70842145c0a6831f0476086470d42b5a5721e6495981ca82c70f3421f8e170d1238a4256805f24ae4ae471685d302c638840ad83b70476072c70d87990f2a382c4048c751c62020430792c882c7017c70b801902c6051c87285171c4610841d88801216a1e2485d81c900fe061c31b4295895a10fc14a40f19c4e386c0788e1903a23f2c7188b3b1b3e36c485387c31c2e33b41db92ac81e30a8402f92b9095200646ae8e31098613247148e2f01060f445a692c1118e202485d90370ea642d42109299063e03c467d4067846e131470f886b07a6389401d83db1c5238b422884c52572019c43186b11c620b0c15a415d8032053c0ae90e51c4105ee15092b10032416c85391271b1e05ea15dc3d3256213743588b051c610ad63ae87ad0ea61fbc2558a2b1c4a33f41e7848508de47cc71842578bd61832121c3d31609086e0d58d10835b0afc31740f181e2019a0bdd1fb01e3001c10c40198c4e03b40168cbf197a03fc08081031c2a01fc07882c7003238c415c82c5057e0b0c70f8e231c3a386c958837500ba086c0bd8e270c7238bc2988e291b1a12d480c417b81e2006471882c31c3605ec15f8e1d0572387c1628e2305a20c84710831f01fe38541ba92b1048a3864148827714060dca0bdc0f1003238c41618e1b00ba03fc70a82c51c460afc70e837503aa0ae470f92b1058e032c03f862701da00b43d390a7120e416485d826502f612cc32881ac843703c400c8e310586386c15f8e1d03aa0ae470f92b1058a388c06580ff1c2a040c0808627197e32f430786331c4e1c0c12b821a803303c400c8e1f05660ad470e8e1b04861e9c15d860f1db50aee07880191c3e0ad470d805d058e03fc70a807f0c4e090c1d7833120cd090e07f8e1501e2006470f82b71c460acc70e8375056a386c0ea82c70196189c076802d120e4164132817b0ca2194c0d6c5630eae38a200cc0191c3603fc70a80f10582388c15d8e1d06ea06b41d88e16835b4ac41b992ae80334ac416380f1019603fc70a807f0c4e00b40d68e2f097a00646d8833b1c4e090c307845d0869090e9588da71c6a386470e82bd1c464144121433ba562185c6d3924280330b1c02e80ff1c2a01fc31390bb216a231c81b833b1c4e185c6cf879f0032001c18f842721a241aa19dc2c701fe385403f862701e2032c0818101005a32fc65e833b087a3f3a19dc72522ba183c01d92b6835b4b1c02e92b1058e03c407f8e1500fe040c0808627005a231c3e39037035a388c70b88130d6238aa0d6c0cb057a38740ea8d9f035a389a163c0ff0c6a38520d6ccbf197a14b47e6843a81e3385c19d8e31258e03fc70a81a708460cec718802501e2033406782c71c36017403f86270056231c3d281ad1c6a0e6434d4423896e389c2388e2901e203fc70a807f0c4e00b43079227086a14b421e8a2b08ba38b47178e251c5618846d841ad81fe38540d3807f0c4e009407880cd019e0b1c70d805d0eea1eb425b8e2708e238a419d8e31005a06b43078681244e10d4296843d1c5e205471541ad858e386c07f8e1500fe189c01280f1019a033c0d684231c4512de19d8e31004a03c406680cf035a388c1638e1b01fe385403f86270c2e12ec70b81a7084511c60d68e2308e2050c1d544718972389c19d8e31096e118c01280f1019a033c0d68e23058e386c07f8e150206189c016843b0c1e11c49488e2e89730cec71882c71c36185c25c433b81e21aa465e8cbf0202040c0d68e230c620cec714860f0c6612e4713433b8cba0cec36f463181e206b47118103020232fc65e861f224512e601280f1019a033c1638e1b01fe385431384b30c6a2d1c63a447180fe06bc211d0bf0f3d0cee19c83aa85ab1cbc2d740f1858e386c198833b1c3a075425481ad1c46017407f8e1500fe040c31380ed0846389c26284bf098e38bc2c28e291c6206bc2b38c630ca6231c3ba84b90ea60b54424903701e20b442388cbb0c9229fc6968c60884738ac1638e1b06620cec70e84a9035a388c02e80ff1c2a01fc31384231c62132471781af118e40dc85f82d08847075425480ff1c2a189c6cf86170f5e38d487f81af084638bc1e884c11c510cee07f8e150c6a12a41638e1b00ba03fc70a807f0c4e231c85d8775206e42d4078833b1c6218c425f8e271c56185c6fa842389522d34211463181fe385403f862709520b1c70d805d0eea03c419d802b04e612e67148e31095201fc313805d0eea03c485d905b216a231c3d28651196211c42b38e2f098a389c715861707a21a5421184d108dd11c6254802d003e11cc23883d1079e121c7138e25082210f422d9294867712a401584c70992130c7138e2f1c52159c1e8916e835b0b1c70d805d01fe385403f862701da00ac0d6833b066218c482b84b90952131c26484c30eea389c7178e2901e2159c6c683d106ea0e6423944b98c62415c19d833101fe38540d682c71c3601fc08181010c4e00ac65f8cbd0f42183c3198e270e063874139865f0ca219847178e290972159c7bc4703835a189c076802d03aa0dd471a8edb02f612cc3d385631c52241c3ab865104c9197e139865f0cc21b7c38192890a5e17123d0c6a9067514c693f8d150a61)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5743a9905f05a2086410f8e1d000e183c044922710de03347148e25057e0b0c718415d802238ac0788e2702b636c407a92b1035e449c712843d07a610ca008ce2b02b636c407a80671c364ac40088e2319ee38740b8860f1db6417c3a98e2d02ba221a0b8c0111c46145c715806f01e2389c0338e1b01ea4ac40ad8db10a5a38b4717815d08a217248f2817b1c52206c26b82bb19f9004600880f11c4e06c494b40119c5601bc0788e2701ea019c70d82a102b636c495882871c3a02240b88e25007611340d7915d15ea1d4c3ad80830022183c82f88430f8e38a49138219097e33dc0668e23057e38c46768391253505c61438e1d011238ac03780f11c4e03d40338e1b0542056c6d892b100b60f4c0b890bb010638a425f8cf7019a388c15f821d0c1e10bc57a843d0ed508760788e27010638a425f8a2a82e30a1c70e80891c5603c471380f5043a05c421a8cf7019a10cc71182bf085d05c610e80f11c4e12fc7148083056a10dc3078170856b056c6d8805b01ea4ac40338e1b054203c471384bf1c5213147178d110f7e38ac2638e310d620b6c1d682871c3a145c15a8cad1c450ad607a80671c360a84958815b1b62016c03780f11c4e12fc71480830eea1edc2628e2f1c56131c718872b1a1a38b2143ce2b00de03c471380f500ce386c150815b1b624ac402d808103aa38d468d90bb0c1e1ee43d2905b035e38941e9821d199a365421a8e291c62032c32986b1030a099434b83ad071e2124711421d82b636c407a80671c3610f40bd41af807611345d2417180de03d40338e1b0542056c6d892b100b60064415879f000e0c7c8cc906a80df03c4713801900de05c40a3406f81e2389c00c806f029a05c629686151c5d03c6715841901ea019c70d815b1b622cec0788e3102e23874044908082e3019c70d815b1b6203d415084ad2562111c412860f167638c420c80f103aa06bc71182c5043a0334043808b1c2a38a41e8912302f619443da881104ca05c4239421d80ce386c04084ad02b636c422380f505424ac402d8019043906be0338e1b03aa0204256815b1b62111c07a82a12562016c00c81af043b202484e87530a2e45ec89341af895a056c6d8844701ea019c70d82a1256200640d782190f5e417c3a991fb224e00240a781470a2e2c2a0d7c0f500ce386c958831f064206ba033c0671c5507c613a82d680cf019c71380f50592056c6d88cb322b238c2033c0f52562056c6d8862b0462019c70c8e2f007212bc0f88e310d620dca0f8c0f502b636c411886991c31055e01d844d10c503d67158e1f02ae03d412082371c32386c0f8875320be4a746d08e1d1c62131c6c441f182b636c401c92bd174907be3218ba0835f0e8c71041579c4e03d412082371c32055c70d416b888e2e920abc15b1b6200e400c8e2b2572315c2239299063e087207ac15b1b62006411b8e1b049609047108e1900720cc40d78e270c2e186430981571c6221b471582752572111c256816b03e22e9471787530eaa411482f87ef0f0a479c0f78e2306060a1c2618e2901060f4490387410a364a643bb86bf063e1fcc07a82d106e90a1e30b8e310572183c65f8cbd0d4a19c42508721050e38720d7ce2b0662056c6d882411c3200e411b8e1b0c1e0ad425484c5097e131c7178e291c620abc16382c31c4a0f4c21b85bb257a020c95c815b1b6200648ae81af257d0b0e2268ea110c60f3c5d2867d0ea61fbc23742b582b636c41208e19007208dc70d81d1049638843078019145636247128e1d089a02041538ba50ea6417c8f382191c460c7c15b814d0a5a0ad41618e2e8663090470c824b1c4208dc70d860f0e3e0c7419882df05c238ac0ab8e27067628ac15a80cd1c4a192c0458ea1093e22bc47381eb11710cee95c815b1b62016c25484c5097e131c7178e291c62020c15783bf1c46343c85391e682af38ac1d6815b1b62090470c803904963884223816b174a38bc3ac878902ae385a198c71f0e36056c6d882411c3200e41258e21046e386c19d80cb095238ac95c82e904ea0a6412983311c4e185c30c8613088e05ac7188ba503e238bc26187530eaa38a482287ef0f0a020c1e8920703de1d0428d83030eee1afc3f980f506eb45cc2b38472866338ac95c84a902b636c426284c71c5e38c471680390d5a0cc21b9c3311c590cee71592b90e3e1c6c0ad8db10482386401c82371c36183c19d8e27145636247128e1d0532113415382e910da2e9415b8e3109624b1219dc71f0e36090411b8e1b0c2e38c44368d8905310cc622885c9140a2e92163c4c5097e38bc7148083058711647128e2d087a056c6d892c10c4107c60e88039174a07c43d1875a856b03340148434843b087401c8a1882c70a9485d415b9c2e058c7138e2b0d1238a40ad8e170356069c43b8e2e82c7385c22e88c31c5e06ac715815ba2960b0c92b82c91c2e4ae400c81631c4e11741278e21076e056c0a788c3039638bc2ed8795095e0ad43b5814d1c5234447ec83c711a50ad670b824f1c420edc0a781cb0f2a495c1648141056a202402e904e856b020446a8e1d19020f1a0adce17257200640a3852d1c5a38bc2ed815b095e226444b904a82c74ab45a68e17076e1a2471481631c4a0f54025808b095a017c16192572572006465e82b5002617344048e310f2a205c26181cb09ae) (ReplayFast.packedGroup 6 0x2c340b68ffd0ba245422a6c73b0fbe0e1c1bf854d1a420cfc4db8b0d02da29fc8ec85cb230e1f222a6c54d160a0dfc4a3814106fe2c1458787df070e26e40b684fd0706297434c839714562b0c5b747df94560e0c1bf8a11070628ac52d46998fbe1f8c41387910ffe220434c85cb22a12cee1bf8643165728ac87149d3a16e3fe44e94b1f9246425c63d4b0b99723042583c73d13d1273e4e78690960b0dfc51590ec95ff403c83c90c895eb2a7c58f4aa9898611f2553c44f088236d2551c0850521275e38f9002925324a494789d7021629e254ac02502612a4e0168023027129fe0b691d91fe21a62539c69f18a1293e1bf8ba094571c7c2ee49ad949e26b40888b308f9b3f8c4d0478f89da334a35ed195170906460c8878f0f1a1f3441d86bd061128664088a15828604c2502c8111fba354a4b4c71f0bad24d634881b923f124b649a892d021a042c53b493592d2249c088893486630cc44c84a0381a602624e9c38d246925b61c3896d169604ea4b6c37f17190a161f6828492cb0cfc6904943846e077c148416182c21dfa156c2ad05523bfa4a0cd3d061524c65538aa892470e3c1cb434d869a0d3c4a149038da21b2436b86dd23d9239e39b87351869234e080814c918705fc2c148b995b61bec57d48b78dda31a2457c11b024a00c226dc1a709b5131e0d384c6884f00ec213489981c2447244bc0d52481221e040926290ef161c90c448589621212172c38105c921be2598f8e90db122495343998b220e62435c4ad128104be1c1812e90cf16548c6486382be48aa42cc0d12471212601a8e7c905714646d1482583124812108c7090421204e2c48ca8902313b482347b98b1e14523dac2ff22c91ebe38b90e888d7056423546eb803e2162108c6eb04211ea617e91348f432edc5e285a1178116f62bc85bc8f3f014c7fd44db81a64a1a0e8c4b50912173c82a919b104106de0e881b71cc507460e88d9f20be1d4c157803f02d6379c42581f1849a3cd20dbc1d11b3e1ebc87f8617052a3d3485387c3055e07a410a81b71eaa125c3cf8f3504a2038c35881f1211506de0e88d9f0f5e43fc30b82951e9a01443d490a70f861eb415784bb07a234ac3d08de71e6a03940718ced09b620ac0db8ed28f5307446cf87af21fe185c03e80830026240c7318f5523ee190421e8f57052a3d343d1c05107aa125c208479f8c2e368482f87530f4200240b5879e8f43185c6d087af21fe20343cfc24d1bcd15661de872085770aec2ac8449088a11046f942bb85761e7c227844b1bf91e7e7b884511be10aee15d8f728f0b3cfc7a74775a2f23e620ccc19920351d6e1c085cc8d831b0454942f585ea35423a5c6bf17b51d0608190748e4b0fdc2864703821245f237ec6fd199d1b063978a948d7f34c441442bb85763e12351c67506fe0b8487e469b8dba0bf40bf91c08d3304440c8469789aa3e5a344c6011ab218ba343c689191e1a1c64a46898cfe1a04645465f9926326c33e8c988beb17c42fa82728cbb301c2a989748c7319a43318637857e1aa231acbad12da2ebc4b08545180118c62ca850c8c5f0bbc18542c1a22e336a114c251058208a2315c3150c4f1b4438642578cda095a310c04107e61ea404b461983d621443e591370c0118560f588510f96146e93c860086c70d8c690435b86b60f221d3c51b074e0e0416283ab06b21732309cba717620fac5f345cd85ce0f222ddc709150d0e9e16283a68a6336bc5d0451b858a235c04383a7249a349c2c690ee89eb054c43a44c782a244ca25cc3730bf63ea40108130896f178437c86be8943023413c8e5287bb0f742194471924611c40868111126111c64b2810b14e502d62ae8831101641143cc8421017a02d40e2443b9f6a1182217c38d072a2d7a213c44f240642648e9442382a6223445b887487c712d462243bf82d612b478e41a1834201340cf43b781f2060a1d7c04d01510ea63768c7a874719bc7d343998d821b2c7d84393805e09ac13882bf0d450dd61f1848286e700b4011813086770cec086810f13390cee4e9810b14e90cc64fe810b152d0c0e2ce8c48858f314c8ba8c6685871b8c78d42bb8ab211346ff42b58be217ac32742878e1e3aac3a5418d85de07ac1bd825920fe06341854285822236ac283423d8cea1832119c385194d087e3378662843b059c650417b88f2279a097c20b025e0c6a0b8c6db0d9a0cf20b1c4af036220220aec497227d056e06f816281e3063c930406f87020f12033c0e11429006635086a9098619a2008c15b1b62385c00881591c590046008806f05ce019c70d80f120be006418f82d11c3a004403782851c3241b44458e2281eb173c2d84067846e01ba00cc01901ea386a00cc019028a03c4421801100de385c71580670a2e033c061815b1b620574713852d1c5a059471781ab1a1a0dac11e83a908d63864711839307222a8a0aec0f1208a004471580670a2e033c0ad8db10032111c2568d17240e10947188e290c1e316470e82a715fe0e8c59540f5803205140ad806f04660592078c7530022385c71580cf02b636c47168451252501be0ad80eb0021019e0ad8db100322cf40a3401182b636c407a80f11c4e38ac00884c5098e38bc71892ab1c5a11442e48b0680230044715806f01e2389c07a80671c360a840ad8db1003205340a3831f029e)) (q (ReplayFast.packedGroup 6 0x474094465b9656196c5a449cb87ce17942ff454b939a152c29f89ca97171cdc5c542dd85360a6416e827292b70fb41f5895a8ab7153c2ad896a8cbb1cb432e4b2187da0fac5904b678e121cb487885391891150e3968543177e14e45da45438a86153c60342f5872a0bd249ac93516cd26ce2c98c4f01f249320cdc9b30b32066a4d9c3812371066e1c0819b136602aa3a0c28d19cd05260a4921b0e812c0e1bf82e122352ab607b81648e4b0bb4556450f9f3e143c098803107ee24fa287c50f0e4a22ba55dc02103e647ba509ca1315752246087893c870b1394448431d9832154c4c442fb85f60512094c38516060c74094914498f7014c0184c758d721812630c73924f9315e0888d3e98ab2e546634c538cee1a62105c6e5041531460b3808d249931360288c4e988b04d4008431585de0c52461c58711852cf68ec8111167a1f42608c3e917e130263998b92980343cc5444b0d8e722c325f3c4f309ed2f4638490f09793164c7f64bc589f215f25dec25902da3ad25dcd0a524222e825dbc2e1039913de10481f700610fee1fd84f693b313242ea40bf817e35c24e6c9d913992ebe2058caa975b379c74b81511da5297e1fb8a5e974f161c3904ba5803e02aa0d0c1a1015649320f2c1e50ccd2e562778589118603e42c14b898dca1b7c38a850e970f011c28945f5857a17d25c2c04d0535101e0b0829887f31654203850f0a1a0fe445744078b2a13c47cf88af080e14525c1cff70a1d2df640884110f1d197632e85390a8e25aa5bdc5b522292da65b4869096f30d6417383c696df1cd47e049418b6e33523dac079024245521abc7b5028d0c5627181111282140a08cc38305ee47ac1ab811906292bf60888fc68b3f1e842cf85a517712bd63988bc895670b8490e90de953f340c8d2469f8d3a1a7c066442f953e2acc54f842f15f92a7e57a838d153e2b2259dcb3b18a12db6049816d1fe5273e08589ce96d70dac1e34b6982da4612105c4ed20c107e67cf850e838f0e0c28981c709e613c410581f896b70bbc6644b5996b22d6c24584891cb52d6e7a4848f1cbd2d667308f53091a3d2a5a6d00724992cae1c38b2a968f03a403d491b9256246a4e9c9d321190cae173832a9687039c056492b82220434495494b87e2252a59ec7fb1ce52cee3b5863a96472c8c2c049d38e6a274a59bccc5235d2cb633b887a965719dc0528298963f05b40498192962b02bc6b7804f04ad2c3e5d9919317a1128e27c920f006111a623486de876b128c1da4b0b8ce63f0a583c3f90c612c1607b814695a34a7c0a34ac3879a0fca519c37d078507361c083c8838f28cc18d40b3839a02cc0e34a7f88863b7a3a5c3ed0bc21d2a539c6dd20e929762c48cc294b712b42104a338dba144a508c387014a19dc14d4a0389c61be42f083ed2085278e2f0841d0bfe33647fa418d909e215c3ed87bd0fa606324e9c737179126ce1b585cc93630df41e449ab8cc619a415f924a92070af448148bb8e5a44823f3c7e7117525de5a890eb0b220b8a3f3c7e7031e06247194185896206124b6c093002109de13b8e4a92cb1cb45f045758aea13048db421b8b9e086a4b0c915122112ee48a8918884b12ec21240998956122c26b8a3b013124fe7cf8512926b139c5b449338e5a1cd45fe44fb8e221b7c27cc4fb09f200c2497cf5d0d623cd2492cb750e663122491c4b10d621372440c37f079121a62f58a730c710a1e143806a908f28cc2304827893231721a0c5eb0681201e6358c3b0b4232120eac1d5054e09821a6c34d172a261c1a58a8a8fff19c42fc82690cc91f8e3b8903106791f7e26191f48f270224842475f80fe211a39fc0391b35086e25580e10436217235fc59f0b3a2efa34cc6e510d1197e39789a28ba30cec4928111126516c6500872f13f915ae623872f18950d463268ba0869b0d341a8892e8a9b00dc06c815100c50206040829f2175128e28b894f179615044ab41b79eba3bd47ab8f51036e3c3224ec6870cbd114e1f890f921ed0ed64a78973177a155c61b4363894640e424e43618a6e3f9c40384528683080c11e42858bc235da0dad1390db232d20b0c38714562c142a68161226228ac582896d02c215343ef837f036a2d0c142834b068205044c042858e3e0a141b0810916150d8662a816d0d221f243e887db0f220e5c1da8ffc850b31540b6811123b21f243e887db0f222c7a0dac73f0a9905862a6873f12da28ac1c3871f070605842a687df04ea06d44f18c09166e19345e082851a7225da142c34b0aa20a143248c4c836b1c7c0b081b51a7226ac5968111026a24fc1a581b91cf219341b08b15239a15446a141b5960e05b40da8363021634e44b0436393a62b441b18961069624d20dac16d0a2e1394088896514fe47640da87c90fa220ec3ed87910ff632742b589231946141425a848d0082280c2d888430ebd15363ef8b3b160a28ac4b6838707060dfc38f854d16f226cc5c78b8902c22dac27281110ba219245c345d18bc219345ad83ed0d7e14122a6c96d06fe0e1c3ef8b3b160a0e0c38f854d170626c45be816116d217445bd86990c9a2d6234cc5e1022215241f686bf0a0d17462a6896d06fe2c143248b828a9b0dfc595873b0e3e0dfc1c183870a9a05845b6454d8fbe0e1c1bf873b0a9a26dc39d81111102208c416883b0f26) (ReplayFast.packedGroup 6 0x28b40ea486192f2119c4ae48478be22cea3a0c8470bb51ca60ee8b168dcf013c3a046a98e6a2d3a2e8c46311a107ee2e881fa8cf327ac4ea853513bd048e0918d7d1ab9194e37c83cc8c573bac5f2440990763e6a1d2c4090c1908be11783a500f50f3620e83cc8c4f301460f841d17650bee17d8b0e8c3734e40658d1689f7088c1128d38885b22dc5fd43df915a39c4008416b807205aa1d2c88b06790e4e2648638871b1cd458641c1871a2a9455c41b983720e4c0e089ea8727251c0dc89b886cf370476c844d14fd048e09183671ab90c665ee8ba908ce2f0a189c3f121b243da187cccd10c2198a103c98f132219fc4ca41bd837a249a102c94d1296254a091c98106ca048c0fad1a90e5e07be39e8b5e824707bc1b28123074a0e0c18c81f5040e0814189830f0d4209c43278d210c360e4c20983d5118a13ec329439386ca048c0f78319040e0c4c69e864f1a42186c1d28247085a275c21c430f8626048c18c830f040a081c0fa81ef06ca0e941c187170e3a1b9c1ef83931742348430d8247085b189c2168d42872723cc1c9840c86270c641038123062607bc69e864f1ace41d218ccd5d06323574690890889f718ac39e872f09f518ae49285372189189e7af8deb08923d8a18cc6270631186e4988a1307221d2c539442d889e11046f6439388261b341c943df9aae0f7c2fb8cb087bf33346ab83df085a18e227dcb77172e2dc43a58b9a88ef00b40a641239a7a467409143cd8bc2186c66c860083ff07fc8668c1a87270e4c23b438d968a2e441c68ae68773030c06286a8871f091c15d4369804600bc0458d8b09f61c3c6a041ff9856430c6134123824607fc3158d5c86a330a433f8c2c86074a0414942fb971e2e9c60b41239a7a47a41b28123024f19245d0412386ca048c0938c850e7a2e5a093c72f1811048e17d8d3d024e0d941d286e703de048c33c86a117423484326870d16421034368836902120d4486288c50e5245c47b284e3060630c21a8c42f13ce0e441f68537118a45c485e8b35071e24d2091c36506a207bc17d8123015e34f40938365074a053c2068d5d1a4218ac38681f5048e08c412086d10d9a0da46588109218a2a843948f631cce3d046f58f5f1e723c4c01a844907720a841e68ca28e53184c1f683f10e512a8621789e70a6e29ce59a872f17450e4673f8ab5071e0e4455041ef86ca07ba093c12714e5048e102812293cf2b2c21742bf8cde279c15f8662974f0fa41f68bf2971f0fac1f68be896c32fbc67346ed8dda30820dcc1bb03722e3a4c0c36506a106f64c081bd128d0c5e39e873317c50bee3e282fb062d194e7b58f2d0ca63dba232c70f08c92c863888ba6959724c45098d710bc217fc14283ed16422b2c1c68b609ae321543fd9113218929ce53983169abb0d945d04d57886a365466680cb03c9350e6f784431ed134f61b28b8c996310e48eb8cb09a7309ac00c48c388f6230a698c4c50bb519ae25f866a9a5b34a467081cc99fb091c2304c118e1e1a8412080b0981b12747ca447788ee279a519d1910afd22de1f88c288ddb1cc4606459d8e6226321d4c6ed075222dc2ce8c4a93631934543429185220a6c33891ec86fb304460a436586fa0d941e4824106ca26c451982df19f928ce1b28a32899b069c84384cc9a3726141f689669a2f364431c4d15805a104a67ec355075533b68ce8a8699cf2f845d484d31795055e7be8f8d02ae3e4265eccbd19d932c63b58cfc97571dac6838cb092e732b457b494f99ce373a1dac94f076915de5d58576929f253c4b94d118b1e3f4a687c2e1079134363978c029a07374c2208dd099fb341c3354cfb9e323c5c21f8f1e99db3d447ef8de699cf3c1c2238f0a803300643324cc99bee40b470042bf857e09aa662c0d32095330e7748e5104f63bfa35fc6bf1bb1328e06d82db2256018a3d0ce4f20091afe78b84431e31167e2cf87a10d7e2f325eac73b17992eae5ea8ca28e531cbc5d543c181b2072a114c22907811b0e3a686c3087e1ca2636c72f17fd30de6238c650b4a326a3c2c78518da3ebc6f24973986e155c29e8972986f26042a28c36997f3d647a986531e5132f665e8de5088a378265ec4491fad1a66339869899771cec61c4cb38e762b9a181c67f0cfa310a163c303058d30d661a8731189132b63978afa99531cbc5644ca78dea427a651d0cf17c5322e75585da899f133c5fd42c7986a31e42d282c6860745d418182c699031cbc5e64c6d9e7610fc6ef4c3d81960eaa495c49d12552f7e1f6916d17b515de2bb8bde86c313441f4836095c332ac8478d8083f707ec6e34757a32e176a0fdcab7080a16543398e59094e013c49f81fb014e03143ab8fe88be733c42f9914295a72b8456942998112021414c4b7382c2497a29ccc190a7230f249acb73126917462028a5c879b1cbc5af411f8256047c65543bf879a0efa19dc5d10676259a495c6a11eb9246e495891b132d248e071892291731bbc45c49058b0e241207ac4af01e91dee070877a82ab03840aa48bb917631b25a4c3431aad1ebe38a87ae91a70cd4469486789e2219a425c2a11095274625589d0837f01740df469b85fe1a6a1dfc447077d128616484a0939b037c8a340678356019a07ac1ab01e925ee81e923e855f0abc756477b895a25ea0aac1ab24c904a60aa877a823b))) (q (q (ReplayFast.packedGroup 6 0x268a329c9cf0246194c8528a9f143e07ac5868bdf2341194e6168c1f18522ecc340865285f705046d790f123d20bea1efc59113210bee3828227027a17f43228daf1606048c17d919d02fe0f7c492887703fa1a748528a9f215a2c5c93791708d3b17c434e863b108e131484449258656452412883a112490f7e2fe82fb081a07a46a3910f07be2a7c5ef89de831b07ac0c64653983e29dc51286531809287e50f8a290e9628da58bc4e30a6e358a587c5e10d112c365f28bdf18952c1e3a58c389443133c5c6465383d6194a379ca2103d629a22d0c5490de610742d08fe495bf337456f84cf86ba2a1a1d1cb6118ee133c5f043039a3a0c0a0bdccaf074605ec8b387928c5718ac6494afd97d610745fb4adf9b5e438a565c66f195e11e41c9489d8e5a22724e7c123118a048c19f8d01159616ec66e85dd0e3e16441e48349047e273c0b24315a1e227fc624831516a92b2e8ce85ba957349cc56148bf92521cbc19d4271814209c244ec89d069e22fa551cbed05a501c60448aa280b302841008071080604ac02c4a5f94be472a55ac29303be09421c9c3930cc5128e2c68d7f09452a961708a1895431b2c8634a198702446a381c6910e060e5a4a0c70914322a1a3b6c76d207e067a108c941042128668ce85398b7647a429c485d8fde217229cc1230a7123ce1f688f28a7314e4499418d831a228229cc72d0a7228168548345237d14e639690a90a7216ea392c2ef0e4914e666e834903d21c2429c49cf955a351a1c4c16107111d5e3ab82dc92b70fc4282492580e603321a4cd01063b16ec492806d0692050418e833f19ba273c4ad8b6e939f0d544d1c0790e832ab40b289a1152619143a0495b8692249466e895b13462c0c4e749a396062d0c4d149cf80da10343968735126640144ff8613139d27ae51583c2939f07ac0498e4c93472d444f5495b86920d54854492586920d5418e88c5a1520d3c929420592b608122a3cb39199a2dea18ec34906aa01b42a38cdd0639151e1a4854716060d5466e8709118a42922a3c92506920d5450290a90e5a1cd44c98c490a8e46ec5aa8993139e27fa492c34906b20d5409a872d1252249474b431d8e5a0c724aec36b00f23aba1a4ccdd024625740368a1912ba25e41a2834916061cd456a8acd1346281c1f88a7f822207ac516d0fb1e8d286639a8c0092bb01b45b7834912f22c0c462c7350e5a30ac5fe89ff14860fc457e434982460d240368925024623144ae43498e5a0d22434c66d10d122e628b88b8942713c458349ab8e1e26aa4ebc5870bb927460708fb891870f3c4e844a39186128a434c0cb10d1250e118894292bb1cb44ae8c1893ab153c4eb4539a1e20c041f8860710ae1f4c29c49419a4e250406648c58e121cd437888c4935b1b9438786711a2114e688189ad06190c764f88a8d1832275c18e81410a7126ce6ac8f46933f0fc43034969a50a10824aec9f113ae2a32108c2110341249e2a790f081d701d407548c3810e022c2c047a18e6a0cea3c1ce551789026606b80988eaf0134493461b82820cba2adc4e7163114860ff854f0aed01b60368d00823f1b6408f925889f71cd45b3406d8c9601b21fec40b07fa2b82036c5bb19ba01b42ad806d12ba05042a1406d8e1201b454342718b2e04ac0d2406d99ba01b2108d007174a09c2036c6410e12148427d806d12ba0b9c16f8a871a4e033410885b919a906862c983810341084610887090e5a1cd45dc90ad21e22a7c4998c9118922d541f487828a431904290435b8e5a1c241ad452192a62574290812324a61c2439a8bb921e20cec1a789d48a4301b44ae824d0e1245540a081090e5a1cd48788a9f1922148462445ef846e05c21adc735214a43c44eb89fe80db254c036432f9432354a036c06d0b750c9e1ac825080db25740368359039909c62c989b3169901b64ae806d0e3a4102036c32709f6257430686db0d9a17bc036837f0526077c8ea899e80db0c9c197806d04e21d5c056427189f618342f7827080db2574193860d06b2050c48a8cab00da0114461406d864e18344ae86db0d9a048c0a0813502862454655835900b201b411d833d074203342dc896907910cbe19384fb0c1a161c5a59216864f257409186e31fc6186c1c08593039a01bc1ad9169064e0cbc6199009189a2b7a30dc95d0c3613ec6b7914f04e309c43d049eb86b2230e919825089f716ec66e895d09f62206170861b86b2220227dc66d0e1e1b8c5e485eb04ae4a0c4ae864b0c82453c1ac84fb0c3634e446182df009609424aec709150e46744ae49e785c202c2280cc670a0230aa4ebc11113ab1adc869870a937303a414d49918b8a175a4c0c67505352576325895c92f3048c854495d92ba254c3848bd10a9e2a7a4aec95302461cd43968c2b17fa27fc57c8a9917c60fa4176834518ad254e384894b99ba2a1a1a4c70920ba0d224a3c4790746162c31c84c91645230e7f1914f081e13e4461442f94e610bc20e8a12926b11e41d183b906c50cb638386df065a01aa493c303075e030c13949258e5a49442a989248ab71cb42ad8bb50aa62562492c735185523ce2a78500918b1cd439690f1118a154c4c948c58e6a30ac59b893288d31c3c23448b787b21ca2290c41d0a41222e44586de915b009c01485fa9117079c7cf40af815e007c0bf41d585a2) (ReplayFast.packedGroup 6 0xd6406981f194560f22081c3590442034c4d1822703e20e8438290b30ee60d741c182e7050602bc0a38b050206467483a8c8b1e463d741ad8bad040d0fee92785b087070d644d190b3044e0944109801f028d08861ae864e83e3034c1ac89ea831b09440a3802b003e084a069c35d076a0d641d680af063e0e0c6cc8e63031a0e8476980d30c9e183c11390b31e1a07c413a82e11e6a0a8455141f186b20eb4057831f04d63cac11090a70f86225c0f8418d876a0634327438386ba0ed432780af06b235d4382818d07063cac2fa8ad087070d6405782271e1a379c18f82d120be1d4c769854d160a3a5a0c6c359015e089c78690b30c1e0eb418f8f45078e2c2491682e123ba1eac75c8aab1e5504e619d89290d0211c2063c07b20662e1a057c1230e020e0c0578641031902be057818d25060fec693835d19ba2454012801d0272032406386ab010a021c45e891911da1a1c73688aa831b0fec58180af1a4e0d7400e8027031a23fc10991e906390fee8b5835d11750e0e0918383015e0fec324889a87070e0c32083fa8707048c057808707f6022435186490926133c09d8d272506227404480870705124e057844d8182031c0648d8287f702bc0c6890111f902be09180ae87071274350900b0b6223d48568bbd233d08361c1820d15390de61c5806a833b1b8c0ce434186823e1a1a6c7a112590d066648447089a3dd218ac3731b2d084624982030c9619d41088141156508463518223044a09cc371870f0bd60d0485883fa815f08440578b030a61084618a864b062a19340c68210862b133c057833f062a19241bc859306990de6057831506f2192419f8ba1092719d41bf82e10d46308c64f85cd157631741a091d486f3133c18a8649067e02bc2c8834d869a2e821a9c4c10bb10d3633a82030dc61a8c55990271fa50c5618a818d0df20d3218ac18d06ba08461a9821082fb080c03686750c821a8c6118ab31196028411182250b1a13e4519827302fa17ac1bc80308423124c64140af8422340405742118a8e05042d2864b0b4a288419f8315039a1d6c16f821106560e04371819d19aa130411b824d0e850c5651080af0b4a33742d3854300da07a466e870917721cb439a83148b4f47a451045a5831a2dbc0574547918a02ba249ca89069e26121b0c95f019907f62f5863b04ad02be3808a21067e07f41b0864b233a3484320861b028224b409a91e90b62151c2d28011162a02bc24e86a1233e124c73a45a5a016024c281cc6d17f5124e0b688f486c307f419f8d210a0507f60fe864b03fa1934510818d067e320c1b0919d00f233743a043618c9a06341a9c72f13bd07f651083ad063e07f40a78daf06a61f6484186270dc6190466e83610c720f7e387866d17910d866d78cdd0c820f7c1b08be11482311c54b89fd1936323c5fd8c2916a61bd420e83e90a6e455c1778fe522b620a42d285a70bce17a43f6847309250d863978be5189630b45ff862b06c10f7e6d783df0c73127431c849d1536312c6498c2d16ae3264315907309c60bbc2f387d68c7331043978a41188e2a5c6478c9518522d4c2f3825909c60bbc697877687bf19cc2c885eb06c624d41ef462783fa36bc281c18d24d907f651087e10c9219044f8919d026a3c8c496840917563a7c315862703fa2c54008900b153e16c40498afc881312743508ea683fb19cc2c885eb06c624d431c81fd08c6140c3978823188e319461b840893e3337451047e1831a0d745458c830e5e1f82198d0eb0661277e3f08a8c9177063445d4995942606d45f391388fc326241a78c86823f2ebc08f469f8c12047a335c72f13b906762cc819c8c77453c69c43b393e22a340888c1886f319c423d839309450cc69348164850717c434f80cd0cd618ea0c6c701099e0cfc09189cf0df206340e68d2913460b241c583810b26429480588f503d60bbc198862f0212313c0cf808d02ce0a0c3f0837886631f3c3e483b30fb60a0c6288396831b1c0419f89a303190bee0b6839685d731b4216418d8df20bec09189cf05d64294198818c91eb23d45ab418da14a402c0f590ad0bc6063434488f58e5e2d4a175c6f905f6048c4e790a505d60cc6198872f132a042c50042eb82460bec26786f9214a273c80582eb21e223d432281eb153e0fb451648f58246273c47a42eb8246429480581eb0e1e277c38285f124d60bac18587cf0fd21c3c38285f124d61b742c7912f0c0d277e09188f5a14a402c0f589df0e5e2d4c64785e111e9277e5ab8b0f1925268e1bf8d0e899f133c380497da202336a492c72f197516762ce897c92231c741e148fb8e3a0f2247aca97234e1a2243bc87714bd232e2df83a907460ed47c848778256100c92c44318d3e10c2423c123065d06365228c9914022a6c0c68b5688eb1a8460643638cde031423a8362865f467419743cd83d60f323f3c97512b225ac3a5898c86af1b641ab477587da1682380cba10df31c0485c469d8df235ec66c909e8ca70fac3ba828485f70bec0458085004a007401380870246273c2fe86530d3a36bc6938b03117a232c45588b304261f9c177810902722e54344830b248a23d435c87c90b3605b48af469d8ca61a743808cce8d3b273c17d891105f6273c47d465385f6273c6d78d3a85f7050419f89cf15be288429882fb160636bc0918653233a)) (q (ReplayFast.packedGroup 6 0x14b40ba8f4e80d3053c1b58027000e449c3ac8789075a061c00280b30386069c0d487550e921d4c82282e105be02bc6b4818d0656145c29684c9046e01a4903817507563d9a0bac061030e33e42e98e6b23163af2034c9b500d20abc4388f8a80d33e042e98f82800b053c1b58027000e0b840028ecf015e35a40c6832b0a5a132476e8ee5046e0abc7634005829e0dac0138007224e1d543a48753208a061c0348cf9000a05d4264832b010a35a40578e3e82eb0dac1708e491daa0214057832b031a131428b92071dc100160c3814f06d6009c00391270eaa1d240348cf90ea6417c002806105c20b9c0cd81e5015e07d40c6852d08c205d46898d1f0936126412082370ab23afc76291e71dad07967668e3f098a0214195419b829e449c3a9904506d60b8415792070a2e063405782371d8506360a68909003e066a034c14f06d6009c00391270ea6411476880af1ad20cac26284c91dbe3b9c1e8818c800f036406880dd1dc63914042832b098a132476f8ee707a2063487f875d00d2001c01c88371d8208ac764418da58608dc76441759c860abc11b8e3c81931a2c237402781161304195401982461c3c01380c901a6006419585b90bb50066091870f004e0324069817507420d640e68847031a17ac336864b0c82084400c91e91a0a07f20c6c3591346048c38780270192034c383817507420794066818d0be2089c218418d86b205d41d080270192048c38780d3039a211c0f28213019a348409a834d0c9e08943b8818d04a108962dc85d508521c6c86a8018842703342dc87071a423414109864f0baa10a467e85911ae60f5c7d64213844e0a0a0f2c35914561732064cd27003a048c0138025026202140438359015e2af4454402782ea0e841ac81231b5e2c0c1128027003a022c693928304260cf406481e50cde0d2494540c9a506032404580850052007404480af1f6e26a4322866f08220d245ac88e8867b0324045808911f626a40f2422586b207c40ba832b044a2c0c1d0833d03ca13242ed433d8e361772112c35903e20cac26085da82eb0d6464f8175044a0f0c8a4871d0e3e0b7c19e832b13b20d4c0f2433d8112022c2f78668844b048c387844d01a505d61ac8141044a05d45bc83c3078e1c7c16f835301990896091802706b2327c941801d042600946908d29015e211c44781311aca3a041a488b282eb1c1c1ac8c9f02ea1b7436486db122226aa0bac3590e0e2de419e8225046e05d41b041f5953e07d42d8831706ca46aa2d8c33f0b6234842a545b18c860c5c39d85b1062e337464045b1862e16c418b81f50bb217a417686fb09c61cbc1b28bd912b219245818bd30de6335a2f4c0af195117660578343195116c63978bb4862f2f8c18b89648b4f09642d2d0db0d210c5e5f18af50c922f3c5f1831716ba0d946be8a65158e0bb437b85a51a6e333c37e854b0d9e2f5c5818a1d03d6335c66d84e310ae2ec43e9911f20e916968ce89bf062e2d741b28a651afa2b1c17685a712aa16945a487c90faa35448e1854a8b4f2f8c6be8ac7072a2c6a2d2c0af06862b1a0ddc10b037625222a6c2590cb21a422a5cbbf0e5e2eea2a3c54b0cf1150e39889388a630a847ff450f81ee0f643cf43dd886a18a47e7852507b913e60ec81230425133e3378946896f23444348d04892704440b6862f107e32721dec1eb077910e60f589ba8793138c25b417d8dc605f21dec12314950a562478fbd05290ed63128d06870712ac244882086af1904605431d8076019493880d91d910b4e271831284432f3c3978bd2840f007c68a417d8ce63e8a0bdc9670a6e25c20b8c439086e031495d40e392b2263420e897481a702e43258359015e038c0be80d3233a05ea069c17d0172038c06986e30442081c2c7806d02e210146cc8b0a840f182c66941718dc60d64128806d0ce632d42ac817082fb45ac05c417b826a133a071c35901721b8c11080e3015e19240be8f23233a04d44968e9681c719241ac80af076a19040718357125617ac0bd417d817233740be40d3960a034a0bec64906b202bc1da899501c70e8c7ab40d38172192c05c864906b202bc0698f231d2e038c67687a081c719247918227044a088c1ac80af125a467449585eb0cda34e40be82e104062842069c0b919ba19241ac80af076a26546638357046201b205cc207070613e40698383079202e412683590c9a02bc0e684cf06b20eb4057831f125a3a147458e950542038c0c6827505a61f0c8538fff048e3a020c6c359015e3a2c74290eb00220a84057831f048e3a044258ffe8173081c8ce80d3040e0e0c1e480b9031a0cac25483bd05c20e841ac85c70c9a10f405784930f4236cc74a82411d020c74243873e892712a421e80af125a338c7428db31d2a39e411080af19c648b419c81470dd639bc9258e8100fe069c7448039054e4aa20c6c38306b202bc0e688bf09260e0c1ac80d30c9a073445f80af1d2a3a5c74586b3238902e61ac864d075a34a4916818d0a1e0d34057831f1d0a3a3c73780b91d11143e1ac8c9f216647720c6c359193e06321e4c3c9040d13e68ce8134879327cc1e444cf8f42124e32e8e96879308dc1ac81750bb90e0e10380d3233a2c142c790750f7213cc20190b30a1d0d5e2df83a91eb508863678356840f26c4069410386b2327a069c103049a) (q (ReplayFast.packedGroup 6 0x3bfc04081e5216a06ba10eca710fbe3164311836883cb3b0c0728dcf0382002413641af83823c2c0738f0112463c440728dcf101a004e30783b880073b0c0728dcf00be3c2c25781c1019e206c40b90b5035e019c001875f0026053c75884210a2e48b20d7c0e71e020314152829f1e223bfc33081af08fe00bc0d641af81ca373c0d78f0a80ef3c2c787821d00ee3c241ed81e51ca203940738dcf1e020a9414f80991e223bfc40d87df20b606be24b81ae83cb0a0c3b1876920b61eb404c8f0101d207946e742839e1e087403b8f0907b603041418dcf01d23c0476182a5053e3c4477f87df0cc2121c7f0900f202e162c7748e8524b6076463d428380ee3c2405d8f0b095e07040678d331a6a3b0c0f287530eb21d7442187890f5a135c26e84871f6a158c2d685af0a2e1a149138f110c663c342bd920303163ac20f2cec3006a070413640779e1612bc0e080771036206482d90830e92079478080e701d239447618dcf006a09b68e98f0c83cb07047858d331a6a0a9414f8f111dfe09b4728848b201e3ba40ec83391e0a015c4248dcf050607947614339a0aa22c42b18567030e071a141c0c501820f4c22d8031086a3f4431691d084db03946e78f111e16090c0d7c1af1e0901de0e08f0b019e135c24584891ca23c140738f01054a01da10ecf0f001a394407280e71e0202646e78ec31e16070406782130007016c40d881720b6019c0018064813307047858923043900360068ec280ef090c788400d80fa3c2c78784af0382030c141851706721fbc033805b000200346e780e91e0201dc784848b013211bc13a827d04f21944774826d1dfd01de02d8dcf00ee1daa19cc1c11e16033c3a9881709ae123c2458f051e121dac786845b1b9e00d482642839e1e06ac03e8f0b095e070406783391012460440b856309ae121c24582828673070402d8dcf00ee176c47141c19e1603146998d35087a3c3422584451e0a3c1c1e98433064207042948fce86433c2c16fcf0d088a3c1c2258f05087a2c92157ce8504df03e478441c19e163c342258f0508a2373c02584451e0e0f4c060908f1d86174c07485db04de0f1c0e08f0285073ed4784426f8186030484783aa847b198448183e10c3e364a11ac3d50fbe11fc2088eff0ca2182c6778ee8845713e477f4227889e1124782822584863c1a07cc18703163ac407c9022843b3c4431283b88427056478641fd960a3a120f2d0171d09071e0c08eb0836f3b0c6e781510f8a3a120ccc4790cde2b2c1c986c70b02066423241a38776440a0c6c1a304a6087209fc91b129a26f40858a60824f192c101818d0c82048c0ae86750dc619240db85eb038e049c1bf8c230e4205f434c82990146162c65581fd027e0792108c5370a3907f61d490910b7e11d20f2c135125a155420441c782ba071c0b0817d22d5071e10181b50c82192c0db85ed086e18242f5864902ba19d437181c70d422e841bf872102fa162c84885bf1f263dfc7c48f95087e167a0e3c1c7184634020e3c641036e17ac32585770bda10dc30482bb1b322c0c68041b78c92080c0ae86750dc608f40db8a4f0e42126414d41c388a2366a0dbc2e1024d05760c686750daa1c3c36586d30dae1c4438b864104061a8403481b700d62c9c0ae84a905360b744a1824d0496073c308903b09be1d34265868d01ae0c8445341b793ce2afa0cdc4cd0ac9063637180a50f5e38ea096c597025a071a0bac6e307bd041e12985d10add02f6647872f192501a6371860d0e261b7a014c2570c821a82013c519088220ac400879b0abd001e2bc9214800b0934002843d000e131405e80291ad20504219400786d6001465e9153015e3382002c02706d60b9c002800700d202bc0fa8d6900f202f46e28dc307a2041c6e48241046e36ec8fb8dbc80d3001c002836b049a36fa003c00506d601a4003824d1bc2131405e8087010a349c926858d0b8102ce83883a6800f01a4002836b05ce041c003824d1bd2185c11b8dce800f0b9c1b58007020e10640348005029e061c1d6923b1002200c3c49037016605d42e98de70ba608d411f81b682eb37947ac8235047e3c2c6d08ef2820f34a446b8085074d01a61b580af03ea01e40348007020e1e6485a92070a2e41da083c10703ea02bc002814f030e0eb405990350ba6069c6b48079004e0dac17382df20ee36e4776902a820f001c03483d103ea01e400281070992383c12082371b9a47dc6eb4107815e35a41954069815e35a40fa8079017a00146fe81f500f202bc6b48005029e061c17083ad0656131403480b30ba637fa034c4c500f21ed4057814f02461e64405818d0a2e46746ff85d30abe192c4a08ad3068a2a02003c005004e001c03480af03ea35a403c8dfb017b13141954069804e01a2003c005004e01a40028027029e061c1d681f500f219147028e0719be174c70480b3000e1e62034c36b049a378a003ce0b046e3752002c02706d6053c0c383ad000e449c3ac8789000a02cc03480bd1ea6174c7aa40bd80d2053c1b58027000e449c3ac8789075a061c00280b30b8e070c05e81a703521d543a487530fde417c82282e105be041c1e8923b240e183c28b85bf19be158c43784730ca209bc65f84d313620c5a083c5c706d605d40c6831f0b8613147a18eb71ada0cdc19c810712f63c1c1688f2682eb) (ReplayFast.packedGroup 6 0x121478880b31e060ec40e485d31e19086e0c380c91e0a000c03b8ec303fa07047858dcf01d600ec50781e5a3e239440738f0107620792064c0c91e1905667808ec31e060f1c4d740c982b2373c0728e5100063b0c064818703b7062c59f8eb0819303ac0ac8dcf01ca394400180771d8607f4785888d0f3a1eb406481db07a60f547838f0909161dea064cf0b01d63b0c001807703fa174c0ac8dcf01ca39440748f0101921e5a0fec1a903cb234c78141db81ca394400186d10dba03046998d35007e00f47748e8501f6478a076c18f01d905660308077000604040a38165000601dc080814d05ee0bf44698f031d86361c7868159030e268462a919682b306a44648f0a81d701dc00186db0da234cc69a814f15a1032600180c304ea09f413c8ee91dfe076c135407f8ac641547844077819201dc2968f0680ef01fc78280e51ca20104785848f0a2e21ac3fe90830e9201da064c51700fe3c147858dcf0a5a3c1c01d83be80ff3c2c03f84b1095a0894788407f80fe000c19a901280ff3b0c78180c91b9e03a402583c71e1a03246e780e91e020ec415181a900fe394403e85170006070478580c10ba603ac0a781531d0a14b43e28f07211e017c1e5896881d701f466288cd01d6224a064c1a900fe39440e08f0b006a3c342e9815923a61d643c484db09023ac404cc187169501fe78580e501ce373c7808ec3076206a42358f0c8007070478580cf00063c340648dcf00fe39440738f011d86174c0ac80991e0a079410e81fd0436474c7818759076206a491e421d9a6634d425884ad09563c447838f090a4a14ac24b8d848437079403f8e5101323c140288f0d0192373c76181591e16174c0738f01000607040678d331a6a07f48e9899b0eba1ac43d68f1109ae23c42438d190c3d07f60f280991e0a03246e78003018234cc69a803700723a14774852f0a4e143a0f2c003018a465c4eb85c281333c340648dcf00fe394476181591e16174c0738f0100060704009831d0eba1eb404c41d989563c2203fcec30192373c01a8f0d0006070478585d323a605643aa87590eba1d243c487ad09b63ac40ec8f0503ca121c245807e83cb070478580cf202e025c26b8e85095609ba0ecc0c91b9e3c3401a81c123a61d743d687550e923c2c2e98003091e22c41c19017055d03b607c8e8481933c3400181c11e16033c0728e511d86174c0768f05091e03240c3818f03163a1475880f9076e3c242b184ab10ba4152064c0e51ca23c2c0768f05091e032478380e91e02000c0e088b10ed21eb42428f1108ba05de29683b481db03247838003018a34cc69a83d308b60f72064c0e51ca201f476180e91e023c340018f0b019e030469980c91e0a012c0ec848709163c241ea85752446491c00385631d62062c0d381e5104a05dc74280ed08d214bc0af814683cb12b402f85d30f16415c12f87ad0e8e1e5444c82cd0391076678584ad1d8603947288f0d000607043bd881b103242d48418749202e3a1403b80090842145c0d6c15f160901de0728e511d86405c74280cf012e01dc0c3818b0ac6056e1db8eb081933b0c0728e5103823c2c067848f00821dec40d88190fea1d2456191ff012e13f4742818720c90206758807fa4923c2203bc0cf202e025c43782ae80273b0c0738f0101ca373c7858f07095a017c0e080cf018a030c01d8c2f00ca183c3a9875d20b61fbc3d680130d623c4447886a51e0619440d4833310da3bfc3308f0880273c2c822886b0a2e3b0c0738f01095a017c0e080cf1a6634d426c84dd1e12171c2de8eb100fe069c4e6815b01023c0c788823d1dfd000e7858f0f0006172478640039e1e01dc78380031ca23b0c009807d00be3c2c25781c1019e03140d581ad00ce42ec83388170192241c26b8dcf090e122c24780e91e123c14780804b08be08d20d6c0131e1612bc0f28dcf01d23c0414f8eff03fa20648418749035a3c241e8848b07c611b492e8eb0835b3c2c10d900f1dd207640d6421b890e123c3ef83d51e0907f60e08f0b019e031469984d7090e122c10e8f0883cb06ac78584af0382033c06280c91036211426b84dd090e122c2478f091e0a36442b182d4819300d40e0905b04d9004e02f8f0b095e07040678f1100263c040748ec31b9e079478483d10916135c10d881b10320a0c84180c883cb3c440098f0101d2373c761805f03823c2c0f2828b102a206c40b905b0506210c42c869303fa03d2145c0131e023b0c0d580e91b9e3c2c25781c1019e03143418685052a3c14141881b108a135c2d784870ac63642141c1c1216a416c212885903fb145c0a7815103f907966e780351d8601f478581c100ce1d4c136401380fa017c78581c1054a1ac44e88ec2800701dc783805f1e1e070478580e71e023b0c0018f090106004c78882a50d622742009cf0901ca373c7858f0f038207940098f0483cb12bc01d91b280273c241e88ec30356039c780805f1e1612bc0e080cf00263bfc04090b5084205ae28c8f0c8027014478480e51b9e3c2c009816b035f0a2c30584f882d7373c0b58ee880273c2c3a99045002634aa001cec30356039c780805f1e1612bc0e080cf00061d4c3ae905b208a1eb404081af09ae248c77f83cb090e1f7c78840039d8606ac0738f0100be3c2c25781c1019e0314699800309ae248c2438f11043a))))) (q (q (q (ReplayFast.packedGroup 6 0x394201ac0e1002600d442c87550eb21d243c4809719f2136c2438080813b061c6e78f0d1e16065c75881a7119101f67868f0b008201f40c380031b9e3b0c0d588c880fb01dc782804100f901de7868f0b0082004c03b8f0f0b9212bc76180031b9e49c4213875d030e1eb401c882080ef0f9400480410006118426289c6800703dc023815f000500e60008487091e009e1d78e50801300247828f0d004e00e46e7844f13a500e602080271e1a057c2aa402780123c140138d211e1606b42df85630026373c93887530fde41548a08f08804f3c3c69087091e1a3b0c0048f050026172c0138f070ed63c2401c8dcf089e167c2b181d11e1500e6020815f0c69002602080091e1a42440d68dad20ed002628b80391e0e3c3404e8dcf00ee121c7858ec3095a11243bd881b216a416c210800923a501de01c8f0708920104009800118be0f547848077240e39444008c5d032e1e2476181871d62069c4468f0a813b015400090488073010401c807d81ee048c4d04039808201541e9840f10a61664946803900820154429860900aa214c1e9840f0ce634cc69a91d10c52090c21b830f1e221bfc7868521093900e6020805510a60f4c08e840f026e057c03e82431dd23c341e984871b9e00e43208357199a3c3c785920b0b92070a03ec3d309ed01060208f0d1e16000403e844b08a23c146e785090a16057c063407d9e1a3c2c020807d1e0e030478785c900262544090815f0166373c04e876a81832c946688fd481673c24787881317820604904409d9e1a3c2c228807d1e0e13f400985170a5a3c3c2e4855d1062202c76188430f3206ac07a8733078101f67868f0b013601f428b8f0d1e16111402084fd002625442ae815f0f3636a46e7407d9e1a3c2c22280411a6634d42a58519160a3c3c092811b0242242476185d311ca16fc668858909de1a6c2f98bc70b862f342648f110d020c5a020cf0d1e16010403e8f0519a202740d68460813b004c22e8dcf24e21d743d6809b07063c249138fb50c4a121c78884b1104101f6020843d1e1a3c2c27e800107fe14241fb845f08b2373c783807d1ca20ebc6528b0480fb004c42c87590eba1e243d6807d0a323c3c76185d309b61dec758848b000e3c2203ec01310b202743ac4041887a3c3478584fd0026000428b84ed00fa3c1c0208ca522ee40cc059404180fa3c1c4d38517087a3c3478584fd002600041d78e5100823c1422f80b39b9e36a404ec79b0aba026e2e98ec2808321ac020848f157101f64d3843d1e1613f4009800108ba11646e78f0519a245dc01d92711f6a0ebc3aa8f0916b21e1c03e407f893e0b8c875407d879e0fca03bc44910ca2162009c0131d8501d609a813101fa143201fcdcf08a23c32019c48f0c41004e0098e8502a63c32009c14f0426373c000903301ee053c1098dcf008e048c098922922ee2c12006c48b09ad000e09181368003000c76180011ca203946e78033030e00340a78151036e3a1417b804d1fb900360008e5101ca373c02d80e71e02004c7878ec303563c2c2e7800d095e000c0e080cf22521d4c3ac875d0f121eb467a81cb102a3ac4166875e8067000472880e71e0203946e780131e1e3b0c0d58f0b095e0704067803f0f321e2482d88871dfe01d418e925500ca3c147748033035d01d600180011ca203946e780e71e023c2c0098f0f095e3b0c0d5803f0f12221c77f81e30202030c0a78151036e3a1417b804d04d60274098403f800239440738f0101ca004c7878ec303563c2c2e78003019e05540e283b1029e3c0c19a81b68003004c7878ec31e16173c25781c1019e01f403a84d71032205c40e87490f1201dc0aa8097000200fc01a80671dd2373c11f8f010596026a03bc0771d0a3b0c00681870316056a03acf0b091e01d478240779e16004c7878ec30b9e12bc0e080cf007a063c03b8f0500ea462404b4075801a3c2c062848709163644784400d8ac6003403a8eb100fe39440c58ec280ff004c00186dd0ac601d42bf858b0e3e1c6c83185851d6200340c380c11d86062474280fb009a49a47548311228a0be423d875680eb00340c38b3f000500367618f0b00263c3c2578003019e173c00680751e0501de2479189116100360098f0f1e1601dc728800d02aa0ec478080e91b9e480c786400d80263c3c0d58f0b0b9e01f425781c1019e1e543ce88430f5a16bc26b872b09163c443538f090cc20ab4006880900be3c1a03bcf0b00263c3c2578003019e03940738dcf1e023b0c02d85cf00ea3c0c1e383b1054605543ca81630bb6235203ac1010356234c19a8517028a16b40a787b70f3a0712009c00303823c2c03b8ec303fa032478280751b9e03ac18e803b0eaa1d2400988b103c9004e03b919701da3944761807f1d620624742804d000603ec0648f0500ea03ac00981c11b9e0c743a987ef01663c2c060856320aa3c241ed914519a23aa203fc0c91e0a070403a80eb1b9e0c743a987ef0166000c78581050306408c03f40ed81923c140e0807501d6373c18e87530fde02cc76180031e16062c0768eb11e1204140c1856320a901d60598ec30006039472881db000601dc46980e90166000c03b86db0da207046998d3502b201d456840b381923c1400180771d8607f40e08f0b019e061c10d80e901ca3c04728848f11621d943b487890f5a) (ReplayFast.packedGroup 6 0x3b0c0018e851e1a003c75880ef034e108c7854035808239440008d331a3e15c49118c5d070e473a007c00f0f763c3a019c7f510361dea007cf0b0082394478684630026172401980991d8606ac02b80e1038a1e743d680ff001e3c1424b80b3102a00f40458001019a018c23f400f81c2172400981ab038a1e743d687990efa1e54045846300063a14000844b09ea2054005800f007a00d403340339b9e037401940659b9e00cc06c8ec280c7194414e8045211600c413a8267039e1ffc77f82612392026a02bc5cb00063a1400983cb07aa0f6c7828f0709fe110428c80b480833b0c003c0031d0a063c003403f849a3c02019cf0d1e12022c0018e851b9e00dc02d801300023c2c22885c9095e01944cd87530eb21d7482288050f361eb426b8487007a00cc78284ff10561574783851721ea3ed49138651198e183c3128f11019a0a7491085a9001223ac404403d9e12130c3568f1080673c3478585c91b9e1144257801300063a1401b80650eba1eb426b84870ea61d643cd808b00b600046c88563198e033414e875f1d6203fc019840d229e031c9068f0700da14642af40339b9e3c34785845100063a14009803700ca1d4c42185c9095e266c22c8f070a321cbc2d540178b1e1032003c03d1e02005c6e78033000e015c009860b007e203c13a8279045500f61208006802f091c003c0171dd2000c742800701de3ac40438f0b01ae00f40098001049a3c0413e82551e1a3b0c3b385d30f2e03c43e380bb03563c0c16b8f0f11ae03aa00bc0171b9e004c04a4017819e373c0018e85000e005c0198f0b01ae00f404680130002330c6c480630ea61d54822874919f23c2406884bf09823c1c787816b14b5001e0198f0b00063a1401e808d0026000478680e707aa02cc0038dcf0082216440784870eaa09d445a8115022613f418080e91e0e12b40768ee9019e330c0f587df05663c4417480f5081a193407c87370d5a266a07cd155130d03d603686490c9605944ab40ed8c1605ba074c0031d0a00f40098f0b00663c3407380b3000e373c42c8755116a045427e87590f36010422c80c7890e0c5c04b840d0ed6134c02b851700da157a003c03301ce000c025800708b61dac66680971f661904429409787aa40847da40079e1600cc78680e70166000c742803d00263c1c04b8487018e04543bc878104be1ecc0038f0f0a3217242ae400787aa000c7428007248e3ac42b188251d85031e04b84870066012c07383d509fa242a04bcf0b0066039c06b80031d0a00f400980970ec61df408a84fd08be031a059c44501663c1a073cf0d00663c2c06b80031d0a00f40098f090916025c3b187690efa1eb408a80e71b9e03a422285491e0e3f1412682431e0203ae3588f1081d300cc00980031d0a00f47858f0d1e12122c0738dcf009613f406b80970ed21eb4255808d09ae172429a8f0f18b63c1c1e9845b1816104c20786430ce6357c84d40e788a20102019cf0b1e0a00cc072c44b1e1900ce7858f050026000c7428f0d11621d8c3be80d709fe21d400b803281a302cc4a740cf9b9e3ba400991b51e01032624b800118ba000c80a800100060324028849707aa192c20a40c9892e317480a8cca818f332c72883d51e0e000c742804b081e121c7868ec3202e28ec3bd40c1888a3c32059c43d07aa000c3b58ccd016615c406040b3887a1dac66683d50006032406380b2819310f41ea876b01923ed42b9843d000600fc65c804b081d032621e876b199a0f5400180c7892a030601f8cb900963efa059cccd07aa1dac7da813b20c6103c2068f0b00ae18f403683a28137004c15c82c51e023c0c040c0df083d01de415916110e9002603b800880ff121c245840f00a2394203bc3d308b234c4219400da4e245341c14009a33a176c7618f051e163c3422580031d0a13fc0048165001a00e622e89bc801b000c7428001031e06247288eb1008a02a45b1920100fd00260018e85002648b448e81891d61000e00080090102003478280031e0e03dc785803919ba41946e780770136394425784ab010a013489e8ea91e1e3c24099852d07b6046483b403b824604c2013c03b23a5000e00480030b1e003428680fd19a21e3c27e8f051e1a110404085c7002600040c08ec31d62051c0af8dcf0076036403287550eb21e1c3c48ac309b6121c01340039e16003478284ad0136000a006c009018202cc78380c7001a3c242b885da818f002406085910a16020421e81230f9902ce00480c10b22142c1e9845918bd0036060850b000612cc04080010182209c728801310b21d743d68f0b0012171c06e80b3001a135a062c45f0a9501de0098f0d08a221643ae87ad0eb21e2406880810012171c26b84af09563c3c784902300ee3ac2060c5dd001102ce0408f0b00020ebc78680090b8e0374228807c813b004c21e845b1b9e037404e409b810200242e38013007249c48a6882081034674004407d890e125c0ec84d6807f00fc785407789b63b0a001c0031b9d010642c80d1141900d614e80cc80133c2c786809b001100362458e50801301040018f0b1d86038403e8f0f00ee3c14004843d0026373c04080b31ca2216401a875d0f5a03e478484ab001902ce070801300020ebc04ec487092e3c2425588ce8103373c7858ec300fa3c3c03b8f05001210f40c38035013a)) (q (ReplayFast.packedGroup 6 0x1f6c44a872706ed01fe4c28551182901de03b8b4480fb043c22940778e5e2d02033c2ed1082355201fc03f141101961bf91ce80c732d4036405b8332133a02bcbdb21ae0a12027c04f1b86037c6ee404f81b603647654045827e11c420e891e808727e44f2846713910106430898e807f0ef4575403d8dea138c6b040398246429201bc123149100d63978ad48067147c6a740278fce2622009c01315ed00564968c44802702bc656400f8e5e29ea006c0af1281002e2cc8387014a063459540098e5e2922003c161130100060008ec28007132489140018026000400581ab1e16001c07085cf1ca200347828003090e31740c381c50f32005478580071ca2003478280010006121c62e805101560e1c00780091e1234d41e9807f0822165c1614003801a3c140058f0b0b9e166c001805b00be373c78385db049a090c7808f110d6223e2001c00b1e16173c07080091e1212d40d580830026000c03387510f2a05e2001c00d1e0a000c00a82431e220a940138f00802b3c2c78380c100123c241e890b51e16005452d4003800e39440068f0500a202140058f0b0b9e03840d5859b00123c240018e85002600043cc881b038a072c7e2818703120b3405388271d623c04144828d01fe06043c18da50af9009e14e80071ca200347828051000234cc69a82b105563c0c77f8d0b0512126c24c855905d1003600780071ca2002c78585cf00123c2425a81ab00063a1400983cf091200346e780e50246010c1f280e109ae206c40e87f50f120fcc0e28111030e25dc531400f80163c2c2e780e100123c2425a80031d0a10f40078f0500860f3c24484d710361fd48fe8f0c801f00cc783843d000e39440058f0b0b9e06ac0018e850002116c7868dcf001e02740134033887a001c728800b1e16173c07081ab00123c24009800107a200cc7828f0d0a32296c40090b50f12206c01c888c8067002478483d100163c2c2e780e1096a122426b881b002a42d452d4027830e317200ac16b0015003e01b91d321321202005c0091e12002c2558f0a801700547888f0d0016089c6e78033087a003c78181a91e1e002478480830002009c7828b250f263c1c77f82ad00be231c3e38247049a3ba471c8f00804f00547888f0d001610f4787844102ee3c1a005c0151e22003c78181a91e1a3c3c0048f090106000c74280010016373c01b80d9007a1e4c156400b801e3c0c019800b00820a8c01f400b9e1a3c3c0048f0900063a14005805f1e0e3c2c0138f0509fe122401a40419e1e005478884c9001e3c0c0d480091e12020c00088c70f8e001c7288085008a01040c380a704ea033415c839b1e0101060d480091e12020c40487950026020401f4015802a001c728403d80b600f200acf0f0642003c78182b103523c340048f090106000c74280151b9e016c01b80d9007b407c8e94015802a3c140078f0305623c3478780271e0e017c78581a900123c240418013000203842e98e7b10f21eb401cc18700fa3172013c45b1649005678680091e12000c74284ff002a002c013803509123c2a01ac0091e120f3c0018e850086004c1f987f10fee1fbc05b846d022a158c0c38189038d009e0138f0c802b3c3400a802788963c2a00ac0091e12020c786800f1e0606a415880271b9e0054019c0df007d00560048f09010606a415880271b9e0f3c0018e8509fe010c00990bb20ce318c3be87f5120e1e541f98487091a39440228b512116061c13a808110ea3c0400a8d0b11c23bfa013c05b089e036480f8026801f3c3478780091e12000c742801300023c2c00380e10ba6394404288d71e22003c6e78037001a11448e9899b1e0a1d4c3ae86b100a243743d68f0100fa02ac68586e704ea3bfc77481d311c1003e0038e511e1a3c2c2e980e11e1e002478480031d0a0b7c0078f07006a3c142448033007100d622f8034807312248ff4035849a001c7288f0f1e160b7c000808511ae3c4478086b1062d003e000808511ae3c440048f09098a003c0668cf7053a0adc77f8f0112461ac440f88c30f4a3c1434a83d308b623da007c009000241c467b8d6a8013000c0208e510072011402780091e0a125c22d8096801300f402780411ca200e402280351e1e003c7588f0d00063a1400980010152125c71b8f0b1e0a112c2e484ff00c615742b085170e12002402b854680c7000c74280ef002620cc45a805710e9013e0208e510072011401a8f0f1e1a000c74280011e0e146402780a9090e125c7858f0510d649cc8ff404f806a3c3c7868f070a3200e40018e85001e3ac407780411ca2004c0c380771e0a032478580b3018900e601a8f0f08c6019201ac0031d0a003c75880ef008239447868035092e3c2c78280391b9e037402b8128807300d40208e51092e3c1478584871e1a000c74280391e0e47fc3fa881b0ef63b0a01cc0350082394402780a500063a1478684971e0a13fc785844b1c6e003c758803900063a1402bc1891d85013e0018e850082394401a84971e0a3c2c71b8487001e3ac40778001009e00f4053404f80063a1478684ff0086112c0098023008a013c6e78ee924e21d543c388b523fe0fd408b8f0703d6286c32288ee806b000c74280351e0a13040078eb10082394478680570046011423e8dcf0ac6113c2638ec280af00d478280411ca20004054803d830e) (q (ReplayFast.packedGroup 6 0x243218d2106ba46c404e808701b2035c61c8983083a03761a185451ea1035e1ae8d210c86002402780352362027404380d9004e135406e89750aae035a06ec41d0a7a3e1206cc54b01662f342a080d6810f021c126809d009e0bb401380090e1a1b2c39d80dd11f621ec518864901b103761268d24810f1cec0278035013a34843868009004e0bb45ea86cb0c860d74043864918de05944be81eb0a1607a4518837f05c22cb44448228816b02d491840d998de07ac4be40d7a4363a5c74f834301c5027601a8d2106ba192406882070299013e3248d2106ba2b7401a83e5004e2bb42f085ff10aa1fe43268ac9009e2b9c29e8696809f009c1ae8aed0bc200d41f285ff109e1f0438686e91a422b743268ac9083a187410a88550ff2013c0138d2106ba2b7420e8061013611542a2893c809f009c1ae8aed0bc2002402786891561013e0f481eb04a20b845054035804e1c343678d2106ba00d43978add0c922bb4027864d1591013e0278ae719a61d2c56b404f8ca62b3c3a5863115ad00d639d864d060200d41a1872f009e07d401380090e1a1b3c3218d2100e6021c8ce809b026a05c48e380e31d3d021e61c80870c9231ba039c24d0139013e0fa80270012190c690835d01b2035c340867d00e607d406b804f01ba185c0a680f71d362a9c74f404f875a3e74118823701c203946e58ddd1bb6013c16740e581c624248aa40e1846e08c40708b7f0892110c06d8f31059e3bea070c231046e2dfc06d80e1089e3cbc1678ef881c33ccc1678efc81bb1afc681844f08923c5206cc1f51a420ed415d40d780e6035c7c48f7f0886384a06bc0d71eee11246fc40d78882113c701407388ee10da01ac035008b34841ae9076806b1c34367802706020024126823b048e000410b809d01ae011404e80351d3201cc3ad813481af190c1ae80d3878e30f4439409d9a4a1432022c64905da002418480270d0234843e787d30fd60114110854b07922ed2022c0270476000430b86810cf609340308d21008a471c04d8c6f160e303a022c92f08ad00d61d68e991e6e3bdc02391e11346349476a8a1921d614348498e651d76062c41a4027806a190c013809c806b034432180d3183a034c01a86431a420d740228c3f15de460c581898a808b034c01a80090c86348461f8a3509c6035c5fa864918fa07ac02240d78c860d7457780350e1a1ba404b8c890c9245fc63e40d38c9200d400486431a420d743978c4315e2308463f84e32306263406985e3191a025c5fc804503d62c0c51c40979a42467438686cd0c860e642c884cf012e2642069c31323d22fe2068c70d0d9e41d4690835d12110276639872f18e100d60918034808b0fc48b6895a804f1cc401340358c8600d2007cd2106ba175c692824d1d5d0026004870d0da2042465b8643001e00d60228a90801f003c0048643013a00d406980d0806b003c06b8c0f02220274004864301a600d206bc09d0212035a068c9f70222308204ec00f00121c343688109196e190c238919d0b3a043c37640458e5e2a3a01ac72f13e9003e084870d0d9e00243219075001e31cc013c73b1921003e084870d0d9e002432190750e5e1cc463840099a42003c004870d02121b3c0139075124a30d2013cd0d180d003e00481090e1a1b3c0078027113e303a013c00f0012303c0848d210e1a1b3c32686490a2248c4068400f8c92193438686d1021232dc367919d20ea47a406b833b027e258c04e89e312510026004800f0222043c0138d2113c2034c4ba402789fa003c087811100121c343688109196e190c690864d0c9200d40698026806b13f44e1874b0765003e004870d0da2042465b8d2114fa19343248a690e962a32004c009001e00d48ce870d0da2042465b8d2106ba19343248045021a24dc0b28b0319d643ac55e8d230a6e07d2022c99d132e26641f689e28013003c2718035233a13f4004870d0da2042465b86e90c8634841768111021e193432480d7124204e402285e10fad035e0b2809b849a026a007c035233a003c0888d210cd5003e38686d1021232dc690800e806b1c343688109196e2a0c01a8d210222043c39789dd01a625c201ac72f006a044408780d70c9a1924069831713d21dd44f740d789fa1934059864912fe346c2d040358e1a1b440848cb71505002606b835d01ba002401a81110cbd00d606c80d706ba00d206ec0d9233a303c8ce80d30012035c1ae810f0a85036638686cf02120d7483a80d70e622b8a004c35d0e1a1b440848cb70012035e38686d1021232dc1ae8a4d0d9e2be406b89a502222b5c83a8cb281af1c343688109196e0d7452686cf231e034c4488ad681a70e04690835d24ea3aba068c35d0299033e27d8cdd11ce14fc396873518f1032609180d2818f1a4403b40c595de107456c40c1891e2bfa05dc8a10d8102de73b812c816b00ac01283f9040d01d620281fb036a014c03a85148167023c4ac40ab836a01b204ec963087a0fac1f68205138a042c535409b86de07c204cc38704e1025e2c88362812b012411740918406049c036408f8e5e0c5a046c9d5181d022e2cd8210810f1d2c607408589da21da041c46702da252441c869103521f3c3e487d10fe620ec3ed87911f4215b465081930d7213a4275825b04ba02440478657097a4042040c2ef03d6440c3e787c90fe6) (ReplayFast.packedGroup 6 0x165c02180f70075010e27680970dca0084678800708223302010c0af0006091c122868c800705040438021134e001c04b80230e0e058427686e50086000c6c0804d197202cc8c7871b0151013601180030042025c02180071b0222b41aa84b9010a07848bb845f05c20c9a001c04306aa00844d3809700461c1c057816109da1b9438986d30e221c5414c8b890a1a2e0c89f8a1500d60b941d080cd085214cc1968337000602fc05840438c8a00860108007015e058427680430e261c54289804d05360934125868c809b0c7c02687a3157e01aa026c71304ea0eb417082930536409c6cc86110b66195429882a120de41a2021c0430042001c04b870702c213b43728cf1009a1c6c33b85130822014404382e102060e84148404d82c200848d1804d05260b846a990e2809b058414c8043012e13b43728fcd0f52008c0a1820b009a0a2416e404d82c2025c010831b1aa6468c01180af0536366402880a1014629741a491d501360f1402640218086001c010867709da025c38986e519e22df48d18a86809b01fc1b34043800e468c327402182c20a64003809700461c1c05784ed0dca050c0108055016a010c1ec841100623474595804080871c4402183d51f91010e34690e500d500868bb816100460104010804d05b901060a1803a800f025c0b08675018236042f6804104060a640a18ae100860134125800680870304101867502c20a640a183fd1981010632580c102c20b0c33a80d1003e058410182990816025c0608d81023e20440a0820d2346008c05785950b1202441ba83a31ea63d2c0218319008203540238d09089e379206ac0af1d2a042c54140d182c219d41018299012e03046c085ed02862b82060c71508021b4c107815d0e22025c01184ed0a1a44fc03580af09da1b940a080c10d1a228c03d40c18da60cb2054c5fb0e5200841814097910203045d040238282008c04b82ff0ce2048c054870f162604c2011c0a90ce2015402680230b2a129a011d1a30152025c02a80530ce21b6c02680d1080e011c011843b0cc6118421584290c6d008e0578123012e02a402a80530db6049409580d10692204402380230136035c7da80d481af19c433190530575035605783290f09034e3328aa90cd103463388b72818b19c43878b1281830ca43bf40b59b3226e403d40b387ee3302054c09706521dfc19a8d5302c20f0c87140a7860e2a0a04ec0db05423f6c2984097812e1c3c6c085f70bf219c438381610dca33040a1809d053200c42018d7d056902763878cf30482213204bc0870e0e048c3878d810bf217dc0a182e102c213b4372884d115e11a4095809681372f0c0598a67163a2f2c0dd89c0812f19c4426870f06e61e7c5c28130810f468c5d0407f837206f2039c515009607e202bcadb1172312a022c9b3223100f61b68008801f029c0548161073d0026091800f1506009c007803d0c8e011454685e11a4229f400480d123d229e41698a6e808b1cbc01a403d806a1cbc324800f14d22a0c0078a8d1a4229f401380d10e96430201ac1230c9a003c3248a89007a1b0454c8035004e0c5c34e8a8301a229d201ec00f007a048c3248a88807b048c01e800f150500f601385e1006a003c00480d1012e29d41698a6c806b003c690812314f5003e6908035009e01cc3268649001e0c5c61d8c0307da00f48ce8b0313ba29fc513403d9a4200d461a800f80e6013c01a864d062e003c29b8c0f01360112007c64d00e6013c3218d2100ae00f4674800f181d00f601a80730c92015c60a80270c9a0c5c20e803d0c860d747b98613181e011404b824d01a607fc7c44057804e00d43268317083a192402b82ed00e6280c03f837d23d2428203fc04f007a00d43218d211ee633a400788071ef9015e039803d006a009c38686cd0c8634841ae8af915b22b543268649062e2ba4062853707da015c34e8f73159a2bcc6668d07043d01ce01e80350e1a1b3c3218d2100e6193418b407399a633442df82c7087a01cc1a08ccd00fe055c708407f80fe113c2258e0c80ff3dec2288df6809f00f401a83010e1a1b3c3218d210c9a0c5c0278cd30a2233446ce8073058e16fc1b984370681013e01a864d062e192401e8301001234841ae80870c6a013c8e3919d026a01fc748834302f501fe18b807f1a360fb42a28d0c810f00d432683170c9200f4180800906ba021c8ce81351d2e3a740608d1b06862ba2043c0350c9a0c5c324803d060200243218d2106ba02d404e8807010e030674b8e9d1a360fb41a18ad4816b193418b916719d20e3c15d824d047648bc8f08e8d19f6004474e8ea31d060a84060409d80120d7475280879a5a04d2027cad9127614ec56a403d809e00f401a8301004e00243218d210c9a19248d882211876321420e80dd130a02d40438e9f013a1cc4635409da33a03444d040879a4230ec29e853718d6034460a404f807a00d41ae864915d100f61f28035004e002438686e90c8634841ae83ad0bc200f457c89a3140e18640f58f470d12216c42b87d306160bc47a388570f7a07ac56c85e10c9a0c5c06283cd194e187434982190f4e429c48387c304ca0a0413f80d505b500f617680270bc20f94004803d2202180a01ec03505da009c2f083e5001234840f589a3144e290c01e8a2301a21cc451740358e5e19340278035004e)))) (q (q (ReplayFast.packedGroup 6 0x6c580835901e5006e00d800f021225040058979008221fc4288d7907ca178c7dd801f0c61006e07e86a8801f2504020887f01fa2144007801b001603f481786a90bc625040658003003e1cd4599401f8daa13844bc83011282010443f87cb10fa032c3778745060a1cdc01d80e50719006e4a0804110fe03f442888a10d51000605589791282010443f87cb019619dc0008109008e3eec34881e90016006c1c381210169006e4bc80010602218a007c3e51af21aa2005c941008221fc3d880ab011e013c4798098800303f405580cb0cee17f4000802b003e00b40058413001e36645a3807b094e030c1399212801f250409e800080170004012802b0b2a01ca000c061009e02ac04789410082220c3f5887f10a2032c2fe800f07ca012c6bc91df003600bc2098003019e11544bc81ed01fa02ac047894101961aa411182fd03d2010443f87dd0f9621f400586910002079c2ef86cd010e276c085816d12de035c1cb400184460c7c1298ca1118203bc0b689db08360254127800080372504020887f10a235e43d880ab011e013c47980fd0196442c33b859510ce432c018400f9282010443f87b10156023c02788f301fa25e43e58851019619dc00781e9009207cc450910301fe2cba007c0cb011a02940c18941063e010443f87cb12f202ac04780fd1b320d7c126804f001e077c00081d70282033c00d830905e6017200dc35f0002023c18f8f4d1d7203bc00d405d9e9a006e02e83e707de020c1508f34801f25040558d9906be032c04f80a50146010443f808f12f21f2c428831f04ea003c067823b000201740eb801b1e4a3a247908eb307ce0fbc15080ef0105006e02e81d5054e0b446bc87a713960fbc483801b173e05cc75c408d92f20c04055808f020216642c88595011904060658677094d03fe2ca84a5127d03f63848ba10e1e032c07285ba81e70b841bf8ab481d30e042cc80e8819740144a080af008221fc30a8978810f1bbc2ad40858a3602ea035c3e9011d008e011824f1345008e011871307020b84149902704ea0eb432a861100ba0a840cd83c520de439c079808480472a941238bb70e221c3c1d6820301fa132c0358fe105c2021c04780230f461b0a011c2e1070201ac38887130e1e008c14b824921c2032c9068fa51a81021e231876f00be1c4438782750caa0a8c83780ab1a82458c3a684a909861a3c04386b10ec103f638a83810ed903ee5db8aa50702164c170876d00dd03e629b808e818f0fb406340f78dae1c3c05787e31a91039633b859101c903d60b080e081e307ac1864017a3d2005c2ee40ed81da2dd201ad1030d2207a401a40ed8e5e2dda05cc0b9239d03ae05c888a81d302e423240e7817238ea072c0b91fa5038605c87208157193405540bf807a2e32055d1e9150d019605c80648137048c004406996ae2a6c6438a4516b63262031c0bf00da02ac0348063156e1a7a034cd01017e02ac0708123011e0e0403685990ce61c243968735214a2a1c878819d15421b147d586f10a9e2d5436b80690e16026c43f40ab817e02ac0708123011e1c24493835a811b1c24542808d13d9038e2c5804e81c3048c3968a0481bb19fc36040db89a2023a06cc3ed011d035e1c5826280ab07ac160404fa32a2e0402a804e81ab0fc463a895a809f00f4632872d009d0346225808e819b264c0878c2a818f191404740c186a2309205fc94116dd02e63708719150d023e18b808f03de00f454f40a184120282059cc83212a2d4c8d38b0e809b394c02682771cad02a633682410c1900160028a1880f30dac27b8079155902861d2806c81371f2c34881090b321f741c0817d189e125c1bc870281331cb459840418e122a1c02081410e6a02bc04c40418e6a02bc0208099a376033c38540418e5a1cd44c980990aa646746158d531022010204cc0af0e5a1cd44c9870b024642a404c832f1855026608786b68107006c8144027804e020a04bc0270309025601381be8037009c00d4087804e0b62042c027204901fe3ed883b02da041c65040558e5e013a028c12f1f3d013e633804f0e6a31a2027c03d0d79013672984a104f63bba021c123000602e201bc9fd13f219fc50040358212002a013c0270e5a1cd44894027806a009c46e8912806b1ccc01388d911ba009e01e890f0e5e245a00ec4f309de13c400380990061004e00e8a948013053c19f8013068600e45418d21068e02bc326864903ea009c0048a5714a605243a58a508013004c1a18008804f004c1a180390c860cfc1a3802714b1004e0098037006a0d2c0578ac5029e0cfc0274035867e0d2c057872f006a2b02009c037069e02bc0094037806e002619f8009007100de0578a470e7a00da01dc0c71505008e883829a800f00bc33885f9000d008604480d2800f09a406940038046000c0a08021134e00ec1fb80070e22120c03586451821001e0108023012e001c001814100761c1c27686e50c8a22da01dccc122ee014c02040219102000c12280430006001c2768597225a1b943838097028200ec0ee8023004222dc6c088ad2395010e01081410006001c04b80230e0e13b4372888100861ca445b81230629010e3838245007702bc04a868c8043000c100802102c2314c27680970dca008467887070006050400381610822010c28980f70f3e236c01d40438282) (ReplayFast.packedGroup 6 0x1c400c805b215a068c32081eb0001001e01e806d0072491400582e10246002400280190c8240348568007214a00042f180c88017048c01e800b2149006e053806b0a0d002e0058123007a01b400e872f0035007600480050dee0bb46aa87c90faa0c8c1ca80158e5e0082005c0390246491412591e905ce0b8401e806d0012001400e8035004a00bc6098069071634a405680150126002a034cd550fa21fec3e487d505da0c8c35a86b712b6029c31f800080ab000403490a5215a4034040805a8073337402a803d024601b40048005007205d433685eb010e04d4125864b049a0c3c6d98e9301523a5201cc03d009642b403185e700720b84091803d00da0024002900d0193153402d40c5800a1a4402d4039807a00e202ac03d00c6048c00090a505c2048c01e806d0012001402a80c50f9e03c480640c58fd2336c397805880ab015401a4005807a048c8528005017a04441fd40c1803a044400540bd99ba43c205dc59b01730e1485640b78122175a002ccd50212164c1c0819f02ce02dc00280fb1a4e02bc1ac81cd065613042dc80c90d9608b4143907d01ed02de00281090b260e048ed819e816b03c46ac84388057026407182bf013e00ac0bf408f887e023a059c445011d02a6223808e814f154404740a58882023a051c545011d02862b185c4809f15fc027409f8b06013a04cc479009d02562db804e812316d4027408d8b0e013a045c711009d022607d81a0810f17ac05440338a7600ca042c4630921020e0478a73085e0e4480e893080f70bbc176801e80ef43ec7788605105a1aec8844001800249b2034c00100d101ce00080b280e300044b94037800200da036c001246d015e0008056807f000401f401580020052031c00101790186000850280bb0004315405b800223d202cc001234d014e00090ae80a30004216404b80021272024c0011219011e0008c46808700045fd4041800227f201dc001148100d60008a448063000464d402f80022ffa016c001189500960008afa80470004594402180022d4a00fc001155d00760008a9a8037000457b400b80022802003c0010246001c170801b001649b40f58a870182467401b8001215a449467f91e905d5006e0008a41147a19fc522400f8002460c4b9400d800215aa005c0010c821272003c0011536037484a400389de013a000c9530006024400040038b761cb439a80010006001c0f48bd112f2273c3788af914861c945aa910d0f921f4c3ed88850016340464b870b06ee068c2a9838b05922dac4c9400b80022d54001800703d22f444bc89cf096e118c680817513fe124c59e804f120a3122001cbd1000225e44e7804110fe21f43e587b1105e1cd45aa82ef23b2440c34889ff03d20334325864106be023c648854f0016095c1f281410a02312404580028017290c3ee8709192e0ddc1c58d291741001e32580628007164c33685eb0142128c0fb864100b601b2000cb6f001a032c38480010016007c36c86dd09e213bc4a0804110fe21443e58003069207a4303860107ca1aec00d800f0ce2001c069808900a23e7c02983070f722952007c941008221fc428800100060d240f486010d761f2c091800e8037048c4a0804110fe21440008003069207a430086bb0f96002c065801b135a029a00dc941008221fc428800100060d240f4801a801f0c1c05d40039282010443f88510016007c00080cb070e165c00e80250006181c1f280b701763eec0848ae500460a3c0d240038196002c4a085fd03d2003c46f81e9004200b44a0804110fe217c428800b003e13bc02786dd0db21b5436780030196178c8de8d45011e094c02c8f9f044603aa016c01f0016032c000801d173900860658aa500410096065801f0daa2c4c0054023803e1b7400582330196000400e8941008221fc42888a10c0e02ec1f28fbb0e72042489d87b9171600864a0801f0daa002c06585fd0085007627784f10db219c4010801c800f3344003401f8016000406585fd003e0d244a0800f0016000400f83490b2e032c1c3804110fe214405c800b173a16ec83d8d78803f07a400f80cb001603140f4800b0a72010443f88510c0e0f946698539008221fc42886010d761f2c09180a6803f048c4a0804110fe214400dc7cb0109003e170802300e22a94021400b92822f44020887f10a2000406587091a02000c4cf81e9069203ec543400392660006000858b0e22032c33b80f50016000c07e8a3e8017000c000858b0e2225e41808941008221fc42f8851019619dc2f18d7911420f940f4865b0e7203841bf838901d9000e39680010196000c38887390e6e01dc0728b1080072504020887f0f9625e434881090156023c3d88bdb0002162c06586770e2203841bf8cc72189000607e89791282010443f883d0fba1f2c43e831f090e032c0278001006a000c04384e70bc61794396873913f605b47f78ca1072e15bc2d181b105520e7423790830fc9000e4bc8941008221fc3e580010fba032c01a804f0016000c93d894112f2010443f87dd02da0e5c1c5872d12f22504020887f0f961a4408580cb000625d44a080cb0006487c630400b9282010443f87cb12f2000434887dd019600d43d880ab011e013c479927702161cb44b58141180d00064bc8941008221fc00781091f7607a407e80cb0016000c00086770e72)) (q (ReplayFast.packedGroup 6 0x34008803900161cf400e40398026003c06c8f3d10aa1fec723802c806f003401a80a7005900d6009800e805b00540164009801202d2019c009008900c60048d3e805f002462b4003849e000a015c2450005006e1258002802f08e400140158056000a004c33f00050016397801a8007005400680010016001c00b80030bb617746748005011a002461e80a0802f002c00b8002801300240178f691eda023c7b1402f805e3d9c0528f60805f03440598f5e80130024041402d80122512000cd7d000100ae1b88000805300245b24027801226da012c0091725008e0048b98804318f4000401f8012285a00ec009172d006e0048b9a80331ccc64840159a420002009c0050bba000a008c0092155003e00490c4801b1934000400b8c920002004c03d0001001e3218000800b000401e858f1719000e05f80019296048c00090a30005000602d80030e5e33b41808ba1150e43c41fd801d000e403400480050002002c0f580c700ed0016002878d163e47a4017400980062a1c006872f015e009467683fb011a006c0168feb00110036001872f19da0c0401390f1150e0fec00e900d23b21f443c887fb23d2018458f801b001a138c008800f0031000e0018a86800b1f6c272816d00fe0052001d1e902462e845438007212a008c5d08a87000a43c4021803b00061aec009806d0136444418480470f921f4441d87910042006c58f83fb02ea02ec66a401397422a1c00186bb0d724254011800521e2010c4b0801f002607a418587d10ff6141403591ad233a2a4c03c4013a12a2e8432080630bce42b40ba82570c962c543e680128007008c543802b03d22e84001801f0076425402190f1233a0cc402080130126192c03587cd04ae1904014804b1cd100ae84a802b05de0082015c04321e200ec84a802317422a1c002803106161f243e8883b0f2200ac023801b0042139458f8b1907f61c8c0ba80b88057138c37a874480472e84543800521e2010c0008051004e048c84a8059004643ec20b40279742001c543401182220042011c3f1061643ec3e887fb01a9007e1b5800280330064035401d8182304a00dc08d016d001e5818006802b0dec856401380860104029896d0075004627185048017000c581812300c60014039812300c64294002800100062c0c2f0800b002a4032005c003160600042f08005015e00740018b03000a0bb4397897d03d600d2004c0571826138c6a6806d174200144ae80f91a95000e00185da800f001c01e80fb07f5001e00380032489001e091803d214a03ec003806d0012001409a801100161a441848123214a001403d802306b23394072400b824642943e487db06fe0184072800b01150046440803d00da048c8528009000a004c3e48010802700f403680070006048c852837f001200140088013011602341618001001e13848ed804e80271f6c1bf800b8016016a007c7d10ff6256c878400b914a0bea001c03d0246429401e801300c200f4091806d000e002c1ac800300e20bb41bf80050036024400f87c90faa2294007401f8012355200dc123007a01b4004800b06b201c40028d55007a01b400181230012002c1ac8071003642b423380fb05da166c00287cf0f921fcc41d87d50ad21ae435a8657064a00dc013805a8037048c0048005135a01940468d550fa21fec87884e50036256c00cc64b000100560f58d5b01e1000e01e8123214a00f4015801f00da002c1ac8013000601c2007c009002a35440164003824600240028d550f9e1fb43e4835900c240341fd805b01262db47f9808d0122059c00c8031005a003c878864b0006036c042809e803f004c0058359000e048c01e806d0012048c00f402b807a048c036800900160d640098001000a429400887cf0fa2018480687e90ff607ac06a80bc803f0014037838b202602240b390a51072016a009c00b000e048c01e806d0012004c1c080fb01d201bc882819d00a90076000803f0d12007a009c123007a004c2cd806d214a002400283fb00b62da427280bc802b002439790a500ce011a009c00b06b2024404580e50b36048c01e800500264294038806d001200443e4801d0032005200ec06d001200443e4882f00ae00b401990f10156000c051802b0a4617c402e40198faa0bd43978046802700f409190a500160d6401e812301160394048807b0b2201b4004801300a9002e003800b078d004e03a90f122220032008c07b0611002e0918007007a002c00980112149004e2c880e500ca3aac0584011801600f400381cd00da048c004800500220e2c1d5807b058a0af418487c90fb6016c80683fb06ee0bec856866f0132199a008c38b000a0064856900d0b4e016a005c03d00da001c0918009000a002c06189a3078e0e2c852900d00b60eac2d2801904b242b2005c03d024642944d1803d024601b40048007078e073400283ad015a40341fd80610126004472b800b0026037c0d988d71cca0a9435780c505b601243e787bf012e1fb4631849080170734056900d07f601840498e570b3600141d6800b0992131404a819102d2399472e805f012e3982005c1cd015a001467b804d03d20c343e88791032a40340498060800f048c01e90a5007a0b8401c82c9024601b4004800b063e001c01e80690e5e258400e4069800e00f425d801d865616e40a5400ba01a) (q (ReplayFast.packedGroup 3 0x54008800318fe2bc4004898c801f004c610400b800e002c00180048017000c00380228013043c05382ed0061000e009800b00020054008800d0006006c00b802b006e1d3c00e802d001e2ba456a85e1021e03642298009159a281c07381351d1a3a0c6db809d1d0d003e009802d003a000c01b874f001a002c00882ed005200d4007802501b200cc017801f01ce009a01ac2ed0e66321401a810f00630364018402980260044176802d003a00dc006800b005230545f8810f00d600c2014c013005a007401b80110bc200e4007807d005100e60098011001a007430982ed006e00543998c2b019a00c200ec72f006e) (ReplayFast.packedGroup 1 0x1a048c00180010042001400c8022800b000401080030e7a0012000c0070016000c0008733001d0006000800b0e66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35114 : (runProg 6 (evenMask 217) (s35114,get4 s35114 0) p35114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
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
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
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
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h64 h75 h79 h80 h84 h93 h104 h108 h116 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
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
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s35114 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z902 84),(R Z5056 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1752,Z5754,Z1752,Z1752⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6866,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5397,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1921,(R Z5859 u127 127),Z1921,Z1921⟩,⟨Z2830,Z7085,Z2830,Z2830⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4692 u127 127),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1288,(R Z5512 u93 93),Z1288,Z1288⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6280 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z7578,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4887,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u126 Z1542 126),(R Z5629 u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2345,Z6580,Z2345,Z2345⟩,⟨Z3420,(R Z7818 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3696,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,(R Z5257 u127 127),Z943,Z943⟩,⟨Z1787,(R Z5782 u127 127),Z1787,Z1787⟩,⟨(R u116 Z2642 116),Z6891,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z290,Z4060,Z290,Z290⟩,⟨(R u7 Z1135 7),(R Z5421 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1973 u104 104),(R Z5972 u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7158 u104 104),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z479,Z4745,Z479,Z479⟩,⟨Z1346,(R Z5532 u93 93),Z1346,Z1346⟩,⟨(R Z2213 u11 11),Z6360,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7633,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z702 u80 80),(R Z4951 u127 127),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1584,(R Z5650 u120 120),Z1584,Z1584⟩,⟨Z2407,Z6664,Z2407,Z2407⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5310 u120 120),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1820,Z5809,Z1820,Z1820⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6938 u80 80),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4320,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z5440 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),Z6040,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2949 121),(R (R Z7406 u80 80) u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u75 Z529 75),Z4830,(R u75 Z529 75),(R u75 Z529 75)⟩,⟨Z1395,(R (R Z5569 u93 93) u120 120),Z1395,Z1395⟩,⟨Z2249,(R Z6436 u108 108),Z2249,Z2249⟩,⟨Z3317,Z7733,Z3317,Z3317⟩⟩,⟨⟨Z777,Z5000,Z777,Z777⟩,⟨(R Z1654 u128 128),Z5680,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6785 u80 80),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3546⟩⟩,⟨⟨⟨Z141,Z3806,Z141,Z141⟩,⟨Z1046,Z5353,Z1046,Z1046⟩,⟨(R (R Z1866 u104 104) u108 108),Z5833,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2761,(R Z6996 u104 104),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z343 7),Z4469,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1219 84),Z5488,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2083,Z6128,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7473 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u75 Z575 75),Z4861,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R u84 Z1429 84),Z5598,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2268,Z6512,Z2268,Z2268⟩,⟨Z3373,(R Z7771 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z853 65),(R Z5028 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),(R Z5705 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z6841,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3656,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z906 84),Z5220,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1757,Z5761,Z1757,Z1757⟩,⟨(R u116 Z2589 116),Z6873,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3868,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R Z5405 u120 120),Z1105,Z1105⟩,⟨Z1925,(R Z5863 u120 120),Z1925,Z1925⟩,⟨Z2837,Z7108,Z2837,Z2837⟩⟩,⟨⟨Z440,(R Z4717 u127 127),Z440,Z440⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5516 u93 93),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2171,(R Z6300 u80 80),Z2171,Z2171⟩,⟨Z3071,Z7591,Z3071,Z3071⟩⟩,⟨⟨Z653,(R Z4893 u127 127),Z653,Z653⟩,⟨(R Z1547 u93 93),Z5633,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u126 Z2380 126),Z6604,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3447,(R Z7829 u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3712,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z969 u67 67),Z5283,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1796,(R Z5786 u120 120),Z1796,Z1796⟩,⟨(R u116 Z2647 116),Z6895,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z295,(R Z4112 u120 120),Z295,Z295⟩,⟨(R u7 Z1143 7),(R Z5426 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,Z5988,Z1977,Z1977⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7293 u80 80),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z483,(R Z4750 u127 127),Z483,Z483⟩,⟨(R u75 Z1370 75),(R Z5540 u93 93),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u75 Z2230 75),(R Z6384 u104 104),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u64 Z3221 64),(R Z7647 u104 104),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4971 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5661,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2420,(R Z6688 u104 104),Z2420,Z2420⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1013 84),(R Z5324 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1827,(R (R Z5815 u120 120) u127 127),Z1827,Z1827⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6945 u80 80),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4408 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,(R Z5453 u127 127),Z1182,Z1182⟩,⟨(R u71 Z2023 71),Z6056,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),(R (R Z7418 u80 80) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u75 (R Z543 u67 67) 75),(R Z4837 u127 127),(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨Z1404,(R Z5577 u93 93),Z1404,Z1404⟩,⟨Z2253,Z6456,Z2253,Z2253⟩,⟨Z3322,Z7742,Z3322,Z3322⟩⟩,⟨⟨Z782,Z5010,Z782,Z782⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5690 u120 120),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2459,(R Z6792 u80 80),Z2459,Z2459⟩,Z3563⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3823,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1056,(R Z5362 u127 127),Z1056,Z1056⟩,⟨Z1885,(R Z5837 u127 127),Z1885,Z1885⟩,⟨Z2770,Z7015,Z2770,Z2770⟩⟩,⟨⟨(R u71 Z366 71),Z4548,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1232 u120 120),(R Z5496 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2100 57),Z6168,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3018,Z7491,Z3018,Z3018⟩⟩,⟨⟨Z603,Z4866,Z603,Z603⟩,⟨Z1436,Z5609,Z1436,Z1436⟩,⟨(R (R Z2316 u46 46) u61 61),Z6532,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3380,(R Z7778 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z864,(R Z5039 u120 120),Z864,Z864⟩,⟨Z1723,Z5715,Z1723,Z1723⟩,⟨(R u57 Z2521 57),Z6847,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3665,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z910,(R Z5231 u93 93),Z910,Z910⟩,⟨Z1761,Z5772,Z1761,Z1761⟩,⟨Z2625,(R Z6878 u108 108),Z2625,Z2625⟩⟩,⟨⟨Z265,Z3988,Z265,Z265⟩,⟨Z1123,(R Z5411 u127 127),Z1123,Z1123⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5867 u120 120) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2842,Z7129,Z2842,Z2842⟩⟩,⟨⟨Z459,(R Z4724 u120 120),Z459,Z459⟩,⟨Z1322,(R (R Z5520 u93 93) u127 127),Z1322,Z1322⟩,⟨(R Z2186 u108 108),(R Z6316 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7596,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4901 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1560,(R Z5637 u127 127),Z1560,Z1560⟩,⟨(R u126 Z2388 126),Z6628,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3456,(R (R Z7843 u104 104) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3725,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5297 u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1808,(R Z5793 u120 120),Z1808,Z1808⟩,⟨Z2655,Z6900,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z303 7),Z4240,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1149 7),(R (R Z5430 u93 93) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),Z6004,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2888,Z7322,Z2888,Z2888⟩⟩,⟨⟨Z487,Z4794,Z487,Z487⟩,⟨(R u75 Z1375 75),(R (R Z5550 u93 93) u127 127),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u75 Z2235 75),Z6408,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7663 u108 108),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4983,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1614,(R Z5669 u120 120),Z1614,Z1614⟩,⟨Z2426,Z6713,Z2426,Z2426⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1017 84),Z5342,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1836,Z5819,Z1836,Z1836⟩,⟨Z2719,Z6961,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z335 7),Z4440,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1198,Z5466,Z1198,Z1198⟩,⟨Z2042,Z6076,Z2042,Z2042⟩,⟨(R u121 Z2957 121),(R (R Z7448 u80 80) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z557,Z4842,Z557,Z557⟩,⟨Z1413,(R (R Z5583 u93 93) u127 127),Z1413,Z1413⟩,⟨Z2257,Z6472,Z2257,Z2257⟩,⟨Z3328,(R Z7750 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z814 1),Z5016,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),Z5696,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u64 Z2464 64),Z6810,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3569⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3833,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1074 u93 93),Z5376,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1895,(R Z5844 u120 120),Z1895,Z1895⟩,⟨(R u126 Z2807 126),Z7060,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4633,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1244 57),(R Z5502 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2117 121),Z6248,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),(R Z7518 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z615,(R Z4873 u120 120),Z615,Z615⟩,⟨(R u84 Z1440 84),(R Z5616 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2323,Z6548,Z2323,Z2323⟩,⟨Z3386,(R Z7798 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R Z887 u20 20),(R Z5046 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1729,(R Z5740 u120 120),Z1729,Z1729⟩,⟨(R u121 Z2544 121),Z6856,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3690,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u20 20),(R Z5246 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1765,(R Z5778 u127 127),Z1765,Z1765⟩,⟨Z2633,Z6887,Z2633,Z2633⟩⟩,⟨⟨Z270,Z4023,Z270,Z270⟩,⟨Z1127,(R (R Z5416 u120 120) u127 127),Z1127,Z1127⟩,⟨Z1968,(R Z5871 u127 127),Z1968,Z1968⟩,⟨Z2850,Z7136,Z2850,Z2850⟩⟩,⟨⟨Z469,(R Z4732 u127 127),Z469,Z469⟩,⟨Z1338,(R Z5528 u93 93),Z1338,Z1338⟩,⟨Z2194,(R (R Z6332 u80 80) u104 104),Z2194,Z2194⟩,⟨(R u126 Z3205 126),(R Z7614 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z686,Z4946,Z686,Z686⟩,⟨Z1574,(R Z5644 u120 120),Z1574,Z1574⟩,⟨(R u126 Z2394 126),Z6644,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3732,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5306 u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1816 u67 67),(R Z5801 u127 127),(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2659,(R Z6928 u108 108),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z311 7),Z4272,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u71 Z1165 71),Z5436,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),Z6020,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),(R Z7358 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z491,Z4806,Z491,Z491⟩,⟨(R u75 Z1386 75),(R Z5561 u93 93),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2245,Z6420,Z2245,Z2245⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7697,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z770,Z4989,Z770,Z770⟩,⟨(R u64 Z1624 64),Z5673,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2432,(R Z6775 u108 108),Z2432,Z2432⟩,Z3524⟩⟩,⟨⟨⟨Z87,Z3784,Z87,Z87⟩,⟨Z1032,Z5347,Z1032,Z1032⟩,⟨(R u116 Z1847 116),Z5828,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6988 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4459 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1206,(R Z5478 u120 120),Z1206,Z1206⟩,⟨Z2053,Z6100,Z2053,Z2053⟩,⟨(R u121 Z2961 121),(R Z7461 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z564,(R Z4848 u127 127),Z564,Z564⟩,⟨(R u84 Z1425 84),Z5590,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2261,Z6492,Z2261,Z2261⟩,⟨Z3355,(R Z7762 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z843 65),Z5022,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),(R Z5701 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6814 u108 108),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3582⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3841,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1079,(R Z5381 u127 127),Z1079,Z1079⟩,⟨Z1905,(R (R Z5851 u120 120) u127 127),Z1905,Z1905⟩,⟨(R Z2821 u120 120),(R Z7072 u80 80),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4661 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R (R Z5507 u120 120) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),Z6264,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),Z7539,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z623,Z4881,Z623,Z623⟩,⟨(R (R Z1470 u30 30) u61 61),Z5625,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2336,Z6560,Z2336,Z2336⟩,⟨Z3412,(R (R Z7808 u104 104) u108 108),Z3412,Z3412⟩⟩,⟨⟨Z895,Z5052,Z895,Z895⟩,⟨Z1743,(R Z5746 u127 127),Z1743,Z1743⟩,⟨(R u121 Z2551 121),Z6862,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z903 84),(R Z5208 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1753,(R Z5758 u120 120),Z1753,Z1753⟩,⟨(R (R Z2584 u52 52) u58 58),Z6868,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5400 u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1922,(R Z5860 u120 120),Z1922,Z1922⟩,⟨Z2832,(R Z7091 u108 108),Z2832,Z2832⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4699 u120 120),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1290,(R Z5513 u93 93),Z1290,Z1290⟩,⟨(R (R Z2159 u46 46) u58 58),Z6284,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z7588,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4888 u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u126 Z1544 126),Z5630,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2346,(R Z6584 u104 104),Z2346,Z2346⟩,⟨Z3441,(R Z7819 u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z945 84),(R Z5274 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1788,(R Z5783 u120 120),Z1788,Z1788⟩,⟨(R u116 Z2644 116),Z6892,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z292,(R Z4068 u93 93),Z292,Z292⟩,⟨(R u7 Z1137 7),(R Z5423 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1974 u104 104),Z5976,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2873 u120 120) u127 127),(R (R Z7163 u104 104) u108 108),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z480,Z4746,Z480,Z480⟩,⟨(R Z1364 u11 11),(R Z5534 u93 93),(R Z1364 u11 11),(R Z1364 u11 11)⟩,⟨(R Z2214 u11 11),Z6368,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R u64 Z3217 64),(R Z7639 u108 108),(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨Z703,(R Z4963 u120 120),Z703,Z703⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z5651 u120 120) u127 127),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2412,Z6672,Z2412,Z2412⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3750,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1010 84),(R (R Z5311 u120 120) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1822,(R Z5810 u127 127),Z1822,Z1822⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6939 u80 80),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4392 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),Z5441,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),(R Z6044 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2950 121),(R Z7413 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u75 Z535 75),Z4832,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨Z1397,(R Z5570 u93 93),Z1397,Z1397⟩,⟨Z2250,Z6440,Z2250,Z2250⟩,⟨Z3318,Z7734,Z3318,Z3318⟩⟩,⟨⟨Z779,(R Z5001 u127 127),Z779,Z779⟩,⟨(R (R Z1655 u80 80) u128 128),Z5685,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6786 u80 80),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3547⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3818,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1047,Z5356,Z1047,Z1047⟩,⟨Z1871,(R Z5834 u127 127),Z1871,Z1871⟩,⟨Z2766,(R Z6997 u108 108),Z2766,Z2766⟩⟩,⟨⟨(R u7 Z344 7),Z4485,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1220 84),(R Z5491 u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2086 57),Z6130,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7474 u80 80) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u75 Z580 75),Z4862,(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1430,Z5601,Z1430,Z1430⟩,⟨Z2295,(R Z6516 u104 104),Z2295,Z2295⟩,⟨Z3375,(R Z7772 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z854 65),Z5029,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),(R (R Z5706 u120 120) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),Z6842,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3658,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z907,(R Z5221 u127 127),Z907,Z907⟩,⟨Z1758,Z5766,Z1758,Z1758⟩,⟨(R u116 Z2602 116),(R (R Z6874 u104 104) u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3875,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,Z5406,Z1108,Z1108⟩,⟨Z1928,Z5864,Z1928,Z1928⟩,⟨Z2838,Z7118,Z2838,Z2838⟩⟩,⟨⟨Z452,(R Z4720 u127 127),Z452,Z452⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5517 u93 93),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2180,(R Z6304 u80 80),Z2180,Z2180⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7592 u104 104),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z654,(R Z4895 u120 120),Z654,Z654⟩,⟨Z1553,Z5634,Z1553,Z1553⟩,⟨(R u126 Z2382 126),(R Z6612 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3449,(R Z7836 u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z997 84),Z5285,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1799,(R (R Z5787 u120 120) u127 127),Z1799,Z1799⟩,⟨(R u116 Z2649 116),(R Z6896 u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z296,Z4116,Z296,Z296⟩,⟨(R u7 Z1145 7),(R Z5427 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),Z5992,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2877 u127 127),(R Z7297 u80 80),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z484,Z4787,Z484,Z484⟩,⟨Z1372,(R (R Z5541 u93 93) u127 127),Z1372,Z1372⟩,⟨Z2232,Z6392,Z2232,Z2232⟩,⟨Z3231,(R Z7648 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z714 7),(R Z4972 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5662 u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2422,(R Z6692 u108 108),Z2422,Z2422⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3757,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5325,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1829,(R Z5816 u127 127),Z1829,Z1829⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6949,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4416 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1184,Z5454,Z1184,Z1184⟩,⟨(R Z2024 u104 104),Z6060,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2954 121),(R Z7437 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u79 79),Z4838,(R (R u75 (R Z544 u67 67) 75) u79 79),(R (R u75 (R Z544 u67 67) 75) u79 79)⟩,⟨Z1406,(R (R Z5578 u93 93) u120 120),Z1406,Z1406⟩,⟨Z2254,Z6460,Z2254,Z2254⟩,⟨Z3324,(R Z7743 u104 104),Z3324,Z3324⟩⟩,⟨⟨Z783,Z5012,Z783,Z783⟩,⟨Z1659,Z5691,Z1659,Z1659⟩,⟨Z2461,Z6799,Z2461,Z2461⟩,Z3564⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3824,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1070 u93 93),Z5363,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1888,(R Z5840 u120 120),Z1888,Z1888⟩,⟨Z2771,(R Z7018 u108 108),Z2771,Z2771⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4563,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1235,Z5497,Z1235,Z1235⟩,⟨(R u57 Z2102 57),(R Z6236 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3019 57),Z7502,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z606,(R Z4867 u127 127),Z606,Z606⟩,⟨(R u84 Z1437 84),Z5610,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6536,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3382,(R Z7783 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z882,Z5040,Z882,Z882⟩,⟨Z1724,Z5723,Z1724,Z1724⟩,⟨(R u121 Z2538 121),Z6848,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3670,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z915,(R (R Z5234 u93 93) u127 127),Z915,Z915⟩,⟨Z1762,(R Z5773 u127 127),Z1762,Z1762⟩,⟨Z2629,(R Z6880 u108 108),Z2629,Z2629⟩⟩,⟨⟨Z267,Z3997,Z267,Z267⟩,⟨Z1124,(R Z5412 u120 120),Z1124,Z1124⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5868 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2843,Z7130,Z2843,Z2843⟩⟩,⟨⟨Z461,(R (R Z4727 u120 120) u127 127),Z461,Z461⟩,⟨Z1331,(R Z5524 u93 93),Z1331,Z1331⟩,⟨Z2187,(R Z6322 u80 80),Z2187,Z2187⟩,⟨(R u126 Z3197 126),Z7597,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4902 u120 120) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1562,(R Z5640 u120 120),Z1562,Z1562⟩,⟨(R u126 Z2390 126),Z6632,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3458,(R (R Z7845 u104 104) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3726,Z35,Z35⟩,⟨(R u84 Z1001 84),Z5303,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1813 u67 67),Z5794,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2656,Z6918,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z304 7),Z4248,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),Z5431,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),Z6008,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 Z2898 64),Z7333,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z488,(R Z4796 u120 120),Z488,Z488⟩,⟨(R u75 Z1377 75),(R (R Z5556 u93 93) u120 120),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨(R Z2236 u108 108),Z6410,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7669 u108 108),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z759,Z4984,Z759,Z759⟩,⟨(R u64 Z1615 64),Z5670,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2427,Z6738,Z2427,Z2427⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,Z5343,Z1023,Z1023⟩,⟨(R Z1839 u52 52),(R Z5820 u120 120),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2735,Z6972,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z336 7),Z4441,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1203 u20 20),Z5467,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2044,Z6080,Z2044,Z2044⟩,⟨(R u121 Z2958 121),(R (R Z7449 u80 80) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z559,Z4843,Z559,Z559⟩,⟨(R Z1419 u20 20),(R (R Z5584 u93 93) u120 120),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2258,(R Z6476 u104 104),Z2258,Z2258⟩,⟨Z3351,(R Z7754 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z817 1),(R Z5018 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),(R Z5697 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,Z6811,Z2472,Z2472⟩,Z3570⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3835,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1075 u93 93),Z5377,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1897,(R Z5846 u127 127),Z1897,Z1897⟩,⟨(R u126 Z2815 126),(R Z7064 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4640 u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1245 57),(R Z5503 u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2119 121),Z6252,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),(R Z7526 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z618,Z4874,Z618,Z618⟩,⟨Z1459,Z5617,Z1459,Z1459⟩,⟨Z2330,(R Z6552 u104 104),Z2330,Z2330⟩,⟨Z3388,(R Z7799 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u84 Z891 84),Z5047,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1734,Z5741,Z1734,Z1734⟩,⟨(R u121 Z2547 121),(R Z6858 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),Z5248,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1767,Z5779,Z1767,Z1767⟩,⟨(R Z2634 u52 52),Z6888,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z271,Z4044,Z271,Z271⟩,⟨Z1128,(R Z5417 u127 127),Z1128,Z1128⟩,⟨Z1969,(R (R Z5872 u120 120) u127 127),Z1969,Z1969⟩,⟨Z2851,Z7145,Z2851,Z2851⟩⟩,⟨⟨Z470,Z4739,Z470,Z470⟩,⟨Z1339,(R (R Z5529 u93 93) u120 120),Z1339,Z1339⟩,⟨Z2200,(R Z6340 u80 80),Z2200,Z2200⟩,⟨(R u126 Z3207 126),(R Z7618 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z699 u80 80),Z4947,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1577,(R Z5646 u127 127),Z1577,Z1577⟩,⟨Z2401,Z6652,Z2401,Z2401⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5307 u120 120),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1817 u67 67),(R Z5804 u120 120),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2665,(R Z6932 u80 80),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z314 7),Z4276,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),Z5437,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),Z6028,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),Z7361,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z492,(R Z4810 u120 120),Z492,Z492⟩,⟨(R u75 Z1387 75),(R Z5562 u93 93),(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨Z2246,Z6424,Z2246,Z2246⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7705,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z771,(R Z4990 u127 127),Z771,Z771⟩,⟨(R u64 Z1626 64),(R Z5677 u120 120),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2438,(R Z6779 u80 80),Z2438,Z2438⟩,Z3531⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3786,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1038,(R Z5349 u120 120),Z1038,Z1038⟩,⟨Z1848,(R Z5829 u120 120),Z1848,Z1848⟩,⟨(R (R Z2744 u54 54) u61 61),Z6993,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4464,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1207 u20 20),Z5479,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2054,Z6108,Z2054,Z2054⟩,⟨(R u121 Z2962 121),(R (R Z7463 u80 80) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z565,Z4849,Z565,Z565⟩,⟨Z1426,Z5591,Z1426,Z1426⟩,⟨Z2262,Z6496,Z2262,Z2262⟩,⟨Z3357,(R Z7763 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z845 65),Z5025,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),(R Z5702 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),Z6822,(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128)⟩,Z3589⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3854,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1082,(R Z5387 u120 120),Z1082,Z1082⟩,⟨Z1914,(R Z5852 u127 127),Z1914,Z1914⟩,⟨Z2825,(R Z7074 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z421 65),Z4668,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R Z5508 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),Z6268,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),(R Z7542 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z625,(R Z4882 u127 127),Z625,Z625⟩,⟨(R (R Z1472 u30 30) u61 61),Z5626,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2339,Z6568,Z2339,Z2339⟩,⟨Z3413,(R Z7809 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z897,(R Z5053 u127 127),Z897,Z897⟩,⟨Z1744,(R Z5750 u120 120),Z1744,Z1744⟩,⟨Z2556,Z6863,Z2556,Z2556⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z904 84),Z5218,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1755,Z5759,Z1755,Z1755⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6869 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3864,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,Z5401,Z1103,Z1103⟩,⟨Z1923,(R (R Z5861 u120 120) u127 127),Z1923,Z1923⟩,⟨Z2834,Z7097,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z430 65),(R Z4707 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1296,(R Z5514 u93 93),Z1296,Z1296⟩,⟨(R (R Z2161 u46 46) u58 58),Z6292,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),Z7589,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4891 u120 120),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u126 Z1545 126),(R Z5631 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2347,Z6592,Z2347,Z2347⟩,⟨Z3443,(R (R Z7823 u104 104) u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3708,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z948 84),Z5275,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1790,Z5784,Z1790,Z1790⟩,⟨(R u116 Z2645 116),Z6893,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z293,Z4084,Z293,Z293⟩,⟨(R u7 Z1139 7),(R Z5424 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1975,Z5980,Z1975,Z1975⟩,⟨(R Z2874 u120 120),(R Z7167 u108 108),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z481,(R Z4748 u120 120),Z481,Z481⟩,⟨(R Z1365 u11 11),(R Z5537 u93 93),(R Z1365 u11 11),(R Z1365 u11 11)⟩,⟨Z2226,Z6376,Z2226,Z2226⟩,⟨(R u64 Z3219 64),Z7644,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z704 u80 80),(R Z4965 u127 127),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5652 u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2413,(R (R Z6676 u104 104) u108 108),Z2413,Z2413⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3753,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5312 u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1823,(R Z5813 u127 127),Z1823,Z1823⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z6941 u80 80) u104 104),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4405 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R Z5442 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2021 71),Z6048,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2951 121),(R Z7416 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u79 79),(R Z4835 u120 120),(R (R u75 (R Z540 u67 67) 75) u79 79),(R (R u75 (R Z540 u67 67) 75) u79 79)⟩,⟨Z1398,(R (R Z5571 u93 93) u127 127),Z1398,Z1398⟩,⟨Z2251,Z6448,Z2251,Z2251⟩,⟨Z3319,(R Z7737 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z780,Z5002,Z780,Z780⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5686 u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6787 u80 80),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3548⟩⟩,⟨⟨⟨Z163,Z3821,Z163,Z163⟩,⟨Z1049,(R Z5360 u120 120),Z1049,Z1049⟩,⟨Z1876,(R Z5835 u120 120),Z1876,Z1876⟩,⟨Z2767,Z7000,Z2767,Z2767⟩⟩,⟨⟨(R u71 Z361 71),Z4488,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1222,Z5492,Z1222,Z1222⟩,⟨(R u57 Z2089 57),Z6132,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7478 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4863,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u84 Z1431 84),(R Z5605 u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2308,(R Z6520 u108 108),Z2308,Z2308⟩,⟨Z3376,Z7775,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z856 65),Z5034,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,(R Z5707 u127 127),Z1712,Z1712⟩,⟨(R u57 Z2515 57),(R Z6843 u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3661,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z908,(R Z5222 u93 93),Z908,Z908⟩,⟨Z1759,Z5769,Z1759,Z1759⟩,⟨Z2611,(R Z6875 u104 104),Z2611,Z2611⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨Z1114,(R Z5407 u127 127),Z1114,Z1114⟩,⟨Z1931,(R Z5865 u127 127),Z1931,Z1931⟩,⟨Z2839,(R Z7124 u108 108),Z2839,Z2839⟩⟩,⟨⟨Z453,(R Z4721 u120 120),Z453,Z453⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5518 u93 93) u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2183 u108 108),(R Z6308 u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7593 u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z657,(R Z4897 u127 127),Z657,Z657⟩,⟨Z1554,(R Z5635 u120 120),Z1554,Z1554⟩,⟨(R u126 Z2384 126),(R Z6616 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3451,(R Z7837 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z998 84),Z5288,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1802,(R Z5788 u127 127),Z1802,Z1802⟩,⟨Z2651,(R Z6897 u108 108),Z2651,Z2651⟩⟩,⟨⟨Z297,(R Z4120 u127 127),Z297,Z297⟩,⟨(R u7 Z1146 7),(R (R Z5428 u93 93) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),Z5996,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u64 Z2886 64),(R Z7299 u80 80),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z485,Z4790,Z485,Z485⟩,⟨(R u75 Z1373 75),(R Z5544 u93 93),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u75 Z2233 75),Z6400,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7656 u108 108),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4978 u93 93) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,Z5663,Z1606,Z1606⟩,⟨Z2423,(R Z6700 u108 108),Z2423,Z2423⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5326 u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1831,Z5817,Z1831,Z1831⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6951,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),Z4421,(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨Z1191,(R Z5461 u120 120),Z1191,Z1191⟩,⟨Z2036,Z6064,Z2036,Z2036⟩,⟨(R u121 Z2955 121),(R Z7446 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R u75 (R Z545 u67 67) 75) u79 79),Z4839,(R (R u75 (R Z545 u67 67) 75) u79 79),(R (R u75 (R Z545 u67 67) 75) u79 79)⟩,⟨Z1407,(R (R Z5580 u93 93) u127 127),Z1407,Z1407⟩,⟨Z2255,Z6464,Z2255,Z2255⟩,⟨Z3325,(R Z7744 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z784,Z5014,Z784,Z784⟩,⟨(R u1 Z1663 1),(R Z5692 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2462 64),(R Z6801 u104 104),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3566⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3825,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1072,(R Z5370 u120 120),Z1072,Z1072⟩,⟨Z1893,Z5841,Z1893,Z1893⟩,⟨(R u126 Z2803 126),Z7054,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z387,Z4584,Z387,Z387⟩,⟨(R u57 Z1239 57),(R Z5498 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2112 121),Z6240,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3020 57),(R Z7508 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z609,Z4869,Z609,Z609⟩,⟨(R u84 Z1438 84),(R Z5614 u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6542,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3384,(R (R Z7787 u104 104) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z884,(R Z5041 u127 127),Z884,Z884⟩,⟨Z1726,(R Z5731 u127 127),Z1726,Z1726⟩,⟨(R u121 Z2541 121),Z6849,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,Z5243,Z917,Z917⟩,⟨Z1763,(R Z5776 u120 120),Z1763,Z1763⟩,⟨Z2630,Z6885,Z2630,Z2630⟩⟩,⟨⟨Z268,Z4012,Z268,Z268⟩,⟨Z1125,(R Z5414 u127 127),Z1125,Z1125⟩,⟨Z1955,(R Z5869 u120 120),Z1955,Z1955⟩,⟨Z2848,(R Z7132 u104 104),Z2848,Z2848⟩⟩,⟨⟨Z462,(R (R Z4728 u120 120) u127 127),Z462,Z462⟩,⟨Z1336,(R Z5525 u93 93),Z1336,Z1336⟩,⟨(R Z2188 u108 108),(R Z6324 u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3198 126),Z7605,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4903 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1566,Z5641,Z1566,Z1566⟩,⟨(R u126 Z2391 126),(R Z6636 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3469,(R Z7850 u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3727,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1002 84),(R Z5304 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1814 u67 67),(R Z5799 u120 120),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2657,Z6922,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z306 7),(R Z4249 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),Z5433,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),(R Z6012 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),Z7342,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z489,Z4797,Z489,Z489⟩,⟨(R u75 Z1379 75),(R (R Z5558 u93 93) u127 127),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2243,Z6412,Z2243,Z2243⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7693 u108 108),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z761,Z4987,Z761,Z761⟩,⟨(R u64 Z1616 64),(R Z5671 u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2428,Z6741,Z2428,Z2428⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,Z5345,Z1025,Z1025⟩,⟨(R Z1842 u52 52),Z5821,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2738,(R Z6978 u108 108),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z337 7),Z4443,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1204 u20 20),(R Z5470 u120 120),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2047,(R Z6084 u104 104),Z2047,Z2047⟩,⟨(R u121 Z2959 121),(R Z7452 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z561,(R Z4846 u120 120),Z561,Z561⟩,⟨Z1421,(R (R (R Z5585 u93 93) u120 120) u127 127),Z1421,Z1421⟩,⟨Z2259,(R Z6480 u108 108),Z2259,Z2259⟩,⟨Z3352,(R Z7755 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z823 1),Z5019,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),Z5698,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z6812,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,Z3572⟩⟩,⟨⟨⟨Z185,Z3839,Z185,Z185⟩,⟨Z1076,(R Z5379 u120 120),Z1076,Z1076⟩,⟨Z1900,(R Z5847 u120 120),Z1900,Z1900⟩,⟨(R u126 Z2816 126),Z7067,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z410 u11 11),Z4644,(R Z410 u11 11),(R Z410 u11 11)⟩,⟨(R u57 Z1248 57),(R Z5505 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2121 121),Z6256,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3030 57),(R Z7527 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z620,(R Z4875 u127 127),Z620,Z620⟩,⟨Z1461,(R Z5622 u120 120),Z1461,Z1461⟩,⟨Z2332,(R Z6554 u108 108),Z2332,Z2332⟩,⟨Z3390,Z7800,Z3390,Z3390⟩⟩,⟨⟨(R u84 Z892 84),(R Z5048 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1738,(R Z5744 u120 120),Z1738,Z1738⟩,⟨(R u121 Z2548 121),(R Z6859 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z941 u20 20),(R Z5255 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1773,(R Z5780 u120 120),Z1773,Z1773⟩,⟨(R Z2637 u52 52),Z6889,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z287,(R Z4048 u127 127),Z287,Z287⟩,⟨Z1129,(R Z5418 u93 93),Z1129,Z1129⟩,⟨(R Z1971 u104 104),Z5956,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2863,(R Z7148 u108 108),Z2863,Z2863⟩⟩,⟨⟨Z472,Z4741,Z472,Z472⟩,⟨Z1340,(R Z5530 u93 93),Z1340,Z1340⟩,⟨Z2210,(R Z6348 u80 80),Z2210,Z2210⟩,⟨(R u126 Z3208 126),(R Z7619 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z700 u80 80),(R Z4949 u120 120),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1578,(R Z5647 u120 120),Z1578,Z1578⟩,⟨Z2402,(R Z6656 u104 104),Z2402,Z2402⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1007 84),Z5308,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1818,(R Z5806 u127 127),Z1818,Z1818⟩,⟨(R u116 Z2694 116),(R Z6933 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4308,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),Z5438,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),Z6030,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),(R Z7379 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u75 Z522 75),(R Z4812 u127 127),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1389,(R (R Z5563 u93 93) u120 120),Z1389,Z1389⟩,⟨Z2247,Z6428,Z2247,Z2247⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7708 u108 108),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z774,Z4992,Z774,Z774⟩,⟨Z1634,Z5678,Z1634,Z1634⟩,⟨(R Z2449 u79 79),(R Z6780 u80 80),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3534⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3801,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,Z5350,Z1041,Z1041⟩,⟨(R u116 Z1854 116),(R Z5831 u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2757,Z6994,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z341 7),(R Z4467 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1209 84),(R Z5480 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2055,Z6116,Z2055,Z2055⟩,⟨(R u121 Z2963 121),(R Z7468 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z566,Z4857,Z566,Z566⟩,⟨Z1427,(R Z5595 u120 120),Z1427,Z1427⟩,⟨Z2264,Z6500,Z2264,Z2264⟩,⟨Z3359,(R Z7765 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z847 65),(R Z5026 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),Z5703,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128),Z6832,(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128)⟩,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3858,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R Z5389 u127 127),Z1088,Z1088⟩,⟨Z1919,(R Z5854 u120 120),Z1919,Z1919⟩,⟨Z2826,(R (R Z7078 u80 80) u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z422 65),(R Z4684 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R Z5509 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,Z6272,Z2136,Z2136⟩,⟨(R u121 Z3046 121),(R Z7548 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z632,Z4884,Z632,Z632⟩,⟨(R u126 Z1539 126),Z5627,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2342,Z6572,Z2342,Z2342⟩,⟨Z3415,(R Z7812 u108 108),Z3415,Z3415⟩⟩,⟨⟨Z899,(R Z5054 u120 120),Z899,Z899⟩,⟨Z1746,(R (R Z5751 u120 120) u127 127),Z1746,Z1746⟩,⟨Z2560,(R Z6864 u104 104),Z2560,Z2560⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3653,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z905 84),(R Z5219 u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1756,(R Z5760 u127 127),Z1756,Z1756⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6870 u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3866,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1104,(R Z5402 u127 127),Z1104,Z1104⟩,⟨Z1924,(R Z5862 u127 127),Z1924,Z1924⟩,⟨Z2836,(R Z7103 u108 108),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z431 65),(R Z4709 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5515 u93 93),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6296 u80 80),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),Z7590,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z652,Z4892,Z652,Z652⟩,⟨(R u126 Z1546 126),Z5632,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2377 126),Z6600,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3446,(R Z7824 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z952 84),(R Z5282 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1791,(R Z5785 u127 127),Z1791,Z1791⟩,⟨(R u116 Z2646 116),Z6894,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z294,Z4108,Z294,Z294⟩,⟨(R u7 Z1141 7),(R Z5425 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1976 u104 104),Z5984,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7169 u108 108),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z482,Z4749,Z482,Z482⟩,⟨Z1368,(R Z5538 u93 93),Z1368,Z1368⟩,⟨(R u75 Z2228 75),Z6380,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u64 Z3220 64),Z7645,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4968 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5660 u120 120),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2418,(R Z6680 u104 104),Z2418,Z2418⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5314,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1825,(R Z5814 u120 120),Z1825,Z1825⟩,⟨(R u116 Z2706 116),(R (R Z6942 u80 80) u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4407 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1177,(R Z5451 u120 120),Z1177,Z1177⟩,⟨(R u71 Z2022 71),Z6052,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2952 121),(R Z7417 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u79 79),Z4836,(R (R u75 (R Z541 u67 67) 75) u79 79),(R (R u75 (R Z541 u67 67) 75) u79 79)⟩,⟨Z1400,(R (R Z5576 u93 93) u127 127),Z1400,Z1400⟩,⟨Z2252,Z6452,Z2252,Z2252⟩,⟨Z3320,Z7741,Z3320,Z3320⟩⟩,⟨⟨Z781,Z5008,Z781,Z781⟩,⟨(R (R Z1657 u80 80) u128 128),Z5688,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2454,(R (R Z6788 u80 80) u104 104),Z2454,Z2454⟩,Z3550⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3822,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1053,Z5361,Z1053,Z1053⟩,⟨Z1879,(R (R Z5836 u120 120) u127 127),Z1879,Z1879⟩,⟨Z2769,Z7001,Z2769,Z2769⟩⟩,⟨⟨(R u71 Z363 71),Z4532,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1225 84),(R Z5493 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2095 57),(R Z6152 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7482 u80 80) u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z599,(R Z4865 u120 120),Z599,Z599⟩,⟨(R u84 Z1435 84),Z5608,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2310,Z6524,Z2310,Z2310⟩,⟨Z3378,(R Z7777 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z859,(R Z5035 u127 127),Z859,Z859⟩,⟨Z1715,(R Z5714 u120 120),Z1715,Z1715⟩,⟨(R u57 Z2518 57),(R Z6844 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z909,(R Z5227 u93 93),Z909,Z909⟩,⟨Z1760,(R Z5771 u120 120),Z1760,Z1760⟩,⟨Z2613,(R Z6877 u104 104),Z2613,Z2613⟩⟩,⟨⟨Z262,Z3976,Z262,Z262⟩,⟨Z1121,(R Z5409 u120 120),Z1121,Z1121⟩,⟨Z1937,(R Z5866 u120 120),Z1937,Z1937⟩,⟨Z2840,Z7128,Z2840,Z2840⟩⟩,⟨⟨Z456,(R Z4723 u120 120),Z456,Z456⟩,⟨Z1319,(R Z5519 u93 93),Z1319,Z1319⟩,⟨(R Z2185 u108 108),(R Z6312 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7594,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z663,Z4899,Z663,Z663⟩,⟨Z1557,Z5636,Z1557,Z1557⟩,⟨(R u126 Z2386 126),Z6620,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3454,(R Z7839 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z999 84),(R Z5295 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1805,Z5789,Z1805,Z1805⟩,⟨Z2652,Z6898,Z2652,Z2652⟩⟩,⟨⟨Z298,Z4212,Z298,Z298⟩,⟨(R u7 Z1148 7),(R Z5429 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),Z6000,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u64 Z2887 64),(R (R Z7303 u80 80) u108 108),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z486,Z4793,Z486,Z486⟩,⟨Z1374,(R Z5547 u93 93),Z1374,Z1374⟩,⟨(R u75 Z2234 75),Z6404,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7660,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4979,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1611,Z5665,Z1611,Z1611⟩,⟨Z2425,Z6708,Z2425,Z2425⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3775,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5339 u93 93) u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1833,Z5818,Z1833,Z1833⟩,⟨(R (R u116 Z2713 116) u120 120),(R Z6955 u108 108),(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩⟩,⟨⟨Z334,Z4437,Z334,Z334⟩,⟨Z1197,(R Z5463 u127 127),Z1197,Z1197⟩,⟨Z2041,Z6068,Z2041,Z2041⟩,⟨(R u121 Z2956 121),(R Z7447 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z546,Z4840,Z546,Z546⟩,⟨Z1410,(R (R Z5581 u93 93) u120 120),Z1410,Z1410⟩,⟨Z2256,Z6468,Z2256,Z2256⟩,⟨Z3326,(R Z7749 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z811,Z5015,Z811,Z811⟩,⟨(R u1 Z1666 1),(R Z5695 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,Z6808,Z2463,Z2463⟩,Z3568⟩⟩,⟨⟨⟨Z182,Z3830,Z182,Z182⟩,⟨(R Z1073 u93 93),(R Z5372 u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1894,(R Z5842 u127 127),Z1894,Z1894⟩,⟨(R u126 Z2806 126),Z7058,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4631,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R Z5500 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2115 121),Z6244,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),Z7512,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z612,Z4872,Z612,Z612⟩,⟨Z1439,Z5615,Z1439,Z1439⟩,⟨(R (R Z2320 u46 46) u61 61),Z6544,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3385,(R Z7793 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R Z885 u20 20),(R Z5044 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1728,Z5736,Z1728,Z1728⟩,⟨(R u121 Z2542 121),(R Z6852 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3689,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z935,(R Z5244 u120 120),Z935,Z935⟩,⟨Z1764,Z5777,Z1764,Z1764⟩,⟨Z2632,(R Z6886 u80 80),Z2632,Z2632⟩⟩,⟨⟨Z269,Z4021,Z269,Z269⟩,⟨Z1126,(R Z5415 u120 120),Z1126,Z1126⟩,⟨Z1957,(R (R Z5870 u120 120) u127 127),Z1957,Z1957⟩,⟨Z2849,(R Z7133 u108 108),Z2849,Z2849⟩⟩,⟨⟨Z464,(R Z4731 u127 127),Z464,Z464⟩,⟨Z1337,(R Z5527 u93 93),Z1337,Z1337⟩,⟨Z2189,(R Z6328 u80 80),Z2189,Z2189⟩,⟨(R u126 Z3199 126),(R Z7608 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z683,Z4940,Z683,Z683⟩,⟨Z1569,(R Z5642 u127 127),Z1569,Z1569⟩,⟨(R u126 Z2393 126),(R Z6640 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5305,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1815 u67 67),Z5800,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2658,Z6924,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z309 7),(R Z4252 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),Z5435,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),(R Z6016 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),Z7355,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z490,(R Z4798 u127 127),Z490,Z490⟩,⟨(R u75 Z1384 75),(R Z5559 u93 93),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2244,Z6416,Z2244,Z2244⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7696,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z768,(R Z4988 u120 120),Z768,Z768⟩,⟨Z1623,Z5672,Z1623,Z1623⟩,⟨Z2429,(R Z6744 u108 108),Z2429,Z2429⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1028,Z5346,Z1028,Z1028⟩,⟨(R Z1843 u52 52),(R Z5822 u127 127),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6982,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4455,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u20 20),(R Z5472 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2052,Z6092,Z2052,Z2052⟩,⟨(R u121 Z2960 121),(R Z7454 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z563,Z4847,Z563,Z563⟩,⟨Z1423,(R (R Z5586 u93 93) u127 127),Z1423,Z1423⟩,⟨Z2260,Z6484,Z2260,Z2260⟩,⟨Z3353,(R (R Z7759 u104 104) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z825 1),(R Z5020 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1694 65),(R Z5699 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),(R Z6813 u104 104),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,Z3581⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3840,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1077,Z5380,Z1077,Z1077⟩,⟨Z1903,(R Z5850 u120 120),Z1903,Z1903⟩,⟨(R u126 Z2818 126),(R Z7068 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4648 u127 127),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u121 Z1265 121),(R Z5506 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2125 121),Z6260,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3031 57),Z7530,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z621,Z4876,Z621,Z621⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5624 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2334,(R Z6556 u108 108),Z2334,Z2334⟩,⟨Z3410,Z7802,Z3410,Z3410⟩⟩,⟨⟨(R u84 Z894 84),(R Z5050 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1740,Z5745,Z1740,Z1740⟩,⟨(R u121 Z2550 121),Z6860,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z942 u20 20),Z5256,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1779,Z5781,Z1779,Z1779⟩,⟨(R u116 Z2640 116),Z6890,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z289,Z4056,Z289,Z289⟩,⟨(R u7 Z1132 7),(R Z5419 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1972 u104 104),Z5968,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2864,(R Z7154 u108 108),Z2864,Z2864⟩⟩,⟨⟨Z473,Z4742,Z473,Z473⟩,⟨Z1341,(R (R Z5531 u93 93) u127 127),Z1341,Z1341⟩,⟨(R Z2212 u11 11),Z6352,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u126 Z3209 126),(R (R Z7623 u104 104) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z701 u80 80),Z4950,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1579,(R Z5649 u127 127),Z1579,Z1579⟩,⟨Z2404,(R Z6660 u108 108),Z2404,Z2404⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1008 84),(R Z5309 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1819,(R Z5808 u120 120),Z1819,Z1819⟩,⟨(R u116 Z2695 116),(R Z6936 u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4312 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),Z5439,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),Z6032,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7404 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u75 Z523 75),(R Z4819 u93 93),(R u75 Z523 75),(R u75 Z523 75)⟩,⟨Z1394,(R (R Z5565 u93 93) u127 127),Z1394,Z1394⟩,⟨Z2248,(R Z6432 u104 104),Z2248,Z2248⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7714 u108 108),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z775,(R Z4999 u120 120),Z775,Z775⟩,⟨Z1637,(R Z5679 u127 127),Z1637,Z1637⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6783 u80 80),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3803,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R Z5351 u127 127),Z1044,Z1044⟩,⟨(R u116 Z1860 116),(R Z5832 u120 120),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2758,Z6995,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z342 7),(R Z4468 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1213 84),(R Z5487 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2056,Z6124,Z2056,Z2056⟩,⟨(R u121 Z2964 121),(R (R Z7469 u80 80) u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u75 Z574 75),Z4859,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R u84 Z1428 84),(R Z5597 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2267,Z6508,Z2267,Z2267⟩,⟨Z3372,Z7769,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z849 65),Z5027,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),(R Z5704 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,Z6840,Z2507,Z2507⟩,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3859,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5393,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1920,(R Z5856 u127 127),Z1920,Z1920⟩,⟨Z2827,(R Z7081 u80 80),Z2827,Z2827⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4688,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u121 Z1277 121),(R Z5511 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2151,(R Z6276 u104 104),Z2151,Z2151⟩,⟨(R u121 Z3047 121),Z7568,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4886 u120 120),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u126 Z1541 126),Z5628,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2344,Z6576,Z2344,Z2344⟩,⟨Z3417,(R Z7814 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u84 Z901 84),(R (R Z5055 u120 120) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1749,(R Z5752 u127 127),Z1749,Z1749⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6865 u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35114 ok35114)
