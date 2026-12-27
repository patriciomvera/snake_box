import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s18871 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412679166894570913844) (lf 155653) (lf 155653)) (node (lf 11215908654132681342992) (lf 891787499989942280) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 69825364418639) (lf 3309867)) (node (node (lf 1812111379) (lf 9372026958916594040896) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 828753600967917590) (lf 16711622839) (lf 16711622839)) (lf 66528037642341) (lf 3391851)) (node (node (lf 828746454143238280) (lf 1103458883646619656) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15235326147) (lf 1071953475720118320) (lf 15235326147) (lf 15235326147)) (lf 974899) (lf 7896071238244798824472)) (node (node (lf 1324087980348203042) (lf 1103486374122078256) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 1486246156383641666) (lf 140754603065534) (lf 1753174))) (node (node (node (lf 2483101701) (lf 8486367065097252634678) (lf 2483101701) (lf 2483101701)) (node (lf 12282405043) (lf 7305577262904345001996) (lf 12282405043) (lf 12282405043)) (lf 15369789635) (lf 3522871)) (node (node (lf 3556941829) (lf 9371972920119112007752) (lf 3556941829) (lf 3556941829)) (node (lf 855787295844155546) (lf 855785095008075808) (lf 855787295844155546) (lf 855787295844155546)) (lf 16175177963) (lf 3449251)) (node (node (lf 1318945) (lf 1103475376589717516) (lf 1318945) (lf 1318945)) (node (lf 125357547602052) (lf 7674737351848366751806) (lf 125357547602052) (lf 125357547602052)) (lf 2007269) (lf 8634040080386325397528)) (node (node (lf 12416589961) (lf 134702925856830) (lf 12416589961) (lf 12416589961)) (lf 1728595) (lf 3482023) (lf 136355146301546))) (node (node (node (lf 7231862348606289805445) (lf 9372062982216054931510) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716973740181) (lf 855785093665898508) (lf 101716973740181) (lf 101716973740181)) (lf 1099004218327990436) (lf 3162439)) (node (node (lf 100615582834835) (lf 131956831289446) (lf 100615582834835) (lf 100615582834835)) (node (lf 69823216672815) (lf 8781505953182282924068) (lf 69823216672815) (lf 69823216672815)) (lf 69826438324271) (lf 1245208)) (node (node (lf 11476967587) (lf 1103489670777962516) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 1071965570348073030) (lf 1646665) (lf 1646665)) (lf 16712130743) (lf 136350985551916)) (node (node (lf 1053944578930204834) (lf 16442523736) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1531272257321074708) (lf 3244303) (lf 7896107278036934131756))) (node (node (node (lf 1409165) (lf 9371981919621785370682) (lf 1409165) (lf 1409165)) (node (lf 11437512780695877238806) (lf 792714904183635988) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 127008828350631) (lf 3424599)) (node (node (lf 48930482233365) (lf 8855473108646722584676) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115557105825) (lf 1071947978162028582) (lf 106115557105825) (lf 106115557105825)) (lf 62129856913457) (lf 7379508360984463310872)) (node (node (lf 12148056227) (lf 134702523777060) (lf 12148056227) (lf 12148056227)) (lf 57729259970569) (lf 140754200461496) (lf 139650191573046)) (node (node (lf 8707709974640019669132) (lf 747672311913824264) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 5973401673) (lf 3293467) (lf 100067638165556)))) (node (node (node (node (lf 548899) (lf 8855464075059188760628) (lf 548899) (lf 548899)) (node (lf 16174686381) (lf 74773770731528) (lf 16174686381) (lf 16174686381)) (lf 2097360) (lf 3211569)) (node (node (lf 5570256915) (lf 126457259802696) (lf 5570256915) (lf 5570256915)) (node (lf 16711622837) (lf 101165136805910) (lf 16711622837) (lf 16711622837)) (lf 13282160193960349040712) (lf 3309935)) (node (node (lf 18924920850) (lf 1103472077786349576) (lf 18924920850) (lf 18924920850)) (node (lf 15235375299) (lf 104465953390654) (lf 15235375299) (lf 15235375299)) (lf 2023669) (lf 9371810764144247308312)) (node (node (lf 15503515811) (lf 134701986283568) (lf 15503515811) (lf 15503515811)) (lf 5436465223) (lf 17249018097) (lf 1966192))) (node (node (node (lf 4630683653) (lf 126456051843126) (lf 4630683653) (lf 4630683653)) (node (lf 12550856883) (lf 666609716973174796) (lf 12550856883) (lf 12550856883)) (lf 15504007331) (lf 3473723)) (node (node (lf 83572884127876) (lf 9150639012831959007304) (lf 83572884127876) (lf 83572884127876)) (node (lf 12685107381) (lf 87967910264864) (lf 12685107381) (lf 12685107381)) (lf 16175177901) (lf 3187075)) (node (node (lf 1297071879269580816) (lf 1103490769752735756) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 56630687948871) (lf 936853183077679166) (lf 56630687948871) (lf 56630687948871)) (lf 8121147495) (lf 8486529178191163850776)) (node (node (lf 101166211170440) (lf 134703328460868) (lf 101166211170440) (lf 101166211170440)) (lf 5839151123) (lf 3178761) (lf 6863008545114027376684))) (node (node (node (lf 9740205143287027277828) (lf 8633941019886220738618) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 101716973625493) (lf 855760901994168332) (lf 101716973625493) (lf 101716973625493)) (lf 61029942616163) (lf 3342663)) (node (node (lf 12282159251) (lf 139653681234026) (lf 12282159251) (lf 12282159251)) (node (lf 12953575611) (lf 909828290939273254) (lf 12953575611) (lf 12953575611)) (lf 110621361578709332299202606) (lf 128653061865496)) (node (node (lf 12013887651) (lf 1103512760522489876) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 130849266532446) (lf 40136939708425) (lf 40136939708425)) (lf 16577781975) (lf 1474612)) (node (node (lf 26941055131661) (lf 5460866824533992112136) (lf 26941055131661) (lf 26941055131661)) (lf 48934106488855) (lf 3195157) (lf 117659287601196))) (node (node (node (lf 148439304618000) (lf 117660629778496) (lf 148439304618000) (lf 148439304618000)) (node (lf 7010591510958326464662) (lf 101165002719252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 135805189808295) (lf 3277151)) (node (node (lf 10330573011789929414664) (lf 9150639028225121796196) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9445602264933595545760) (lf 101166478983210) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1657386792662138928) (lf 7896026202248525037592)) (node (node (lf 12148121765) (lf 134701180977188) (lf 12148121765) (lf 12148121765)) (lf 57730333745161) (lf 2007277) (lf 139650460008506)) (node (node (lf 4228259887) (lf 7231979435594699227144) (lf 4228259887) (lf 4228259887)) (lf 48934106505241) (lf 3277089) (lf 7379562419573154644020)))) (node (node (node (node (lf 1597573) (lf 9150620987438333214772) (lf 1597573) (lf 1597573)) (node (lf 1466419) (lf 5903624713299868942348) (lf 1466419) (lf 1466419)) (lf 17181573280) (lf 3391797)) (node (node (lf 14161191059) (lf 8634040106774604464200) (lf 14161191059) (lf 14161191059)) (node (lf 9150449853405433594008) (lf 82470352125974) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1630363545429098570) (lf 3482023)) (node (node (lf 1532059) (lf 1103489669972656136) (lf 1532059) (lf 1532059)) (node (lf 6778593349) (lf 108863999901766) (lf 6778593349) (lf 6778593349)) (lf 2023651) (lf 9150485864056349065240)) (node (node (lf 12416508069) (lf 134703463465030) (lf 12416508069) (lf 12416508069)) (lf 6375989319) (lf 2105537) (lf 131955757547606))) (node (node (node (lf 11074084997) (lf 139650191573046) (lf 11074084997) (lf 11074084997)) (node (lf 12550824083) (lf 738667310608580620) (lf 12550824083) (lf 12550824083)) (lf 1876069) (lf 3375425)) (node (node (lf 98966248267908) (lf 126458199326806) (lf 98966248267908) (lf 98966248267908)) (node (lf 12685058221) (lf 7010555471708161441828) (lf 12685058221) (lf 12685058221)) (lf 62129856929895) (lf 3383707)) (node (node (lf 12953329817) (lf 134699570495500) (lf 12953329817) (lf 12953329817)) (node (lf 127007083520195) (lf 891820484265033796) (lf 127007083520195) (lf 127007083520195)) (lf 8523800663) (lf 8855473066865280729112)) (node (node (lf 58827831877675) (lf 134703462678598) (lf 58827831877675) (lf 58827831877675)) (lf 1728707) (lf 3293449) (lf 9371765739143089799212))) (node (node (node (lf 10268778629) (lf 126456320278586) (lf 10268778629) (lf 10268778629)) (node (lf 9002839869819446395028) (lf 675621314945531924) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 61029808365607) (lf 3211601)) (node (node (lf 1253401) (lf 8855464093750886432854) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 101166210678822) (lf 17114325179) (lf 17114325179)) (lf 140203773485287) (lf 7084324427007554584600)) (node (node (lf 29140078338083) (lf 1103486372377247766) (lf 29140078338083) (lf 29140078338083)) (lf 57730333745223) (lf 66528440295513) (lf 136351522422836)) (node (node (lf 97318390292645) (lf 828744803935240200) (lf 97318390292645) (lf 97318390292645)) (lf 103367511432038939215151126) (lf 3293463) (lf 9150548925446248644652))) (node (node (node (lf 5435957261) (lf 136352327729216) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651826838) (lf 936830092259754004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1108012517094375590) (lf 3375461)) (node (node (lf 101715094462601) (lf 9372063007504822370404) (lf 101715094462601) (lf 101715094462601)) (node (lf 1597507) (lf 855777394668585002) (lf 1597507) (lf 1597507)) (lf 132507057660081) (lf 9150404799263056248856)) (node (node (lf 15369412773) (lf 134701315194918) (lf 15369412773) (lf 15369412773)) (lf 114912455598217) (lf 2089087) (lf 131954281152576)) (node (node (lf 7449468967) (lf 855758702970912776) (lf 7449468967) (lf 7449468967)) (lf 8120901657) (lf 3162407) (lf 9150485879449511854132)))) (node (node (node (node (lf 106663500726404) (lf 8486340043499488362550) (lf 106663500726404) (lf 106663500726404)) (node (lf 3557187603) (lf 6493920523659648335884) (lf 3557187603) (lf 3557187603)) (lf 7181492323) (lf 3522869)) (node (node (lf 7748434236364146507923) (lf 8486529204579442917448) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814629402) (lf 84669375381530) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 129207851638955) (lf 3252619)) (node (node (lf 1564833) (lf 134699301928968) (lf 1564833) (lf 1564833)) (node (lf 125357748953282) (lf 7305793463174249873470) (lf 125357748953282) (lf 125357748953282)) (lf 1859763) (lf 131951596797976)) (node (node (lf 12416508041) (lf 16443179112) (lf 12416508041) (lf 12416508041)) (lf 62127843434569) (lf 3260675) (lf 139653278580836))) (node (node (node (lf 13221601413) (lf 8634103147273783115830) (lf 13221601413) (lf 13221601413)) (node (lf 169328347856932) (lf 765688909446594572) (lf 169328347856932) (lf 169328347856932)) (lf 1603336999258325028) (lf 3522881)) (node (node (lf 1252030384833749010) (lf 131956697071716) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 69823350956091) (lf 101166076461092) (lf 69823350956091) (lf 69823350956091)) (lf 69826572574799) (lf 94568200896536)) (node (node (lf 2886000675) (lf 1103473178103300116) (lf 2886000675) (lf 2886000675)) (node (lf 126457260597442) (lf 107759119564868) (lf 126457260597442) (lf 126457260597442)) (lf 7986667575) (lf 98967589650476)) (node (node (lf 129205167022243) (lf 134703731245130) (lf 129205167022243) (lf 129205167022243)) (lf 729157) (lf 3260685) (lf 105564659515436))) (node (node (node (lf 1206988890464952324) (lf 8634103149472806371386) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 30239992635415) (lf 720657311219318804) (lf 30239992635415) (lf 30239992635415)) (lf 108203214782563847118798886) (lf 3490133)) (node (node (lf 18143619768329) (lf 9371981935014948159574) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356162593) (lf 855775195645329446) (lf 35738356162593) (lf 35738356162593)) (lf 139654084813030) (lf 8412490000317058220056)) (node (node (lf 55528894275589) (lf 134700510019610) (lf 55528894275589) (lf 55528894275589)) (lf 57729796874309) (lf 206716307046488) (lf 1490998)) (node (node (lf 6936768500368374268044) (lf 720650713075810312) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 135254360342678) (lf 3522841) (lf 9371972904725949218860))) (node (node (node (lf 3288604689) (lf 8855464081656258527296) (lf 3288604689) (lf 3288604689)) (node (lf 101717107974297) (lf 1071938082557460500) (lf 101717107974297) (lf 101717107974297)) (lf 57731273498697) (lf 3539301)) (node (node (lf 101715631349897) (lf 9372063008604333998182) (lf 101715631349897) (lf 101715631349897)) (node (lf 5033746499) (lf 855780692129726512) (lf 5033746499) (lf 5033746499)) (lf 1085498367919390896) (lf 7896044216647034552344)) (node (node (lf 8412526040113556504708) (lf 1103490771766001706) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 114362699792520) (lf 1720444884563509310) (lf 117661166649416)) (node (node (lf 35737416605713) (lf 882780299661443080) (lf 35737416605713) (lf 35737416605713)) (lf 1720474) (lf 3309863) (lf 126455917625396))))) (node (node (node (node (node (lf 286725) (lf 8855401024664405458996) (lf 286725) (lf 286725)) (node (lf 11216124826914795126800) (lf 8781541966586139164680) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 192420910907470) (lf 3391789)) (node (node (lf 5570207763) (lf 9372062987713613070400) (lf 5570207763) (lf 5570207763)) (node (lf 12953526453) (lf 7305658333195195957270) (lf 12953526453) (lf 12953526453)) (lf 62129454227529) (lf 3441003)) (node (node (lf 828750302635278472) (lf 1103463281693196296) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 13624729795) (lf 882809992917844030) (lf 13624729795) (lf 13624729795)) (lf 811059) (lf 8412580072309605793816)) (node (node (lf 1324114368627269666) (lf 1103489672657010736) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 15772246211) (lf 17249067257) (lf 1867876))) (node (node (node (lf 4630585349) (lf 9150449851752004452406) (lf 4630585349) (lf 4630585349)) (node (lf 12550840499) (lf 7453151215494289850380) (lf 12550840499) (lf 12550840499)) (lf 15369789603) (lf 3359035)) (node (node (lf 10182836929063844724740) (lf 8855473093253559795784) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 846779546229620890) (lf 101165807894560) (lf 846779546229620890) (lf 846779546229620890)) (lf 15906726117) (lf 3473785)) (node (node (lf 35736342700049) (lf 1103478675124649996) (lf 35736342700049) (lf 35736342700049)) (node (lf 125357748953220) (lf 891817185730150462) (lf 125357748953220) (lf 125357748953220)) (lf 2007221) (lf 8855401009271242670104)) (node (node (lf 828759099600830600) (lf 134702925938750) (lf 828759099600830600) (lf 828759099600830600)) (lf 712787) (lf 3514795) (lf 136355548954736))) (node (node (node (lf 1122313) (lf 105565599039546) (lf 1122313) (lf 1122313)) (node (lf 103915996995733) (lf 101164465848332) (lf 103915996995733) (lf 103915996995733)) (lf 9003074083391570215076) (lf 3227975)) (node (node (lf 12282175639) (lf 136354877866086) (lf 12282175639) (lf 12282175639)) (node (lf 11732417495893935570990) (lf 90166933520420) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 69826438291535) (lf 117657945423896)) (node (node (lf 12013838499) (lf 1103490770289606676) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 114356189331536) (lf 44535120453701) (lf 44535120453701)) (lf 17114783975) (lf 139649520484396)) (node (node (lf 128655344099490) (lf 134706147213400) (lf 128655344099490) (lf 128655344099490)) (lf 1761367) (lf 3260687) (lf 8486403088396713525292))) (node (node (node (lf 385041) (lf 9372062984415078187066) (lf 385041) (lf 385041)) (node (lf 105015777091735) (lf 792714905257377812) (lf 105015777091735) (lf 105015777091735)) (lf 135805726941383) (lf 3277145)) (node (node (lf 48929945329673) (lf 9150621013826612281444) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288670369) (lf 7010555475006696325162) (lf 106115288670369) (lf 106115288670369)) (lf 62129856716849) (lf 98966247473176)) (node (node (lf 15369281699) (lf 1103489671851704356) (lf 15369281699) (lf 15369281699)) (lf 57730333810761) (lf 2105589) (lf 105565599039546)) (node (node (lf 8707709976289488437388) (lf 8781397851398063046664) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8120901719) (lf 3178785) (lf 8412535051706494795828)))) (node (node (node (node (lf 1161964990027153412) (lf 9150611980239078457396) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 132504104607917) (lf 1071931485487693832) (lf 132504104607917) (lf 132504104607917)) (lf 1704096) (lf 3244337)) (node (node (lf 10134659219) (lf 131954818023496) (lf 10134659219) (lf 10134659219)) (node (lf 12953526425) (lf 855766398478565398) (lf 12953526425) (lf 12953526425)) (lf 13282196222757368004680) (lf 3375473)) (node (node (lf 155035032051730) (lf 1103478674856214536) (lf 155035032051730) (lf 155035032051730)) (node (lf 1613893) (lf 104465953521726) (lf 1613893) (lf 1613893)) (lf 2007267) (lf 109961363914776)) (node (node (lf 15503646887) (lf 134701986414640) (lf 15503646887) (lf 15503646887)) (lf 6376005711) (lf 2105593) (lf 2031736))) (node (node (node (lf 4630814725) (lf 128655075131446) (lf 4630814725) (lf 4630814725)) (node (lf 12282388643) (lf 666609717644263436) (lf 12282388643) (lf 12282388643)) (lf 15772442819) (lf 3522875)) (node (node (lf 98966248267922) (lf 9371999941716876279880) (lf 98966248267922) (lf 98966248267922)) (node (lf 12685107373) (lf 1071944679627227168) (lf 12685107373) (lf 12685107373)) (lf 15906676909) (lf 3219847)) (node (node (lf 12953329817) (lf 1103492968776024076) (lf 12953329817) (lf 12953329817)) (node (lf 12027664488512367419458) (lf 104460584681534) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 8121147479) (lf 8855464059666025971736)) (node (node (lf 101166882275464) (lf 134703328591940) (lf 101166882275464) (lf 101166882275464)) (lf 1761491) (lf 3211529) (lf 7084369473998944649260))) (node (node (node (lf 1188989885118226436) (lf 8855301948771138011194) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 103915996881045) (lf 76972793987084) (lf 103915996881045) (lf 103915996881045)) (lf 61029942616135) (lf 3195211)) (node (node (lf 118209782145171) (lf 136355548954736) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575607) (lf 936849888703545382) (lf 12953575607) (lf 12953575607)) (lf 132507192090855) (lf 131951596797976)) (node (node (lf 15235113123) (lf 1103469879702585366) (lf 15235113123) (lf 15235113123)) (lf 48933703852103) (lf 16577781943) (lf 125356405981236)) (node (node (lf 24741897609229) (lf 828743704423596040) (lf 24741897609229) (lf 24741897609229)) (lf 52232641470487) (lf 3162391) (lf 126455380754476))) (node (node (node (lf 1140957193) (lf 125357211287616) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 7231979442191768993812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1108016365720846534) (lf 3318163)) (node (node (lf 10330573015638421438472) (lf 9371999957110039068772) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 9445602264933595480224) (lf 101166479114282) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1657386792259289136) (lf 8412535036313332006936)) (node (node (lf 11611185285) (lf 134701181108260) (lf 11611185285) (lf 11611185285)) (lf 114912455614661) (lf 2007229) (lf 1572928)) (node (node (lf 7449485359) (lf 7305766411889671651336) (lf 7449485359) (lf 7449485359)) (lf 66526426882073) (lf 3195173) (lf 8412580087702768582708)))) (node (node (node (node (lf 1335443) (lf 9150666023434607001652) (lf 1335443) (lf 1335443)) (node (lf 3691421747) (lf 6051198665889813790732) (lf 3691421747) (lf 3691421747)) (lf 1859683) (lf 3424565)) (node (node (lf 12013723795) (lf 8855401035659521736776) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 828753601236353050) (lf 1531963) (lf 1531963)) (lf 1630363545429098538) (lf 3359091)) (node (node (lf 12550627475) (lf 1103490769484300296) (lf 12550627475) (lf 12550627475)) (node (lf 11953940559313576148996) (lf 12348883032) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2023635) (lf 9371846792941266337816)) (node (node (lf 11208532105) (lf 134703731900490) (lf 11208532105) (lf 11208532105)) (lf 7449731143) (lf 3187075) (lf 139652339056726))) (node (node (node (lf 13221568645) (lf 9150548930943806783542) (lf 13221568645) (lf 13221568645)) (node (lf 6863008549520194945170) (lf 738667311682322444) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 57731139018789) (lf 3408193)) (node (node (lf 1237015) (lf 131955757547606) (lf 1237015) (lf 1237015)) (node (lf 864795044787683500) (lf 792723700276658212) (lf 864795044787683500) (lf 864795044787683500)) (lf 69826572574827) (lf 3408255)) (node (node (lf 1335331) (lf 1103464382010146836) (lf 1335331) (lf 1335331)) (node (lf 127008023060679) (lf 891820485338775620) (lf 127008023060679) (lf 127008023060679)) (lf 8523800631) (lf 9150620972045170425880)) (node (node (lf 10994520702001000833058) (lf 134703462809670) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1728659) (lf 3326217) (lf 7084387488397454164012))) (node (node (node (lf 13490004101) (lf 131953878499386) (lf 13490004101) (lf 13490004101)) (node (lf 9002857884217955877012) (lf 693635713455046676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 56631493189671) (lf 3244369)) (node (node (lf 18143619768341) (lf 9150611998930776129622) (lf 18143619768341) (lf 18143619768341)) (node (lf 17114325175) (lf 7231979452087373643814) (lf 17114325175) (lf 17114325175)) (lf 1144046262788374758) (lf 7379472332187444281368)) (node (node (lf 55528894275619) (lf 1103489670912180246) (lf 55528894275619) (lf 55528894275619)) (lf 48933166964745) (lf 1693419988264484952) (lf 139650057355316)) (node (node (lf 97318390292621) (lf 675614716802023432) (lf 97318390292621) (lf 97318390292621)) (lf 103367511405016791359471638) (lf 3326231) (lf 8486529189186280128556))) (node (node (node (lf 2214731785) (lf 8412679173491640680512) (lf 2214731785) (lf 2214731785)) (node (lf 9076653868811560468630) (lf 936830093333495828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1108016365720617126) (lf 3391845)) (node (node (lf 88520954912905) (lf 9150639029324633423974) (lf 88520954912905) (lf 88520954912905)) (node (lf 4765294659) (lf 8781505956480817807402) (lf 4765294659) (lf 4765294659)) (lf 141303419117745) (lf 9371765728147973521432)) (node (node (lf 15369281669) (lf 134701315325990) (lf 15369281669) (lf 15369281669)) (lf 114362699792580) (lf 69826438225983) (lf 136352327729216)) (node (node (lf 7449600047) (lf 8781505937789120135176) (lf 7449600047) (lf 7449600047)) (lf 66526426767385) (lf 3211559) (lf 9371846808334429126708)))) (node (node (node (node (lf 1089541) (lf 9150422830154240180278) (lf 1089541) (lf 1089541)) (node (lf 3959873587) (lf 828743704692031500) (lf 3959873587) (lf 3959873587)) (lf 6913024067) (lf 3359031)) (node (node (lf 1220629) (lf 8634103157169387765832) (lf 1220629) (lf 1220629)) (node (lf 103916399583387) (lf 828753601639006240) (lf 103916399583387) (lf 103916399583387)) (lf 1071986469458690250) (lf 3375481)) (node (node (lf 1269911) (lf 134699302060040) (lf 1269911) (lf 1269911)) (node (lf 109964384813188) (lf 7674728344649111994430) (lf 109964384813188) (lf 109964384813188)) (lf 1728691) (lf 136349643374616)) (node (node (lf 12416589989) (lf 134706147819630) (lf 12416589989) (lf 12416589989)) (lf 1513254010252492816) (lf 3318163) (lf 131956831289446))) (node (node (node (lf 11074183301) (lf 8855464076158700388406) (lf 11074183301) (lf 11074183301)) (node (lf 169328347856916) (lf 7010555458514021908492) (lf 169328347856916) (lf 169328347856916)) (lf 1603338648727093284) (lf 3547567)) (node (node (lf 1252047977019793426) (lf 136354743648356) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 35738356211759) (lf 7231979450987862016036) (lf 35738356211759) (lf 35738356211759)) (lf 69826438324327) (lf 100065759117336)) (node (node (lf 3422871587) (lf 1103475377126588436) (lf 3422871587) (lf 3422871587)) (node (lf 1035945575462789314) (lf 936857580050448454) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 17114800375) (lf 100067101294636)) (node (node (lf 102266125508770) (lf 134704133767248) (lf 102266125508770) (lf 102266125508770)) (lf 729109) (lf 3293453) (lf 8412580083304722071596))) (node (node (node (lf 147335631970308) (lf 8855464078357723643962) (lf 147335631970308) (lf 147335631970308)) (node (lf 34638307581975) (lf 738671709728833556) (lf 34638307581975) (lf 34638307581975)) (lf 108203214755541699262988326) (lf 3539285)) (node (node (lf 48930482233367) (lf 8855491115348650704982) (lf 48930482233367) (lf 48930482233367)) (node (lf 175926223028272) (lf 8781505954281794551846) (lf 175926223028272) (lf 175926223028272)) (lf 139654017663206) (lf 8855211858086892765208)) (node (node (lf 10773132750418740527108) (lf 134702523744288) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 44535120437257) (lf 140754200477940) (lf 125356540198966)) (node (node (lf 8707709976289488486564) (lf 720650714149552136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1108003719927611542) (lf 3162395) (lf 9150620983040286703660))) (node (node (node (lf 5436088337) (lf 9371972915721065496640) (lf 5436088337) (lf 5436088337)) (node (lf 12953526455) (lf 828750302432985110) (lf 12953526455) (lf 12953526455)) (lf 66528037642343) (lf 3457383)) (node (node (lf 6789122479188201341064) (lf 9150666053121420951658) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 13356277955) (lf 855780693203468336) (lf 13356277955) (lf 13356277955)) (lf 1153054011731607728) (lf 8412553050711841521688)) (node (node (lf 1368103) (lf 134701583630378) (lf 1368103) (lf 1368103)) (lf 114362699776136) (lf 140754603131118) (lf 125357748158536)) (node (node (lf 62126769446957) (lf 882780300735184904) (lf 62126769446957) (lf 62126769446957)) (lf 1654938) (lf 3162411) (lf 128654940913716))))) (node (node (node (node (node (lf 548869) (lf 9371909858729212428340) (lf 548869) (lf 548869)) (node (lf 11216124835161333678096) (lf 936823495189987336) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 192422991355982) (lf 3440941)) (node (node (lf 1812127763) (lf 117661166649416) (lf 1812127763) (lf 1812127763)) (node (lf 106115288703129) (lf 747680008495218710) (lf 106115288703129) (lf 106115288703129)) (lf 66527500738633) (lf 3457387)) (node (node (lf 828750302635262088) (lf 1103464381204840456) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 14161600707) (lf 891817192172601406) (lf 14161600707) (lf 14161600707)) (lf 679987) (lf 8855301930079440338968)) (node (node (lf 1324114369164197927) (lf 1103490772168654896) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 15705137346) (lf 17249067249) (lf 1884262))) (node (node (node (lf 2483134469) (lf 9371846809433940754486) (lf 2483134469) (lf 2483134469)) (node (lf 12148170915) (lf 7674512144379207122956) (lf 12148170915) (lf 12148170915)) (lf 15772475619) (lf 3391803)) (node (node (lf 99516071190675) (lf 9150620998433449492552) (lf 99516071190675) (lf 99516071190675)) (node (lf 855786745484361882) (lf 855771896036704288) (lf 855786745484361882) (lf 855786745484361882)) (lf 15906726061) (lf 3506553)) (node (node (lf 158331889188880) (lf 134702523580428) (lf 158331889188880) (lf 158331889188880)) (node (lf 1630279) (lf 891817186803892286) (lf 1630279) (lf 1630279)) (lf 2023543) (lf 9150548914451132366872)) (node (node (lf 101166882275492) (lf 1103490773510832196) (lf 101166882275492) (lf 101166882275492)) (lf 680003) (lf 3547567) (lf 139654620758136))) (node (node (node (lf 40133852274697) (lf 8412580091001303466042) (lf 40133852274697) (lf 40133852274697)) (node (lf 99517816152213) (lf 7231979437793722482700) (lf 99517816152213) (lf 99517816152213)) (lf 1099008066820014244) (lf 3260743)) (node (node (lf 14429659287) (lf 139653412798566) (lf 14429659287) (lf 14429659287)) (node (lf 11732696719620923899950) (lf 882806693175001126) (lf 11732696719620923899950) (lf 11732696719620923899950)) (lf 69826438291503) (lf 125354526933016)) (node (node (lf 15235063971) (lf 134700107235348) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 1071971067906162768) (lf 48933166964805) (lf 48933166964805)) (lf 17114783959) (lf 100067638165556)) (node (node (lf 1417261) (lf 16442523742) (lf 1417261) (lf 1417261)) (lf 52232775721031) (lf 3293455) (lf 8855337969871575646252))) (node (node (node (lf 647185) (lf 7896107289032050409536) (lf 647185) (lf 647185)) (node (lf 101717107859607) (lf 855785094202769428) (lf 101717107859607) (lf 101717107859607)) (lf 135805726941351) (lf 3342681)) (node (node (lf 48930482233353) (lf 9371981942711529554020) (lf 48930482233353) (lf 48930482233353)) (node (lf 7121298999747529801888) (lf 792726998811541546) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 62129454063665) (lf 6863008534118911098904)) (node (node (lf 125905692565667) (lf 1103490771363348516) (lf 125905692565667) (lf 125905692565667)) (lf 48933703852041) (lf 2105581) (lf 1523770)) (node (node (lf 3288719403) (lf 855785093397463048) (lf 3288719403) (lf 3288719403)) (lf 5973401625) (lf 3211553) (lf 7379535397975390371892)))) (node (node (node (node (lf 1204357) (lf 9371972909123995729972) (lf 1204357) (lf 1204357)) (node (lf 16174817457) (lf 5534689831825006821388) (lf 16174817457) (lf 16174817457)) (lf 2097312) (lf 3309873)) (node (node (lf 10403094675) (lf 136352864600136) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 891795196571336726) (lf 16711688377) (lf 16711688377)) (lf 13282196226605860044872) (lf 3441009)) (node (node (lf 12550627475) (lf 134702523547656) (lf 12550627475) (lf 12550627475)) (node (lf 55530236715075) (lf 1071961177267748926) (lf 55530236715075) (lf 55530236715075)) (lf 2007251) (lf 7896107267041817853976)) (node (node (lf 126456052375714) (lf 1103512762401538096) (lf 126456052375714) (lf 126456052375714)) (lf 5302214727) (lf 2105585) (lf 2080894))) (node (node (node (lf 9463472261) (lf 131953610063926) (lf 9463472261) (lf 9463472261)) (node (lf 12282388627) (lf 8781316788803793485836) (lf 12282388627) (lf 12282388627)) (lf 15772442787) (lf 3309887)) (node (node (lf 810731505810817156) (lf 9150666034429723279432) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953559221) (lf 765702102512386084) (lf 12953559221) (lf 12953559221)) (lf 1080994218402152620) (lf 3416479)) (node (node (lf 1319065) (lf 1103496267310956556) (lf 1319065) (lf 1319065)) (node (lf 12027736546106405347394) (lf 1071961172301512766) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 8121147447) (lf 9150611964845915668504)) (node (node (lf 101166882259080) (lf 1103512763743715396) (lf 101166882259080) (lf 101166882259080)) (lf 14430134467) (lf 3227913) (lf 8633895976193365557292))) (node (node (node (lf 1188989885655097348) (lf 9150449853951027707962) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 9002857885867424759972) (lf 828744804740546580) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 61029942616103) (lf 3342667)) (node (node (lf 14429905047) (lf 139654083887216) (lf 14429905047) (lf 14429905047)) (node (lf 140200686117047) (lf 101166210547750) (lf 140200686117047) (lf 140200686117047)) (lf 140203907735787) (lf 136349643374616)) (node (node (lf 8338730055520019054755) (lf 1103473178237517846) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 57729796874311) (lf 16577650871) (lf 126455917625396)) (node (node (lf 26941055082509) (lf 666607517547266056) (lf 26941055082509) (lf 26941055082509)) (lf 52232641372183) (lf 3227927) (lf 8412679162496524402732))) (node (node (node (lf 2214731789) (lf 126456722931776) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925142) (lf 855765298966937620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1108016365720846502) (lf 3342687)) (node (node (lf 84122774184073) (lf 9150666049822886068324) (lf 84122774184073) (lf 84122774184073)) (node (lf 9445602264933327044768) (lf 7231979454286396899370) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 132507192107217) (lf 8486322012608304431128)) (node (node (lf 15369347237) (lf 1103512761596231716) (lf 15369347237) (lf 15369347237)) (lf 110514274869385) (lf 1941693) (lf 117660629778496)) (node (node (lf 3154468903) (lf 7674701293364533772296) (lf 3154468903) (lf 3154468903)) (lf 8120901705) (lf 3227941) (lf 8855301945472603127860)))) (node (node (node (node (lf 1597587) (lf 102266795671606) (lf 1597587) (lf 1597587)) (node (lf 3959857203) (lf 6124985642184786214924) (lf 3959857203) (lf 3959857203)) (lf 6913040483) (lf 3473717)) (node (node (lf 14161207443) (lf 9150548940839411433544) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 855785094605422618) (lf 34638576050203) (lf 34638576050203)) (lf 131407411962059) (lf 3391859)) (node (node (lf 1319067) (lf 1103492968507588616) (lf 1319067) (lf 1319067)) (node (lf 125907571876035) (lf 130854232637528) (lf 125907571876035) (lf 125907571876035)) (lf 2023603) (lf 125354526933016)) (node (node (lf 12416589991) (lf 134704134553680) (lf 12416589991) (lf 12416589991)) (lf 7449862223) (lf 3195139) (lf 131956697071716))) (node (node (node (lf 10000375941) (lf 9371909859828724056118) (lf 10000375941) (lf 10000375941)) (node (lf 1482805) (lf 828753600296828940) (lf 1482805) (lf 1482805)) (lf 1603338648727339076) (lf 3440961)) (node (node (lf 30238247673875) (lf 139652339056726) (lf 30238247673875) (lf 30238247673875)) (node (lf 1564735) (lf 792723701350400036) (lf 1564735) (lf 1564735)) (lf 62129856929871) (lf 3441023)) (node (node (lf 2617548835) (lf 1103469879568367636) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 936856480538820676) (lf 127008023044291) (lf 127008023044291)) (lf 7986798679) (lf 8855491081263790243864)) (node (node (lf 10994736874783114616866) (lf 1103512763877933126) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 680005) (lf 3195149) (lf 102266124582956))) (node (node (node (lf 13490135177) (lf 136351925076026) (lf 13490135177) (lf 13490135177)) (node (lf 9002857885867424645268) (lf 828750302298767380) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 61029808136231) (lf 3342673)) (node (node (lf 13745439023113) (lf 9371972927815693402198) (lf 13745439023113) (lf 13745439023113)) (node (lf 1144019871287689398) (lf 7305766428382346068006) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 131957436268774) (lf 94568200896536)) (node (node (lf 29140078338053) (lf 134700241453078) (lf 29140078338053) (lf 29140078338053)) (lf 57729259986953) (lf 206716307161192) (lf 102266795671606)) (node (node (lf 103915460059301) (lf 675614717875765256) (lf 103915460059301) (lf 103915460059301)) (lf 135254360342726) (lf 3408153) (lf 8855464070661142249516))) (node (node (node (lf 3288473609) (lf 9150548936441364922432) (lf 3288473609) (lf 3288473609)) (node (lf 106115288719541) (lf 81370840498196) (lf 106115288719541) (lf 106115288719541)) (lf 62129454243941) (lf 3424613)) (node (node (lf 101715631349909) (lf 9150666050922397696102) (lf 101715631349909) (lf 101715631349909)) (node (lf 5033730115) (lf 93465468403754) (lf 5033730115) (lf 5033730115)) (lf 1153054011731837136) (lf 7084387477402337886232)) (node (node (lf 125906229502117) (lf 1103512761730449446) (lf 125906229502117) (lf 125906229502117)) (lf 936859236700815496) (lf 1720444884563640414) (lf 139650862661696)) (node (node (lf 1450033) (lf 7305793433487435923464) (lf 1450033) (lf 1450033)) (lf 12691900403601495359512) (lf 3227943) (lf 117659824472116)))) (node (node (node (node (lf 872488965) (lf 105565330604086) (lf 872488965) (lf 872488965)) (node (lf 3691405347) (lf 7010429357724455305228) (lf 3691405347) (lf 3691405347)) (lf 15504023779) (lf 3408183)) (node (node (lf 3556941843) (lf 8855464086054305038408) (lf 3556941843) (lf 3556941843)) (node (lf 855787295844221098) (lf 7305658338692754096160) (lf 855787295844221098) (lf 855787295844221098)) (lf 1071986469458690218) (lf 3408249)) (node (node (lf 1564827) (lf 1103512759717183496) (lf 1564827) (lf 1564827)) (node (lf 1026930679425286276) (lf 882809986475393086) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1108019663920054450) (lf 8412679151501408124952)) (node (node (lf 11879620745) (lf 1103489673596534846) (lf 11879620745) (lf 11879620745)) (lf 16174948553) (lf 3326211) (lf 136354877866086))) (node (node (node (lf 13221666949) (lf 9371972910223507357750) (lf 13221666949) (lf 13221666949)) (node (lf 1387137825643986964) (lf 792710506137124876) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1099008066820260036) (lf 3195205)) (node (node (lf 1252047979033067543) (lf 139653278580836) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 69823350956087) (lf 855774095059959844) (lf 69823350956087) (lf 69823350956087)) (lf 61030076833871) (lf 105563317338136)) (node (node (lf 6644097059) (lf 1103478675661520916) (lf 6644097059) (lf 6644097059)) (node (lf 126458200129735) (lf 108858631192646) (lf 126458200129735) (lf 126458200129735)) (lf 16712130791) (lf 1409068)) (node (node (lf 128654404575394) (lf 134704133898320) (lf 128654404575394) (lf 128654404575394)) (lf 5973254165) (lf 3162383) (lf 8855301941074556616748))) (node (node (node (lf 1155204) (lf 9371972912422530613306) (lf 1155204) (lf 1155204)) (node (lf 11437512784544503578662) (lf 828753600833699860) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 131407143526599) (lf 3359063)) (node (node (lf 48929945346057) (lf 9150639020528540401750) (lf 48929945346057) (lf 48929945346057)) (node (lf 175926223028256) (lf 891803991993270310) (lf 175926223028256) (lf 175926223028256)) (lf 1974385) (lf 9150359763266782461976)) (node (node (lf 10773348923200854310916) (lf 134700912672800) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 57730333745221) (lf 1153058410315284664) (lf 131953610063926)) (node (node (lf 8707655931444491223180) (lf 828753600028393480) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 135254360244374) (lf 3195163) (lf 9150666019036560490540))) (node (node (node (lf 1204243) (lf 9371981922920320254016) (lf 1204243) (lf 1204243)) (node (lf 106115288719513) (lf 720658409657204758) (lf 106115288719513) (lf 106115288719513)) (lf 62129454243913) (lf 3211625)) (node (node (lf 720660063086346376) (lf 9372063010803357253738) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13624713411) (lf 936845485422542896) (lf 13624713411) (lf 13624713411)) (lf 1153054011597390000) (lf 9150422813661565763608)) (node (node (lf 56628540137507) (lf 134701583761450) (lf 56628540137507) (lf 56628540137507)) (lf 1663051) (lf 1153061708850118846) (lf 131954818023496)) (node (node (lf 62125695672337) (lf 7674737322161552801800) (lf 62125695672337) (lf 62125695672337)) (lf 14094516378) (lf 3195179) (lf 136351522422836))))) (node (node (node (node (node (lf 286739) (lf 8486529193584326639668) (lf 286739) (lf 286739)) (node (lf 12953460909) (lf 936823496263729160) (lf 12953460909) (lf 12953460909)) (lf 17248690337) (lf 3178801)) (node (node (lf 5570224147) (lf 125357748158536) (lf 5570224147) (lf 5570224147)) (node (lf 12416622745) (lf 855785094336987158) (lf 12416622745) (lf 12416622745)) (lf 66528037642313) (lf 3285391)) (node (node (lf 1269787) (lf 1103469878763061256) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 909831590682116158) (lf 15235342531) (lf 15235342531)) (lf 1666396739890462770) (lf 9150449835259330035736)) (node (node (lf 12282290339) (lf 1103492971191943216) (lf 12282290339) (lf 12282290339)) (lf 5436465227) (lf 2105599) (lf 1917034))) (node (node (node (lf 4630618117) (lf 125356540198966) (lf 4630618117) (lf 4630618117)) (node (lf 12148170899) (lf 666609716570521612) (lf 12148170899) (lf 12148170899)) (lf 15504007363) (lf 3440955)) (node (node (lf 99516071190661) (lf 8855491107652069310536) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953559227) (lf 891800694129475616) (lf 12953559227) (lf 12953559227)) (lf 16175177957) (lf 3539321)) (node (node (lf 158333969637392) (lf 1103489670241091596) (lf 158333969637392) (lf 158333969637392)) (node (lf 56630687899719) (lf 936853182003937342) (lf 56630687899719) (lf 56630687899719)) (lf 8523817079) (lf 9371909843336049639448)) (node (node (lf 96768164659336) (lf 1103496271069052996) (lf 96768164659336) (lf 96768164659336)) (lf 5839151171) (lf 3383707) (lf 9371756731943835041836))) (node (node (node (lf 1188963496839159812) (lf 8486367067296275890234) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 103916265447573) (lf 855760900920426508) (lf 103916265447573) (lf 103916265447573)) (lf 1892455) (lf 3293511)) (node (node (lf 118209782161559) (lf 131957099724906) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115691405495) (lf 891813892429758502) (lf 106115691405495) (lf 106115691405495)) (lf 110620845065368920025317422) (lf 126454038577176)) (node (node (lf 11476983971) (lf 134700107366420) (lf 11476983971) (lf 11476983971)) (node (lf 57729259987013) (lf 130849266532440) (lf 57729259987013) (lf 57729259987013)) (lf 17114783927) (lf 105565196386356)) (node (node (lf 26941055131685) (lf 134706147213416) (lf 26941055131685) (lf 26941055131685)) (lf 52232775720983) (lf 3326223) (lf 9371846803936382615596))) (node (node (node (lf 647215) (lf 9371846814931498893376) (lf 647215) (lf 647215)) (node (lf 105015642742935) (lf 101165002588180) (lf 105015642742935) (lf 105015642742935)) (lf 131407143297191) (lf 3211615)) (node (node (lf 10330573015638421454868) (lf 8855491123045232099428) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9445602264933595545776) (lf 792726999885283370) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1657386792662138960) (lf 7084369463003828371480)) (node (node (lf 125906229436579) (lf 1103492970386636836) (lf 125906229436579) (lf 125906229436579)) (lf 57729796874249) (lf 2105533) (lf 136351925076026)) (node (node (lf 3288719399) (lf 101164197281800) (lf 3288719399) (lf 3288719399)) (lf 66526426882121) (lf 3244321) (lf 8412553066105004310580)))) (node (node (node (node (lf 1335429) (lf 8855473082258443518004) (lf 1335429) (lf 1335429)) (node (lf 131954281685164) (lf 5682263784414951669772) (lf 131954281685164) (lf 131954281685164)) (lf 17181573280) (lf 3375413)) (node (node (lf 12013707411) (lf 139651399532616) (lf 12013707411) (lf 12013707411)) (node (lf 16711622809) (lf 8781541974282720559126) (lf 16711622809) (lf 16711622809)) (lf 1925227) (lf 3457393)) (node (node (lf 1269907) (lf 1103486371437723656) (lf 1269907) (lf 1269907)) (node (lf 6778560579) (lf 107764488273988) (lf 6778560579) (lf 6778560579)) (lf 2007219) (lf 8412616101106624823320)) (node (node (lf 11879637157) (lf 134703329247300) (lf 11879637157) (lf 11879637157)) (lf 6375989323) (lf 17248952513) (lf 125358687682646))) (node (node (node (lf 10000343173) (lf 136351656640566) (lf 10000343173) (lf 10000343173)) (node (lf 12550824099) (lf 7010501415318493364236) (lf 12550824099) (lf 12550824099)) (lf 8634112179769926238370) (lf 3350935)) (node (node (lf 98966046916740) (lf 125358687682646) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953559213) (lf 765702103586127908) (lf 12953559213) (lf 12953559213)) (lf 1957999) (lf 3359103)) (node (node (lf 1581217) (lf 134699570364428) (lf 1581217) (lf 1581217)) (node (lf 118210990497987) (lf 7674737355146901635140) (lf 118210990497987) (lf 118210990497987)) (lf 8523800679) (lf 9371972893730832941080)) (node (node (lf 1400875) (lf 1103496271203270726) (lf 1400875) (lf 1400875)) (lf 14430134419) (lf 3260681) (lf 8855256905078282829868))) (node (node (node (lf 1188989885655154697) (lf 125356808634426) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 9002857885867424759956) (lf 675621313871790100) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 57731273252903) (lf 3178833)) (node (node (lf 963870386017198226) (lf 139654620758136) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819325111) (lf 101166210596902) (lf 12819325111) (lf 12819325111)) (lf 140203907735783) (lf 139648178307096)) (node (node (lf 1351717) (lf 1103478675795738646) (lf 1351717) (lf 1351717)) (lf 44535120453641) (lf 2039929) (lf 131953475846196)) (node (node (lf 1351106279510458404) (lf 666607518621007880) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 103367511432038939215151174) (lf 3277079) (lf 8855401020266358947884))) (node (node (node (lf 3288473613) (lf 128655746220096) (lf 3288473613) (lf 3288473613)) (node (lf 9076626847213796245654) (lf 855765300040679444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1071983720075411622) (lf 3514795)) (node (node (lf 101715094462613) (lf 9372026978707803340900) (lf 101715094462613) (lf 101715094462613)) (node (lf 9445602263833815416992) (lf 855777393594843178) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 132507191877809) (lf 8633895965198249279512)) (node (node (lf 12148056197) (lf 1103490771497566246) (lf 12148056197) (lf 12148056197)) (lf 114912455614601) (lf 140753864851644) (lf 125357211287616)) (node (node (lf 4228243495) (lf 855758701897170952) (lf 4228243495) (lf 4228243495)) (lf 5973286937) (lf 3309861) (lf 7896107282434980642868)))) (node (node (node (node (lf 1597603) (lf 8412553067204515938358) (lf 1597603) (lf 1597603)) (node (lf 3557187619) (lf 6272559594774731063308) (lf 3557187619) (lf 3557187619)) (lf 7181475939) (lf 3506485)) (node (node (lf 12013756563) (lf 9371909869724328706120) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629418) (lf 101165405241370) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 131407411765419) (lf 3424627)) (node (node (lf 1319063) (lf 1103496267042521096) (lf 1319063) (lf 1319063)) (node (lf 125907571875973) (lf 130854232637544) (lf 125907571875973) (lf 125907571875973)) (lf 1859795) (lf 126454038577176)) (node (node (lf 11879637129) (lf 16443179096) (lf 11879637129) (lf 11879637129)) (lf 1712209) (lf 3227907) (lf 136354743648356))) (node (node (node (lf 11074117765) (lf 8486529194683838267446) (lf 11074117765) (lf 11074117765)) (node (lf 29140480991253) (lf 765688908372852748) (lf 29140480991253) (lf 29140480991253)) (lf 1603338648727339044) (lf 3473729)) (node (node (lf 47832447000599) (lf 126459138850916) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356244535) (lf 855785095276511268) (lf 35738356244535) (lf 35738356244535)) (lf 69826572574823) (lf 3539327)) (node (node (lf 2885984291) (lf 1103472078591655956) (lf 2885984291) (lf 2885984291)) (node (lf 117661167575234) (lf 936856481612562500) (lf 117661167575234) (lf 117661167575234)) (lf 7986798647) (lf 9150666008041444212760)) (node (node (lf 129205167038635) (lf 134703731114058) (lf 129205167038635) (lf 129205167038635)) (lf 679957) (lf 3244301) (lf 9371783753541599313964))) (node (node (node (lf 109961364447364) (lf 9150548933142830039098) (lf 109961364447364) (lf 109961364447364)) (node (lf 1499191) (lf 720657310145576980) (lf 1499191) (lf 1499191)) (lf 108203214782563847118798918) (lf 3391829)) (node (node (lf 48929945346069) (lf 9150621006130030886998) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581121) (lf 855775194571587622) (lf 1581121) (lf 1581121)) (lf 139654084813034) (lf 7895981166252251250712)) (node (node (lf 55528894341157) (lf 134700241584150) (lf 55528894341157) (lf 55528894341157)) (lf 48933703852101) (lf 206716307161176) (lf 105565330604086)) (node (node (lf 95119232770189) (lf 828750301493461000) (lf 95119232770189) (lf 95119232770189)) (lf 118211594469526) (lf 3490073) (lf 9150611975841031946284))) (node (node (node (lf 5435957257) (lf 8634103152771341254720) (lf 5435957257) (lf 5435957257)) (node (lf 12416639157) (lf 1071938082557329428) (lf 12416639157) (lf 12416639157)) (lf 66527500755045) (lf 3457381)) (node (node (lf 101715094446217) (lf 9372026979807314968678) (lf 101715094446217) (lf 101715094446217)) (node (lf 5570601027) (lf 855785096081817648) (lf 5570601027) (lf 5570601027)) (lf 1153054011731837104) (lf 7379535382582227583000)) (node (node (lf 125906229436549) (lf 1103489672254357546) (lf 125906229436549) (lf 125906229436549)) (lf 110514207752328) (lf 1720444884563640382) (lf 1638472)) (node (node (lf 35737416622125) (lf 7674728314962298044424) (lf 35737416622125) (lf 35737416622125)) (lf 1720522) (lf 3260711) (lf 125356405981236)))) (node (node (node (node (lf 1409359877) (lf 8412580088802280210486) (lf 1409359877) (lf 1409359877)) (node (lf 3691405331) (lf 7231790286609372577804) (lf 3691405331) (lf 3691405331)) (lf 15772459235) (lf 3424567)) (node (node (lf 3556974613) (lf 9150611991234194735176) (lf 3556974613) (lf 3556974613)) (node (lf 855787295844221082) (lf 747685506053357600) (lf 855787295844221082) (lf 855787295844221082)) (lf 1062978719843958954) (lf 3424633)) (node (node (lf 1564823) (lf 1103472078054785036) (lf 1564823) (lf 1564823)) (node (lf 1026930679425286276) (lf 882809987549134910) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2040053) (lf 8486466127796380549144)) (node (node (lf 12416491657) (lf 134702925807678) (lf 12416491657) (lf 12416491657)) (lf 16107839688) (lf 3449251) (lf 139653412798566))) (node (node (node (lf 13221798021) (lf 9371981917422762115126) (lf 13221798021) (lf 13221798021)) (node (lf 169328347742228) (lf 792710507210866700) (lf 169328347742228) (lf 169328347742228)) (lf 1099008066820260004) (lf 3227973)) (node (node (lf 1252047979033059346) (lf 128658296356966) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 69823216705591) (lf 855774096133701668) (lf 69823216705591) (lf 69823216705591)) (lf 69826438324303) (lf 109961363914776)) (node (node (lf 11208532131) (lf 134702523645972) (lf 11208532131) (lf 11208532131)) (node (lf 126458200121538) (lf 108858631241798) (lf 126458200121538) (lf 126458200121538)) (lf 16712130775) (lf 125355869110316)) (node (node (lf 128655344107691) (lf 16442441816) (lf 128655344107691) (lf 128655344107691)) (lf 565269) (lf 3211535) (lf 9371810775139363586092))) (node (node (node (lf 11543879812) (lf 8634112156672061128762) (lf 11543879812) (lf 11543879812)) (node (lf 11437512784544503578646) (lf 765693307493105684) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 131407143526567) (lf 3408215)) (node (node (lf 18143619751945) (lf 9150666042126304673878) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691389105) (lf 91266445197350) (lf 106115691389105) (lf 106115691389105)) (lf 62129856913489) (lf 9371720692151699734552)) (node (node (lf 11611185315) (lf 1103478676735262756) (lf 11611185315) (lf 11611185315)) (lf 48933166948361) (lf 136905708437688) (lf 136351656640566)) (node (node (lf 8707709976289488486540) (lf 7305658325498614562824) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1108003719927611542) (lf 3277083) (lf 7084369478396991160372))) (node (node (node (lf 1543675923) (lf 8855491103254022799424) (lf 1543675923) (lf 1543675923)) (node (lf 12416639129) (lf 720658410730946582) (lf 12416639129) (lf 12416639129)) (lf 66527500755017) (lf 3309929)) (node (node (lf 828750302635278484) (lf 9372063014101892137072) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 14161584323) (lf 96764003287088) (lf 14161584323) (lf 14161584323)) (lf 974947) (lf 9371783742546483036184)) (node (node (lf 56628540203047) (lf 134702523875376) (lf 56628540203047) (lf 56628540203047)) (lf 181424653688898) (lf 140754603131070) (lf 139651399532616)) (node (node (lf 62126769446929) (lf 891787498916200456) (lf 62126769446929) (lf 62126769446929)) (lf 14094516378) (lf 3244331) (lf 139650057355316))))))
set_option maxRecDepth 524288 in
private def p18871 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16ac2da805a9837085414b4c198472184431982da8b3302ec5ba859897df0bec18d4bd58b5a013a5e7c3c7024a2fbc05d4bbf802605e2040c08102112ef617d833e83bb148c28f829083b307742b681d88127004c049824f02f1192e32585cf01712dae17d831e8bf7071c09b85fa8d63301402546ad8c720b72355c30105fe1472354c047177a02e2350c58316d51a6612e86938c36183a348c58916d917fe2f685fe8d1301bc01281cd17a91a1e124803b01591a1606c80b884e316a42ed810884d309a428a82708bf707942fd467f805e02b21ebc3d707b119d60f48bbe8ce307bc5e740a38102028a2f8c1ed0be1156e28f855a8baf1a842eb46618d42198230fc6a10c3d19be35086748c071ab430145978d32165a2f6c6990bd918ee35486708c7318ec31c462b8c7618aa30cc63b0c31176631d85d88cb319bc32c467b8d221a1233bc6910cf519b634886768a0f1ac4283462f8c5e19b2332c62f0cc9195631786548cd719ac34446698cd619fa2f7c66b0bdd198e34386688c7b1a1c33145e98d0e17a22cac6ab0b2917ae355863c8b3b1aac2f545078d26141a005c59d001516662cc800a8b2f165c00545958b2a002a60bc03900b9158628f856096e3147c5b8443f8a4210fa128c52304a1094e2918252887b148421e44458a421112220c5210881110e2908442849f148c12742558a460952126c5230499157e28f855e8abb147c2ae41458a46051260ac303066d304e2c3856e8bf717ec0da45e388560062093c5e3024d156e29f855a8c1307a403c82d9040117f630485fc9823096c05c4c0f805a01722c0c4cd0b0a1602316cbd705db19ac31642e585da159c172464d8c5e19322edc6a90bb5303603781cd004a0162605c0170641170e060809882ef00cc0bb40698b8601a22cdc25b0b351d563aa8c09857a1d8a603c01506412f461ce84fc976319042d4459b8b3601a2325c1ed1761190e355864a8b7b01a42de86a90b52012c0018bb28b8301a45e880ba800b01a42de85c10d521a642d486430092001419545f984b617e25e7c08504b62f3a602cbdf0bfd171e2e38068980701a42de86a90b52012a600c0d901752ece5d981828d2b1ab434a850697ff2f7c3054bfd85f60cda5fdc03500b92fe60108046977f0b6410245f997ae19ac2fc8181000e000c5df4bd78b6217445eb459b8b3606122d6c5ad0d3219262f381248b7f002c03485bf0b29180633586008c7f1a6431f45c98c5e1922051c01f00e601242e480a297ef01ac02c804917eb2f7c2db40b9810a02e25f9c29503652fc615c82da8c4b1ab43124bef8b9a179a2ddc6010cd616ea5f6c13108212fae34f86349737149c2aa46239736188a34fc6a10d3d17162e280688caf1ab432b4be981a608ea5bdc215047517ee2fd8b7b04012e7e16d8b9f0c452f9e5d3823897cb085411c4be388ee2d825d5c11b04d91abe35886af175517262e486ab0b552f8608f826e8beb1a642fa4bdf8d3216b25e7c06917a202fa5e6c6b10c452ee65d3855496ef00bc5bb45b58d5616d2303c607040519c62de80688c8f2d5433845f38a0e2ee433845f182722f640da85f30d5617f22cdcbcf0be9164e2f885f90b26166c2d4864717992f762e08068979b2f340254bdb8d32190a5ecc13903052f5e023800101712f5602c82010b6a1826355860897a72f4403445cd8d3217325e8c5cd179f1a642e0460d8b3618325e6c0050659172e35485ca8d1f008403980d9008e01a434785a88bbf1a1c2ef4bcb83b6017a5e4c1db178f051c0e14bc586d60c725e1c6a90be1177635585dc8c831aa432045bf8d5616fa5e0c0690b7a164c2f181248b9f173c34385f6977f02e40238bbd8b961aa42d44bbb86de0f525dcc6b10d252ede016805e976b166c2fc46818d5a1a025d9c5f900d2166c2e24bb182720602303c0690c0e1a3e35485bc8b4316843474baf8a4e15dc5ab8552975b05c45bf4b5b8a4e2d6a310c4db09ed15f62c284cf0af916962d286208b4f2e742d386ae9757149c2bc4b919722188a5d4c55704762e9e34e86118d5a18425d2c5231749167e34f859f0c6a0b6a2d3c5a70d36155a5d2c221049d2e8e28f85890ab52e862938556973f169c3184b9d8a6615e25cdc5a70c620b725ccc6310c371ac430d46138c260b742cf8634972f1abc358860e972b084c11d4b9380aa0de234bc0b704bd175e34b85068b47168c2eb4b918d621a6a5c7c51f0ab519762cf861f04bd0a86358865c845f0a7c150822f03792e3635086128d171abc358868a971714cc15e825c9713003400a831a970f0a8c5c2c141037907560a081d503752dfe2918283055a09325becb7d16fe2e0e23a8b818902230a5bfc8cb08ee23025bec8bb117211ec45b45618b1615825bdc6a90c0d2de615582a296ef03cc02b4b758d0e173a0a2c2a9044609320a1c143028a14721ebc54906720f5a5b9c5110a2e0f625b8c53d0abd2dbe04580a896db147c2b04b6b8a3e14ec2ae43dd87ba144c1eb4407880e15ba5b4c52302e211125b3c36b16cb0bec19c417786e2015a0b3c17702ce00625b1c14703752d862aa843716bf1a74339c6ad0ce52d762338b4a96b715545acc57716af1a6c5aac6b10d5d2d4e29583eb0aad2d462968556969f155c280823889d707ec2754b4d84360adc14b4b4b828e06320e7c1fb039d) (ReplayFast.packedGroup 6 0x34fe18482fd087934b669686b499b311ec66c4d3d8a2e14441ea4d3b890213a269cc53d08d51b3e04f86ce88e711cc34e4231803208c469bc3af0a3934d604f86bc9a670c4458f46af8d5e155a698c32708ad34be2598bae827b04f45a84d2d8d3e2e6a651c4b7194534ae6258cd89a3705b42224c9b8622326a656c16d087d00060f480008b4f14cc2d345e580da1792049c08b012528be23b8cac8d2f28bc34b4c1183de3042682c52b1a35337e2528cde966734145994ca78042329a451c47711452fde2c3840c97a316345e8467580f219d2051c0df01450e1e00e8bf686ff0e1c1bf4c7d88ea31f2694c2bd173931ae1418c6a98bb128c62e4caf8b1632ba66dc58519b500de01b81789a4f068427c4d258a3211c2691c41f094610fa690c22305520a7a68fc1c70c11310e24b84d48b27310c2c94d1d807602ba68dc3e307460f4a471c5350a5614c447c48a5890611f424388e2913b11d424184811149226644f889d11312fd600e8bf49a3300bc04580ed015110a6214801886ff0bd41bf4d17828e06f25fac06b17ea011a68ac02b06b210cc1894175856205d2689c13f0319337e0db81da995b14a420a8cdf0aa9180667e8554836706cc3008cac9a230f3405d4d0f86c226922ffc07301b217fa686c6570781342e09a81809a1312dc15e8ca29a0f14ac2ab4b3d86a20d744fa4b33967a2cc41b48b32967b0d7c59e4d0586920d541a98b38827304e45d94bd983da2f62681c6af17353406500834513f533fe5dc8b948b5b16b45fc4b3d86c22cf209ec69d0c222e5209dc13d0276141a67ec5070d3533ee20e843e99f3145c28883da99ef07bc2fc44738c2208fa237c4730a2211ba527c0d9149d15d6293857499eb096c0f78bd299e704d42ef4cf18c2208e2677c415086933b60ab843a99d712841c24c438012000c6214c19894e10f25a4c3130bd616aa570c2131831160e5ff82028a7714ec2c14a7b81a6274252aca5501b2037c5264a5594aa035453d4add96822b7c56e844b15c12d065a48b3f089a2d025a4c44f08aa2d22674c2bd173a339e16d8c718c721ada5f9c611047505d6255817518e209322f0c41d08e1126624b849908d5177e0f38bb28b27164c0c145bb85560a7a2dcc2f3068a0caa27dc13503e2060a016c02d00ad000614a81c90b72042c000800709f516e62f085df0c0216e45f9800300b113ee0f285ba89f313e42b284fa99c70eac67180b0892b1254672c3090709338e08d83d898ff0a9c63f4ce18e96027c3624cdf8d3a19cc21a4cdd854e15ba66dc4cf0af7150c2bd4cd98a52154a66bc54d0a39150619f837685031504140855c99ab0c44669c417086933462a683d8999f0eac1fb868307bd3076293855283ab075460e4ccd883a10f263ac43f087a00fc63a4ccb8a9a0f52191c4b3082e0c8c2484cc9862a0c5c00c4c07801a301a639c2bd05b919be337868c8cf331cc33c4cc782d20762662c16904a915f62a1857c998704c41774cc1895e15da65fc33306ed32f626584f699770fc465cc09f175132de21b8ab18cda185251dc2bf16b528be0e581c714751a5e51781c9156119ee20b84368cb714e434b46198c32196a314c67b0c5131161c68c44996714b46594cb58532189430e465d8cba1ad2658ccb104bd32ce12f8557196316943534c618a463182657c53f0ab9052e2eb86b4829305240a5851c995b07942e245c1810a1702655c38f0c7532a60f78bdc994f04d40ad4ca5814e0952651c52f0aed32860e88c9f828206ea5a7c6330c6a184434f8b4e993b00c402b48a3890a1204451489d88f611fc23b889c8d5f1abc34d4c9b890210ec64ccb5f0aa9325e19780188873105c21c4c959896124a649c4e90b421a8a648cc5116a1323e20a841910712a3e51380dd141919961fa86650b652a365468a8f089a2a0a2ddc1c900b216ec0d94c8d88ce06322c1c583171d2fd65fa8058991701fc0428a0e991300fc00c4c878b0e15ea642c53f1907162c5c74c818a9614722fec1e5040217f40d941b583ca04dc0e381b487270e4c225832c97a72f4c05e4c7f858e08a414e45a7857e169a63ec415086d31ee0b4824c81630eac1fc40ab816200340554c79896615da63bc4a10add1a0e1818338864710d4337868286330c64008832298eb0bf418d4c738c3208e2638c519088531be0ba825298db15341364c6b855a05c412a4c698b221022633c58d0add319610982bd04bd318e28b843f087a00fc17f831a98c30ab42b74c5f8442094262ec41f0935316e02a837a98b3163c10682ee98af1a742ab4c558846108400c4c53855615ba628cbeb05b9313e0db849c989b06dc14e4c4b8d3e1a0a624c69f0aad311e5ed8bdc988b0be41aa8c43865a31065d8804a987f07a416c82c2987b008c03a8361009530ee212849a987301bc01380588bcb01642f28124986f0eac1fb4c1d894630722f1c03900bd02fe1e380be885b10b42f1445d802a023c048833f08ba118c28e4c35860e0c1428e4c1184b630442e7818098671aac18d4c318a221572617c221049930b62a28c2b8b0e15fa614c05b0091309e20f843c89e713bc1cf44f189e613c42b74c25882a10e22ffc5ad008d057609b81b50bfe0572611c0a90162023c1264c2185e60caa60fc03f063517962da85e4898f079c22684e1098d307620f849e80b7)) (q (ReplayFast.packedGroup 6 0x9ec15782e69c3f08342c78dab09ee10fc20f84da8c8f328c3238c7c9c3b119c1bb427584ea2e92175c275185d082e157820b0b1e0baa70dc03f13a51a4e29986928cbb14cc32e8b9c9c330f1c03f45b9872216e2195c38d05f20caa614c35f1851385e24b84d69c2b107c24e4e1380ea012a708c06b1889383e06a80d313b53836254858f041613da705c4230a3209ca626c2ab1899361e62781b71b0d313e2528c4e956712845594c61855a318268dc4ab1a35337e1558cde82cb12ac0b249d9855227622d6c0730b59382626583849c0f08240b481ac9c0b00bc02b4c7b856231ea21ec43d1b063322701c055073d3806158856e9bff00f418d4c5198a215526feca6713ce03545444dfb83860782658cb3313f232c45044df596b237d26fcc0c104dd02662898515013101be2a5818b19cd000603780009b73111421f8421063534de134818f087e335e28c851104d931962ee85aa97df030c137489787da0f8c44b446588ca1472372c2b90dc92bae2a680c707b52ae62538cfb083a062c211817317dd108e2a5847082cb108c0b2843e9107136c27a48419082220a53dc4231479238e2a68db891b3238c46c4a5587c60fb44324a439572290c0e58aea93af29544eb8a7b13952b960e382da9567132c24e4aad8a9234da53ecb630e4928f6253843e946f159c27b4a3194622b9451e81cb156528c651881c7039a28da518ca3103922ab23d4c2bd05721ea2392c46f0e4a305252bc3ab19ad293e01f843c93b3088c12749d385fa00624e6c9d314ae293c4e6407f80fe02ea4e9c9d913a6037c53e49d981a603544ec46138c2608e2431c53318c9210643182b7108137be15c82dc99630d1c4ff46939ac21a4c6324a6d8a4e32c45d048239bde29b240dc81b104537de17d8be0812b09bc04a851c9beb153469b4df38376127a5f0c225044e00625acc22b045a0062426c52716b1208e42682bf10451c1e5f0826a8e031c043834df18a9a0ebc116851c9bdf37bc54546ff856e1bfa6f7c0d513dd206e15e82b91035023e04780910a3937b6116826a9b030af43f04cad883e12946564d2d8572328a46cc52911b115d669685748e030f8c1f8870091bf0484208489582ae3602388c71107de0f9444a48758e6e0f9446f470790ea0f943834de9890237a26f5c4b31bd30af45ad4de7877232626f2c3e307e21b5a448c3ed07c61f023e8c3ed07c62242392c54908d91c4638883e10e491b763e883e50db9378e1a480e8901f11dc240880e8503162c1404de1841e068a248c4170921377e0d58c9d0349377623c88f498c30a0c62c44ad8b2212b463048e782ae239a6edcdcf0499376615e82da983b12cc6498c1c9a6312c46984dd78b0e10226eacc710aed320e15e86ad1a81223629e8c828fd30c444464679890a1fa221bc679086d374e2a4851d0853109c2144dd182ae10e2357c5270d5d35d62c78d749b9f05840b780189b9b152c0c58427066211c26e5c2130a66175a6e4cb8704a536762408d9c9b8f01541bb41b383ca06ca6e2c1eb0c0d315e2968c569ad30f8c5f344399ad20ee41dd843896bf154c5af867a914f08ec45383d09b8701a433184029b83084c04f823a977f00ec5df4dbf8512157a31bcd29172e3582275c1fb09d618dc16d4dbd841e069a5accb590aad18de2d086369b7705c42204db9875a1472678c4b319e113a60fd84e89b6f0c5c22041f783f207dc0344db5883a35426d3c5491b4d36ce19983789b63053c6d7c41d088135461998d509b5b152c6d34dab894e33ea6d4c4a70889369e19984709b4b12cc2734da3801e005c18d4da18066069a640c521083a32026cfc173088936760fd859e992b32542aa4cfd8a52106467e8cd89b37186c0bd8d99842614b412e4d978a4e14b4294883e9b2b106425884929b27135c2354d9185fa0e126c7c54b031610742364cf199262e6a673c33708e12d866a082bd19cd239e2938b60914f184432f489b914e1204243889a914f239c24288a696c32e6c281cb610d3a140c67846798a0219e26c6c6a716a1362e25784f698a712a46294d8984262ea26c3c519053936165af8552863b00f418e4d838846058c21f4ccd894e33326b9c5490a3910e66b984389b0332dc11f4d7f80f233ca2cfc59f0aa92b8615e8ae0993332646694d2b9abe11dc695431f807e0c7a62bc2130d2a315a6bec5090a1611aa6bdc3cd145135e608882d107f2144c2bf4be3882a14a45f14d77842614dc2834d75841a0b9a6b9cab1047d35c629f8ba29adf0eac6654d6d882e084c2998d610c2a183c3368507076a10e26b5c15717cf2f9c5a84d698aae1a74339861108720efc11f4d678b120a026b2c54906660f5266ac48519a935562948d5489f307d427c4d6382ae358610982389abf106425d84909abb0e7427a4d5b8bda056a217cd3f07090c26184842e9ab3186c12e4d57835a303c0f141138766044c1fc4d5588ee15526a9c39d1a8535462a4846a9a9f0c0c1c246ad8d5a1ada5bccb79023a0a725f3c21317cd11ce23985568efb1204242877c8907120424188a89893189c2938c489a9b09ec1344d4b822a10326a4c2b71921351e15e8c90815b005400880ac847b084c11e4d45875a00626a1c58d0811350629982bd0aed306e0c5846e8c0310642948600974f0ae45cd8b9118352dee5bd8ba71735) (ReplayFast.packedGroup 6 0x347c3048685142e071451681471ca1001650d8199151e28740f489c90cea16c43068a2b145208140c88a130d52176c2e58063000a28b4508811510c2322c1008d11038e28845ae8a16951f1aa42e58205023e047441f8a0d1916288403180bb145a35ec6464861822e045408c85f7141a283c6458a1d056e042a41fc11f023a28346458d1114511aa62d486750bf51a160f58eba8ceb28ac1628075009e0da45134205907e0812316c047009a01dc1b08355144a287c5b38a20840b284c10282c48bef045c08a8a0d0172283a102c5f71392008412b8075008e16a42e58205143609945158a0d0d5200144308a0e840b046408f811d1422081450641278992272475b8a111436068450c82d900f23ad409344c9944e2a3c07281171421018e26481191422018c06c85fb8bee2722264c5f7139228740f98a1b032a064450c8a2b142628a403a84e100420e542b985c5180619ac1aa836106ce13245108a1f144a111c5b342c58c5a2862031c5f714520e5408e8a0f139201cc03185c0800b18b400242058d0a283a002c675145a27240398a1d143207a416c8bf904ae0b145eb857105da183461f8609040a0a4c0e284dd16c6136426b8467091e28842fd800514512fe64e48a1d05b207a4039883f142600845ff81c5038e285c0a38b5d169606f45108447092e31145114675939201cc50e862d1432138433a860b107e2f7c5fc8a128c5b065450d42c580e60b6431682c4800b01cc1aa83cd072200140f4818f14313aee270820480c7272403181f303d6287450c8119023e04745088a0d191628a406c818f1426008402385a90b963ae675c8c008b83170475cc3c7144d35ee75c84671af53ae61e18017067e35ee6bd8a209d6f02fc2fbc199143502fe50a8119143a045c0f78115141a28a412d8c8b017e17445da8d0b1d6d02fe05f8a26817b17dc5ba80bd0176096c645811d14393ade4208a129d6b07a431d4c898d563222759ca191d1f068450d4d13838e080a430c115142121060cf8a1a8bf3283454785f8907f064450d4821904227e41a78b3490430d0c1a48a04903300ec05447bf8952082474747b79042218415b883e8f6320f443d82b710b91eae3d5881f057e21123d5c2bd0572205a3d4c821057a0ae440c47098e121eac3d982bf0f7d1c263d487b1056e1eda37fc6e50dfe1c22379cd1303591b9637286f29037206c420473985562de235cc6b9013e1ce2758c0cd19a13abe4b483bb126d3ab61e480bc9d57271c4d9845512e53aa601f83209d1300e4605c5211d1126d601e80ae92eb14840078c0a92df25bc226844f136925be4ba844b12dd39ae01c8e6a901f203c1a6836712253a9e0888d209c53132c714474d825a102a373c6c7013e1d32372c6e50dcd1d4e36787529d4b062c0d54ea396a22e445a64ea182e236aa639cc731a5136fe29e8dbe9d3f082427b4e9d8a2a14642354e9b81aa2992501c44f1405349628a8d249d33284c2198a1e99cb144428a8ce48467005c00a82329d2f12147294e958556074c151c11d05453a4e0db82ab1d2301740f04e8f856205a40ed4dd5857237546f7480f9236203c4de4e8d8ac615a427e480f869e26ca403c80f100e11ec4044bb98a5a2ee46b04bb197620caa733ce6717ed3a2e26c849c8be717cc21a4e8985fa0c82743c35f13553a160f881e713193a0e1a98e818632269273fc319131d39f660b83769cf70dac4d54d77882a35da73cc5210a3e1e5a73bc5630ad213da73ac521063131462968c509ce704b42064e718ac61022737ce671cc539b60198b6a9cd714845b54e6986322442733c5090a1a045c1ec4e638ac61032730c52107e2398473187291ccb11ec3954751813e1d42731c48108ee0fc43984e618ac6397e1ce84089cbb0fc438e4e5b8a9609ca64ac419096211ec64a4e59829206f272bc157086d39560b684ab087d37d66fa80189a6315142bf447d88fa34c2344c1e90d112ffe5ff8bf89ca733541f68d8498770afc10d8296956710945594c2f811a02441fc48d784ee30ba43ec4cb18751cce46b83e50e65211e0f78184904321f442382bf1041394624b81bc9693008c17a8b491c9f01ac0254b9f969a0adc5cf4e4d84f6392e0c581a49c93187c330825f0a0a0f4a639cc7118e5021604280ba9c8f05240dd4bff97fe0802722c44f0b25390e1b58bfc865b0be41c6832c9c8300740244e3f86fa0fda14cc21b05313856133826505c917f609b81c70bf917ee50c8a130bf6285a623c58b08211106181833e8013311c1968009176502d605a810887fb15e41fe8d91088112462518e1486ff139c1bf84909c7b00b40d145978b9a165c1d3807e9c7703bc5f9c08b019d140e04f8bf2886f140c27f84368a07140c2aa4e3980ea160c0254e2784fe08347134e37807e05e2618c28902e238dc126856d0ace30c421f4e378a2a14642ae8565087d0c0614383009c6b2f8400c80a5049d38ce1568c61050604646ba4e318552094a717c2ff07ed38b613b82211c57152c0c587069a7705c420e8ce5849a15b421f4c7d884e0cd42384301894e05c46c18b69087e0944180803d014a00622bcc51719ca0ff20a5c14b0af11b7628d851507b117766f286dc8213100c08485dd0ccd19be25b8c7d0cde34ea714c42508d9389e0958e2585960b92175c2ad05d5388e1c183f69c43))) (q (q (ReplayFast.packedGroup 6 0x19d62978674809f01d402748f3894e387a213c549084d238623384d491b301ac72048ad803a393a452c54918f9228e06b8e188b730f142dc47118a9e1c4244ec4a3184d21f6250887c812b08b404a4821894237ca049c0751889003600680928e23149c46c46438c861c42379c6f3035501b6036812486970dbc07b42e582560b9207bc0f71c0907b60f6882106a60d2c1a289f683db07b444e835f06ae27f244ecb2f06ca27d20f6c1ed1661226617d8bc490c30adc3bd48478c3e0972420c37b177a0de241fc41d1b251dee10d865a8e4f324c2aa470f896e2d6a386cd5b0b6d1bfe55c8ccc8deb2fac6f741ed83da2cea372c39f08111aa635488f5097623ea354c4b3096e23ca342c8f911fe12c447e427984f238d40538ba48ceb106425d84588ce3004419b465583c6076415581c28ca70abc6ba811918b119461f887268c9f136424d464387da0fc41f1870c84c302dc130463f82f62e2a316c24d0c5314542ae460997320972033c4a300cd17f610d869489ff104c27f8cc1093917ee1f8870e8bf31464116822b199230622c4c5891d3d17de6688ccb0196325a2facc35066d176e00780130151174e2c88cdc8ba3150c2bf4295852a17f22e0cc41065516f60488d4489270aac0db8b78852f124c314829689f3163463b40bf817e229427c848508fe238227cc8a509f223b22cdc055035913e621888a51bb913262408b5a892f12940db82ab03c110f621e8d8318aa33246cf446b9ac22e5c6a04469883a36da232c22104f2029c128445f8666306a213c427066a11aa1cdc42509ad0e4e1588c6e871f0ac40b488d68217042c51f8a33038e28e2173c5650ada0b9a1c0c2a705d10c166fe8305149a038c4e8430581ba035c4e542c58a26146c13641ed90420d6c4ff413983da04e2149c5231c0109d6257849084e301e4303425b84be0f1c5ce4205857e086c05b83eb14d907460d88c3a830b1a9c4268639095e13e416d4181856a21320a4c2130a061a745a94141895605b467d412981a202ac4eb41278dca1bfc15e82bf0de9042e0858ae703962ad2085c1cd03922aba078c4ef041d03161568274817f2264451889d115902f61118e3080f70794689407784fe0b92033c41f0885018e25281e280930d541c9400988c211a428e400788be1192002c07301ca0122001ca2900ce272400483410006289400280d100ae00cc50f8359145500160018a2500ce272475b8a110716018c0028a15000e283408f8a1d03de01a42f480bd0251001e0018a25071600241a08063000e28840028a1500ee047450e81ef04b601ec223833d07862f4a03bc0671392001450a807703ce3aca03bca0f000628941c580630b81019e0048003144a0d94513400980062894004838b145100260018a2500c6019c5088009143a047c08e8a0d191628a403b8bcf144d00260018a2500c600244e480671422001450a81ef00d217a405e8127025102f616c8eb280f7001450a8003144a018c0f7859a80ef036c5134009800628940318009000a28542de81ef143a047c08e8185141a283c6458271009d019e0018a2500c600240028a15017e04644e48a1d03de16f2031c07700f6018a004c447000e288400489c900ce0db45158a1f000e288405e8441078603140348663080628a2062c005142a07bc50e811d016102f60018a25000a285451182f50736194c328864f0c7e190c31d8d15070207b40f38a13091e285c50c814103a206f2033c0071442001450a8339067a1a0c00883050786015c06880c5141a33d450e811d07fd002651384c9029228aa003c003000e283408b840a800f289c0018a250712001450a83c9000e284405f8115023227245078a1d00ee19c2003c003144a0d2c1c4807b000e174c32a839a800f036c0028a151d5a20fc0334003800e28640018e8f1391001e515800313923adc5088005142a079c03c800706820dbc510844f02160022003c39f000627245158841000e02f40bb8e991b521dea05ec005142a000c4e48a2b1082284c09a81f5034a3adc508807903ce03440788a27141a060451483c717ba02f4085838f0306288451184470d0506060028a1503ce17342fa81810306096c223844f143a288408e833d19160f0c05d40079456000c4e48007040a36ac5138b6706a22882102c033144e0d445b58a20800f28ac50f835d144d000e5158005142a001c0398a11022e045408c8a0d141e287412d84c90bee30442e88b7500062ed42d7862d088e211a003c4c9000d061608c811f142203645064007800e289c0a4c005142a28a41b4804f0b522f7c2e58ca9143a047c08e8a0d078e322c05d40658292070a003c185145a28a41c8838f1442288c181800706821a0c704839e800f0614516806514520e4451080070b5213240274185872a28a2085c3911451019e12d8a1c800f2f0c2ed85cb00ce001450a8205088e2f640c18185142e04cc003810b141a096c50e811914223ae4514410b8236283c514838f1446125c0e18293021508162e582c5143a081451442c58232047c08e8a11141a322c5148c01071e0f0c2208a22840b01940338005142a0e3c51184410bf2051e08d80b0800b17ec26482c5000a01e403a806394223adc4e440058d52286c0cc8191139228ac50986750b6228a43068a8f143a07a46558a23000a283408b8a1105b2) (ReplayFast.packedGroup 6 0x15ac72c406f8fca12143f3406580a20614032871307c60614115816b05a601440c280650c9606041334051830a05ac018805114aa05ac018818500a20b4c135818b05e62e8434d82a10846149c2a5884d056a2fac1fb83f9182a046c7054051846a06142a780510c8605ac16981850aa2062c2a5827f045a099c15a889700de1adc31c82dd05b604840fa81a51a3a030c07f406f8aee12bc0374051830a05ac169818b00a208dc3bf42f3895e08aa11bc2370ef212143c7423782d6152c7148527046e14143c1422b8316152c037ca2100dd01460288185830a38b43a4418582d600c43be854f030a1c040c2816b00621df43b7876d07361af20c2c16b0efa10e40c2854b031637942a88e2907c60fc43908dd10e3906160b582d30efa0e7417982b5045606145d0443984122962179c52b0a4e1df417986c30a0a1e3a179c77d0a560d045d0869b05421a7432b852702d6152c0c58e29088e13741d182370736140c04f84890422086410b8473078219f472d802b0b2a02cc17983d2846f0e8c5d0869d0a4e1b24362841708be1a5411b84388a5705ac169877d0a5619461f186508a5705ac169877d04571e4c29587990d9e117a062c119023e040a018c27b041a194c7268ea50062389c64e4031806209ec0c5854b1b9a031411581788e271fbc24288008c971fcc242880c830312bc0c0442390e6121443243eb8e5e1214389426b90ce121443d422b84560b2c135406f88da11bc28585f480cb09fc0c5854b07d501460b5826704fe265c0c58acd0a9608b40688e2904ae0ad43c88051085201bc2118c35023e08a4032811d15122ba43258a9685a70b4c2be479183163a940d481f5029e2d3a3becdcd0316152c13f8055045a06a46e782671a3a0464082426784fe062c5ce416b8f0605ac23b84810f3505ae0b58783090a099c3bb416b8a9e05ac5be43eb84422fba0b5c18b0a961e0c240816b04f61e441f5877d0e9e373406243eb978a1e0c2408bcf07d61b2a5e7cbc50f0612041cd86ca978b2f140b5c783090205ac3c84505813e117e2ab847317521a7421985051a1905ae3c1848102d61df422f8bd30e9d117e24086cb07d60e6e1d1809f0a56341c34e8657073611ca0b5c783090205ac3be439b88660f02133c39b066630b469e83dd04ce108a1cdcbcf0736117a1c0c2c7070116ee1148273023616ea5f5c54b0742145c28d842304e60c9405983d297a7062c2a5822104ee09bc08f8bd282d737340c5854b04fe015475281a902d608b61168df897bb161c7394bd7823609ca5e2c27d17892d3e5a782da97a7062c2a5826b1bda37345ac80531d4a06a40b5c16b041d0bae1108706818b088406282eb011609ba5e7c18b1b592f160c582cb173b030c134446582de1192175cdcf05d50aae1558d86972f0a0c4ec822316fe05840b78b6b0a4616f45cc8dd3084a02945cb4b998b7a35ca1d6c3ad1ba52e5e11182a716fe0a0c0b78b8713b22de604680a896d7088c1418c7a96bb16342064b5787e21c2a5a9c3950982048c6e14b4d850628a227fc1af09fd169e2c88cc282730afc10d852714462d446a4869d0d361a9c2d386250c3618e41ca8c3b04ba2fc403c8138968b0a2c3294b3b8b0e35e2598c4810f112cbe2c3839f081d1fc608e8c2a8dc31fc437083eb0fdd229e29c88a68e4f07ec3934b01890213aa57ec223050e31ea2c0c4cd190e16042898ae7823a0fe2572c5870dc92ae62a38a1085df0a0c156820702d20bba2c4c4a90b110bbe51481ad16ee0bba44fc8251ad61f1a3f4cc6307ed15ee3f4889e84eb06bc13a44d189a215ea55ac58d1ab911f620c847c850b0a14156859102620ba2557c0d91471229e05b8213114d2aae25884e894db11ec5364aa7842614cc15e8d410d661ad464186110c3e2fa412f4a9f82e2348a547c2b715ca2d32536c52909621c9a47dc14f02890a4e254829291d30e5c25884e6896b391c24f4399896a0e64273489b8af60b5226fc4df09ca2c02241c89b11d2120c47d48358a5620d252cc4a917a1293615f884a91c7238c6fa4a3f86623a721d9c51d07630ecc1d8801894732aac5538455153d28462c38a10946704642064a2d8a523252040c08118ca011a515ce9b13c922b602588ad003e000a514c2b11989289e1e38084944b222418888b68b0701d42c18c3c8eab1d544e8c9d10ed1288e5a88b571a8123fe66c8c4b1b2920ce01983208de3099c0c646e990661bc41f186e890670f941f8883291f30ecc05448f1968a138457e47dd91f223fc23a88f08fb71f6c3ee84750fad1aa60e485f0808f007c03980df008d1a1635486848d5b1ab46514a218a2a146423649f58ace397a304c60905b9188e15b862313e9287e08c8d30943b05b41048da902ca348c60b86549437005400880ae942f0ce467c475593a21d520b5c15f02d600624e8c9d1142e1dd250ccb891369285e15f8756942b119c19c839d09b1284e1a0804a8eff1dfc2428798942315fc08c8bf6941f048420647518ea21b32506c56711f927fe1d583d893fb2b642f88af093eb0adc14c49d185720adc3b049cb94b2383c53f46f58dea2e821ebc3ab0162046c1eb4495892a0fda4e4c2b90d5d151605885450f6304742bf47ab8f561ec247ecd4b0161019628a850f00c91df63be879491eb1454032c51b00c920d629685271069)) (q (ReplayFast.packedGroup 6 0x173c1058065038a00c42a7848707be120c41d816916a21a6c5aa861b081e2dac43c8a231a52130416f440f806220ec293844710b6086c15f884d04ba12bc0bd8a2116fe04e443c43df814e082c2918065141a15242548169006b08243df81e3005a069c0c48bc7044602f401a85bd00120f52053c065141a082c1ef8169050e095412680a717c2135c21343df80ca2834116820a85bf2d44353863914460e546a382711bb108b6291816915fa0a1c3df88f50499082e207820b0c960fac16f8031045a20f216fc031090a2094116c52d042632ea105c40f092a149c20780650062173c1058777090e08b2105c20b09ba099c5d086a70c721a6c5aa81c50bf621aa105c031041212a42938a0d0a92153c3f186eb013e11cc0a783ab03c600b40d681a705220b7c706820b08ce045c1ef440f881e192c27d88bd006212144558825082e14b422f83b718ad103e20785cf07da221a207c065038a173c207842917421a6c3538b550c7217843bb84870bf621e22f0c5cf00ca10a45d086a70c721a6c5aa81c509ba17842fdcd2914460e546a38dd90bf301e46e245e180ca173c207886a885300c4413440f941a0a1614582070b4d01fe51184af00df163427b40658efe0a1403283ed16ad0196142807f0786173c0328b9700621d6c3b78a23095e109c0374065888e103c71980310f5615442148065027221aa032c84500ca288c6a38b530d5d154640f86eb1072205c4e486f516a62132207c0310a9e1ddc243848310761f5442d8b5117220742142c77707da00c403f840f0eee121c24282850f2a04ae16a812b18c10a160188777090a0a143d58287161110a643b813910b1103e1438523044605144ec816102de02942148b9880ff01fc325840f0aa20fb445088ab1ba21f1a207c64b117a00c4242889e80ff01fc20784958b9e0fb42fd440f892a173c3fb80310b9e2e8434d861b056a213425785490eb63664109817b196611b40598b7280ff13ec0688495088e173c03f840f0eed01fe018874b00fe1d6a207c5cf0e96173c15a82c9041a3124207420d851600c4106875b17ce2e840a7869b1b3606922e7c4850eed12563bb849507da12142e7422d901220ec116872a8b9f1d2c018875b0426149c6708ba8892b125427dc3ed0eed12563bb80d10786111c0188485090e2e8434d86a716aa18e424a875b00fe1fec3f58d471a8234a46ec84bf0982136e03c8dc280ff2e8434d861b16aa1a7430883c304262f9c11d876f1a82218c5c5807f0b9e13ea24ac79505cb0a2c172440f890e1214018854f090620ec3ea81d110b50b9610682e4845b084c65c4031957200c2066c517092a321a064c0c1045a064c080408f811e02a204ac41d0bc20bec6734051841e0142018c0310bf2348c0b880950c4211ec3fc80cd07e200c42fc8d2302e202543ff80311a4605cc44e84a30a96062c6c785e1095e0bec426840f16b20ad40648e5a812b136c01880cd0bf2348c0a780950e221b0a04ac0310bf2348c251841f113a033431084db0a42152c0c58d8f0bc2390c17d840f08ba02540cd809f07e229c42728a608bf3188423d85f90f09033631080cd0cfa11ec3c240cd8c4211ec2fc88c50c4211ec2fc80cd09a6136c36383e30e2e22fc13f84b316291b1e23d88b08d87027c1f884728cfb00c444e8d2302e6128c6c1841f0a42152c0c585e105f62d641d94621819a1e2221ec56d087917e6066803109ae363a26dc03109b614122ddc17111ad141661b8d4f1add136e2a68521083e128c691889d0cfa39546c184231c36322417f82290969108e0b981630031103e67d8d8302e60062094ce3f1abd033601884a7019a2f441ce843d0bf2163409482631a46066c0c780c904d2046420742638b1a220a094c4a7087a152c6d5818b0336108a066c031094e318c066841f18ea0fda066c0310dfe129c131858d0c4200c40b984a70b76063c0ce819b019a1b1c60c8a1909b61b0c1348505023204a2363c5190a223154211c0c904dd0336066842284c700c437f858d094e348c3108031094e1bfc691858d110600c425384450a9e1bfc6dc8033087e144428c85bb1432318c2c68b6719961b1c13f81950a0a190c367826302322732367c2730d93045c20646c789b6335c361811913ae141226dc54f022e030c282864309b51b0e09680fa8847153421146bf80aa09fc0d6467d8a42107c6f845bb84ee08840b88b69087e09442108dfe8847129c631842307b6306417d85ba8cf3045407f45bb894e306460f843e8a5709246ff844485bf163c15a82df1b162132282c6bf08fe1b1a26dc9e714ce037c55144238842285a1ffc11901f905ae1f18e5c806300c46a9816a87cf0fc41f1871e87370e745c98bbd18b500c61cd803108fe221a018c031116e0e6e242803108ee2222179c20919bd0b4e1d883fe854b00f4190426b8942136a133ce0d095e213415a812f041508de25084cb09e908be047825283e707cc0f58af8845715b451b4185823634820c0c58d11be0b72018c16b0062152c0c58e29114a01be1c28c3680cb1bdc24286fa80a300fc6d0403182d6153c018818500a201947168713030201bc1f386e0830319e43f5406f82d60b4c02881851c5a1c4c683869b0542192c0c5822b0a4e1c4c0b5854b1c5212bc42682b505722fac03782290b76396c08d822f054a) (q (ReplayFast.packedGroup 6 0x2da212cc4190c020c9c22d82591a090bbe6f183c085a3106425e832908ad076620c8a2d096229b40d7845903ea07640bd8e3c804f01ac013425b8a62096a164c0870b2d0ab629c8e48804f009c614428586aa3912141c4a51d2508be1f38732845b14d423e421d8a9e0a4401a8b128417163462941c7807a308a095c3e307e21be2053c0a7025608740e3828718f61454105421d856208b20e3c0a702560a140e3412b814e05a409580bd056208bc2548209043908be053812b16d60e3c0ae858705a108765fd81e28257029c0b4852302562d345bf820711ea2fec663420b8a361fc41fc42038662135c74e412b89ba04aa0f2c565081104ae053812b0872071e053838f02b904ae05382b102d204ac57280a702820e3c3bb803507da0b54105412b8952082424a802d03c5029e0538171025633ec2b28e72825704ac05381711b5610746dd81c7050631ac5d68ce5007a37dc41f41d1841e06b20e3c0a702e236ac0958cfb0ada16ec0aec4df0f1104ae053817119f615b420e8dbb025634ec12a8227007a02a209ec643162504ae2a180a702e210746dd8523025604f411180bd0d5637fa09ec12b0a86029c0b88cfb0aca36ac20e8dbb086208d401a854f037e04f404a81950332190c57a8ac315fe282409b81e5038e01d4010815b02ba17b42ce85ef0ab2182c2d586a30406012c2d083990b8904f650f8b2e8257150c0538171083a148c234812b011e02f2095c0a70a8610746dd831508d205c467d856d0a46117c117813c814f38b423981d1050e029c1568d7505920a1c1568d7519b604aa053c1d1050e029c0e8828708e6087416a80350f1a1dac3ac821f857a2c2a10ec4cf0b0a226c2be41d188e638cc2398523088e00d42a7858d03a20aa466d821f106a15bc6a1839d09e213b43218aff168e154c3c681eb0d3a1a6c2e886730c360bbc3c3876b0eb21ddc25f82bd043a351a177c827115e02dc38a421f88e6336c01a821f0f1a2e6c34e86730eee1e0c66a878683a311cc0e88cdb05aa00d42a78d43073a190c3bb820b86322ce459583110f55074622383c319b6087c3bb803506320fb40e888310a4e1544729882a83a30b5401a852d0aa61a74312820b05de074415e8d3285df0bbc427420b85aa00d410589d11a65087e199839d05fe0dca10ec0790cf6334c0158d7f061a097410e821f0b7d07460e887b885b32aa416c8b2a8d5f105c64c83b50a0d11ce23987888aa31eac2a842ef82720bba19ac335053911ce716847281472a6453a8aa9014628222a2c2b91a5d12b62c3854488e712b423945d184460aa45898a911c76046c6e442d185a21742239c47309bd18862718b2889bf00d43ac87870ed637ac3c644738a8600d43ac852d0aaa1a8c2d08c87095e139c1cb8dd683130a1c5f086ae827b00646e7813c829b137c478403588e600d4260413d831206fc0a64035806a04f2241c0b1090630da1fec3c1074622c201ac03508be05c421e862108f61e142348cfb0ada094c0548091011a0ff2357ce350026376a21ec17108be0a1c128824d014a10f233ec8ef08ee23da338c4bb1445117e28c8225044e33246dd42e587820e8c459413d8e9200d422f80310c421d643c382e5027a0fc4360413d827a027c36042e580621d6429680550c7e1dac1728bdd0f1918fe2c88bec88d305cc23442e5842612cc1728d4108d607d435a814f034e187c31f464b87c61e3a310c4730f1117d61d58d648b9f0f8c1f8872285ff36cc2a4833305fe20ca22fc45f08e61e2423d878509bb150c508445f89ba11cc01a878908f6117c2fa878488bf11cc3c4847b006a137422f8d9106d61e142e783f688bf11ec01887590f0a36c422f45fb826204122fac4d71b690a1615782848bc30f8c46845df820a022c08145cf8a26145c6c945bd8e5e1bac15e87028b1f2a1c06e89e489bb11cc260c78909021e0a17fc2ff07a9020654a89e51542020453242d386f20dec19883208223044416944959792069a243c7a90f6d098e1ce82628417082c41e44838236353c1ee429d8a360f52053c22305520514053829c83a3210c0e8886e853b088c1548145170a0a72239c58d1cbe00d20c0c39d0301117e3c08d690e9110a615884a90f7e05a41048b4b03c6069c0d28287005905263e5886d02922142213c4a91439103e60b81e2806b1ddc23f80350f09033628880cc87d7189431c8a8e87bf06340d242a385460a72177c7bb10ee074442242e5857a37646388c78806b1ddc24380350f11099e05580028467183c30d8b8a814f04745c3407f87620fda01ac035199a129c6c887e8806b1ddc24284871172336c01a40658bea08cc19b4035806a1ddc24384850f2900d601a806507da0f8c44240658b9e22f401a80650b9e029c21484a9041201fc43540a784ce163c5a282ef014d01962e78065085222f43b782bd19220b7e0908b5c80cb38cc032420d8ce2015a032c5cf00ca00d42238031106a209c3cc874b0aae1a9c31c869b0c362d545f382130e7e1dbc0a88a231a8e34a46ec8b8b072a01e42ef420b90f623ac3ec885d029306c475140658b9e00c401a883500ca209c6708d890e95029e01888d50c960fac0a4883c80cb173c17282b50e9608343bf4035806a1524508403589f6082c2918065141a152405382df02d2173c450848711de12a401a42df8eee) (ReplayFast.packedGroup 6 0x96210800d010231ec0b4815b060606243aa8055038a0b540688447147e0cc402e841904aa29044f28ab7160a2c1c0128e1084ab27c45fa8a4882b71084006808102d20c0c0ad87770eaa0c6416a879706222c0a0adc05d0eee1d5418c81c505aa034409683ed163a291c55e8aa50056179209bc68509a62b044f98021009a16ac2ce815b194e04dc56d8b4b15e5091655e8b1d08662caa040c5610102108429182450f150936250847b043f132c55a4081801a10841818523043e30c40b88255049a029428d85150a3208940408482843f1e0c210821f061b1e243b587550f1a1d643c284b7052e37a40a784950f15087e21082d516e21e2c3c4876b0f1a1d64240821e860b083c2cd430382de329203fc38300fd0b9618888ba8103019c25189d309690036040800c85b3173c580816a810305140b789d9022602a2006c6c101021584006816914520c340298c7b08420b541728bf30eaa0b62172c51519c5091627c80a2801b1084241800d045b148c27c400d88420b541228171001a049c06ac6cd0d8a1b2c2408b0a801b091421082d501aa1d540b8800d08420b640ce878b16122bdc2ee822d0e01003600680ce849f1c0437482bd0ca10356122817102de053c210808101aa0b94127829685df11843ee42d98b1e2c22127c7ab10362f8c243424588420204186805303a1072623a873681ab0bbc00680d5019d071e5788afb03922922040c45f0102088c0a289d902de071c2c580a9011a28cc14f41c78102088c4ec8473028a05c41bf831d07ba0cdc32182d90eed020621082d5010231ec0b48e07092a071c3aa8b090dba190a0e3c117073e102a040c1c7049e14542af8421038e0954127816f17c214540b082d5048a0204182812713fe0cd2040c24f044e0b5408d8117019e0c0c051881b010109160b88777029e091418283fc866b190c5844245844e1084067820f066a1bca0e3c42105aa0dfc1228c3102e209340e38da90a3614546d780670672028c26983d510361a143218b2c848b0dfc18e824483db07b43bb42458eee0dfc122811707ba0cdc18043dd8a460f72122c77706fe091426b43dd8dba2dcc1ee8ddb155a0ce2122c58d0a460d8c1808339048a0cda26bc39f069e1dda267c2bd0eb112fe26980a3097b206c3428b0c892b162c31643358a2a0cd2241c0a30f1511f624384790f5511ee559842510fa132c53e4303802a10ac054824f13b214544108303053911ce08d811f053d11a6111829f0236045408144618cfa11ec24088e488bb06ec7454373829e0a5e3c187890f0a191c3c641b1836212ec14b414d86e611740a6445f993a015c017825487c328ac54343ad8b2204bc17442458a4606b401d824502c20eb423081aa86cb06a4112818c86c71044278839e86b7272c06f80d914a10d3e1b283e106d20d741b189f6860332c45998b3d0601000657f8a9915ea2cac0008a4a86870d3c1a1834906b62c821a7cb1b13d20d3c58c445b894213f21d6caad075a00621b2c3e106ca0d7c1ab8a0686cb27ec1b28b3687c30f8422d835906b6282222dca0506c22d0a22cce0f13a90d0e4f5834313d9115e0c681a8884304bc2c8840c87370e6c4ef844b13c510662528e171d21061608f818487fb1b2c36286cd0d7614b464d43f19552282406c8a9087c32ce459a836713f10ebe01e808e8737113450143998fa223741f088a887270cf4658437f802a0044054430d98460952180cb331a0105360a68b4715fe138c5a142d985b22c3a177c24d049e00ec5b742e58666152414e83db049a093c1d7881885b3279c1a48b10838f071c12a421d8a7a0a242ae415d87c60fb428288848147028c3ac4149829e10da051c7870906028c066c3e30f01028e0a480a302ba0332051c149019a14b43b580a30f06029c3c286710f1a0b6474b877682bb096405140cd82ba03341f187f4829314b401a85550d4616840a4415d8a5a00d42aa869d0c222e541dd80cd8e9214b401a85550d46168406681498f1205742c384dd081223a43c240cd8ed600d45dc814f029236ac51e87850ce203343c64149806a052410e82e507c62002172c52d1bcd087610e864a82931d2401a81490f050b6666d839a84b30c040b885191479028e05186c0845b07ec2e7421d8a5a155434e8611172a0ef464c40a387e2028a0ecc4b306fd028e3ac8787043a029c051876b0f0a19c4256878c82eb2fa4431414996a21a6c29682130d5d035628a829d065e2f82051c7870eb2028c3b5803516a21a8c2d080d5043a029c1cc817102ea08b40a482d9116505265a886a50b461a6c15086a30cee1a7432b82590a5a05241d180bd0136076438b82ef07a509661d1852d04b108b65a886a30b4200d4116888b15562222116c7c30da61f0418687c482eb08741cc8171014e03545a886a30cee1a7432b852d014612ac0ba843f0a321084295839283b302dc38c822d0e2d05d61588171006a09540ba809b06160b940ec83fc81ab028c01a821d0732129c0b882ff147a10846dc8b891bfe00cc0678a7514122a4406a86c08733028c29687771d2e1e0a051c75901461e0216cc8b115561f22051c6c1016e087411a876b068200d45898a910236047c71d811705b2028c0d08afe861b2d4434d861b10c21a8c2d086770a5a10641688aab145a12c4536845903fe05f40d942ff894e))))) (q (q (q (ReplayFast.packedGroup 6 0x6c0b480090562094c11382250a2a084428d842102ee12940e2842500520a1c2918d5108da28fc067817b032a066400c806300720dec20383f9020e01040c486e90f1620d40958cb504b9010616a89cd024e2cac4f78b2d15f22c740f984e10b05006e02084af0842023c16a8009091e00a42238007050e0a2403085f50132006c0cd8191193e1d5456b8af9148e1aa4577401b895e018404c82d5091e0d0400d819503322d8c518870915f227bc55e8aef00ea22b460281b4803712bc0308099084a123c2238dbd0342006c1b784710a2604d470b83f68133062404c401b80c20b5400d806105aa0db405e822b103502f65958af9157a291c5938245039a13943ea409984061e2a00dc755003501060148425011e00240038061017a026474e8a3f14422f840cc8b63008212741b581e4817b00a46a8842105aa001c144828702de067c0cd875505a60e5c12c8b2b15f22cb426084e10f4502660148425011e002421082530ada159c24e8b6308de10241b78dbc811f088c15482a3000e002405e816f02c206140148191011e385c088408f817a1094237846d0662373c08680988037111c5918b27148e2af457c8ad7071201c46794009800e00240cc81a10052014c1238241049210942478447050e0a2421085230bb6023c0548b790a92303c031801b069611bc257811305aa06ec09a81890bba1c0434b820315c607ec43a413585aa28c43848135038d006e607813705aa05340c485dd0dd21c0434b801b0f150536603822b029a1e8a09bc29f0232102a00dc12b0b9e09541018621173d002600d85230842001c1448287048e002409b8bfb17e60e5c124824f094a078403181af03ea101c14b86e90e022e7c095885707ca1bf214bc78b09820fc4360424f849e062412cc5dd0e020b643c5424f8f1608ae16a84c10eaa2caa09bc007084a00a414385230a920ebc65f401b800e0a1c1bf82a5026d0026004803d000e0a1c127400980520ddc0148cbf000e091c143824108e605dc12482890842148c09b8397041e069c00488f91d4e006c15a8119026a08aa12ac16b0902173a115c22b0bba1c0427582518b9e21d2115ca09152217fc554413786f600a209ac4c10f1504163c684cf0ed500a60038289045602fc1438421046a04d409b802d0342067c0cc80bd06320b543aa8abf14de292457d8ad9163e00a40824135800e0a1c7028007050e04d43bb422b800e04dc0cf842105120a1c0d08199090600b411580638562018a115c5231c0a02f4115851b0a2a34947238e6d005a111c3bb82d5091e1d541ef825515a508ae12985670dc905de1118492826f0c6426b413582ee0e7c1a74105981a073409a870c801b0d6c22c89ce800f003408289f5000d0416082800704b2108400682a908bd04b63418339002e0202082c007025a04140b88a3d0a320942082c0070d2204dc6038007001a0ac41548421020a20cc00b82fd052d0416210800d026e04b4082800705520ac411581611b9e386c14bc081090508ae1b28250826f001c6a9800705fe1a4409b421d843a27a41aa8b18843b0d841a389ea83a30b9423f8a24826f108400682a9020a1ddc09b82d507fa2c0a09bc47d0f560c4409b417786fe0c7209bc4871036049c3d58cef1b2e0fcc6c2412d800e354c00685db049604147028456820b10840068567043a001c096848305620aa42658ab3020a08ac650822504a104b60068567043a001c21082b10552176c241810583762aca003c137000e0154210800d05620c1412580d5825a0412003c421001a159c00381770ac20ac415481d1049605c406a417782ee1022127c37f0641001e00680070ace2db2121c38507ed001e003824309a6108400682a90605090e210800d055215b45b480070486053c3aa82968487001c1a18007084204dc00682b1048601542ed824e8487003400385671ce6176c22b40078842120c09b800d08420aa416a80070eaa2c2453283bd1605043e08783f881ab159c3aa86c905aa0f8406a4007884a15b415882a90842148c121824b03a2014c02a80a9041e0cd4048800703490d0e2348250866b083c24e8b63034904de3bb8421001a0aa409b84190eaa05c41b94137826e0cd46188318866b04dc006856707ba04dc20c8421001a0aa419a839f16ee311a19ac2d5195e1d541cf8342826f1064210800d05520b5409b84bf1a460c6209bc4210906106400682a90ada108409b80bf066a1182234c00d05620aa42b68519044a1172230c2d50eaa2c7c59283451655106621084191b7e120a0e3c1c713f9117e18c877705aa0f7c3aa8b028833108400682a9153e1d5416a831908322c0a12ac2550be22bb220cca9f07fb1ddc1efc3110f050afe1ef82bf18110f7e40a82b910390f76314825086870cf41a143358d060ce4183864e8607028c16a84bc84ab2bb455d81cb1489093e10783de8407173c0b584c90ca10626127881a82b711342258ad4826f05c4033408188562082012c5330aee211c35a400d801a009409b8055010104de00681370b1a39ca09bc00d073e1d32062c1fb0cdd02060628468804b020463d85191caa02040b48495010205a401282090952355a012c08102d2071421082d5001a034411a815b0682015401280a3103604dc63d830304060622012c421004a0952186ca47070e27ba12ac30d0f05) (ReplayFast.packedGroup 6 0x134c15381c1019200cc06080cb94621ae453b80290f19030609880c081932e246d1831b13a638ba060c27b0346385407d40a79b72318c00882428003129c6d18d2300020abc0ed80a7038500066d185911a46010404885e311e60b342a387b1037a000203bc13100ed02f6157840e816b177c4da40a7895614842e940a5800e1d2201cc2830072125a04cc5910add024669180348113128410f407f80fe028a040c89d006901fe2c384d08033197c1e9400985ca15ea003c01900fe001c140800880ff0064350800880bb284404c8bf680a7159c2064019851200263c5801908420e3c05184a500120ac42918c12803300640b8805304ee01742dd856d00fe110c2888517044215e45738baa80ff00640b8805304ee317c110852300fe029421e803d1866368c28989d307ed01fe00c817100a609dc62f803d00ba0dfc05480910485017654f801880a700640b880418842348c05140198112010400c80a719b6001c2a5818b1c510066029801900ba053c0208d53006205743c38783016a1e1202ec01900a60884044852300ba153417581870179017606084fb01820c6402e80530112317c00c877701020df41fb807f11f200bc1c9407f80a6022402e8c5f003203043bb808106fa0fdc28982eb030e0c64232807f072603b416240c180ba014c46b85670ada0064020839d110502f652b8309186d02063c387830f0a34ac3c6407f87622b9a02ecab900a500660448053003202f4040805d0062153c09e808900a6006405e808100fe276402084a117a20584250819d01820a946038e1b0856126c277884081830674250842106ee0dec2a08441060e03c424d408182de058411085230a9a238c137842b0196373a03fc041003205840b7807f017a017402980310112153c060813d033a0ddc0408540818303046ef40bd8032063c029805d02de058402084a100620884044854f0a4602f415489d90192238c216808d059e0a7a064cbd1027902f600c805302de058402082210a4602f44718517019204b466540c9808200640c780c189422f4205ec041003205840b7807f032602f41bb83010eed017600c805d049608b402040bd867e0206220808080bb014c044805d018603fc08c826880ff301c1908e1b0101017604480190326035200cc0530032088404483ab15ce051c63640198032014c46b8089028a317c02084a10842176c1bf81bb054a02f401781a900fe017424e851715ce335c08d83f880ff159c19f807f03d902f6029808918be006461780a880ff0dd40cb845a8033022429180530442317c23280a50031017607881ac803310b4082851307ee0e0c00c818715ce2e72029c041001210842c080a28083014c11080891c56017406784210112014c01880bd0182141402088fb00fd03161f183ed1125030602e80c502c2014c23280bd01120ec406083f71c36353c6e3815c8183088406040c580a6033c02e8465084202f404480c907620fdc1be878300621e343c3878907720c8a03fc54f0ca205ac38085dd0b9e0314117405d80fe02240a2814f00b901fe291842100a600c405e80cf00fe0104110810702c205bc471842b0a2e17dc1eb410780a6235c2b38421006202f4067807f11fa01062a7865102561c042ee85cf045e34b425b80408193061c10781a480ff014c0678089020e0584064824b08ca01fc13c40c982c211945d2856d019205841d88e231b9d0326064851108b9041e029842108ca0884044852318be235c0528567085a041428983f7070600640c386e500aa3782082c3b3030e1c1a067cab900a5030605280c10cf2170a05ec053011200c458940b58a522d7a058c4b709d10266289811507f102262108277014600242c0827700a7108402987830ed61e243ac87650a5a0adc6ce873c80bb1e0c5f1878480a72cec004c099011205c40048d231d420174029842881331084003828900ba002404481711a46028c40d8a3d08263a843d287670ebe1d0410d87a103621e72044c421011201743aa40898112001c14488cf000e0a24044882f0012026405e80b105be086c29982dd0c4631cc6ea8635072a187c3bd80b504bd02c6003805d0512022442a4099800e0a1c14486cd011300242c682930012108405180bd00ba093404487610ed21e643a1879f1aaa2f8c34e83eb0d4d02263ac8421000e0a1c004805d017a028c12687651b2e1b0404c8205053202c40678d5508ee105434e8a3b1a0617f41ca80890211033e09c83f31aa61dda058c10701621e3a05ec421000e0a2443884210eea10843ab8421000e002402e82870ec61af404c82050532041c058876c8133149c05184a10c4e18ac34f86b70aae15dc1f984af156a1dda047c0db05b90176210805d0146001c144878a80c7128455a405d80120aa4116405382e20ac42558d1b02ca0c5c02e8dfa8013002400382890842120a004ca9f0011010634584e880531e1400dc4b70f1100260048007051210843c6878b0f0a1304082870f0f11002621080070512120c00d81690052001c0208009032a06642338e7d00c500260038287003605a400482b104a6089c014808f019e01042578289044a10840bb84250a463494198801900a6069c04c84a5017a385c0f08c1706f6101c4e686c0817b0b5425281c50682127c0e9875510460c32047c51506660a72020c0070512)) (q (ReplayFast.packedGroup 6 0x4545678acd078e02cc02d8ac501b62a6c01789dd0206008c08880a90076002a017c02f02010016011800480db16bc2f4806d025502665fd8a35064a03fc5408099015d03fe566805b158a0d1406d8d1913ba23642d486410b722b3a057cacd00b62b141a280db079230843228b750c7a02141fa8a930016023409a405b959a036c02d8ac7182e28d40578ac9021a27740858106815f03fc565805b158e2b3408789dd06a603fc565810f13ba0bf46c88c17146a016c563803d159a036c46c85a90b960c8469180af011602345408a9307920212057c167015d043e17e83711bfd03fe02d80ff072e04341bc8dfe821b03fc08280551bfd03fe0038a1a81772364095405b821e04ac17d807d06da0dac02d407d81162a0403e8acd01b6043405d85cd16ea179c2d7806d15362ddc4ee80ff11b1016e4ee8acb15a2007406d836700b503ee03680fa80b72364035805a826b001c68e412d93ba036c026412b97f628d2089c21304662e52088c6650009043e00389b4821b0f0c19b410b878a2b3a084c1091cca1cb2084c4770391041e1a98bb111b1036e0688007159a036c54080d70156297206dc0db01f7045c54d40db81b603ec52e80e1159903ee07d89dd01a2022c003867e820b001c05540db959a036c5404101800e02ba07fc36915a103ee0728acc81e3251c2b740ed829e348a06ac1fb15c1033e5a58e8a812b025440540cd806200a2065c0c5177103260b68000818f0a3432940c5829e0002061c42510fa305469c40c1806a33c204bc89d0182107c691803f0a42058c1d8809707f10306253842f113a348c0b18513021e386a04bc51d0286025c70d40bd81b603744ed40b582ae309200fc01f188901de3a88a6680a70b2c03b827b075a0b8402940a787ca234a03bc27b00ed02665638391159d025640984751021022632c83c080ff00ec0bc4077825e3892033cb2508aa2b62014c0070016019c24084210f12121423b8035012a01dc2c68099005221f42658425031e1c92038c1490015019e005814f086e1d22028cb550c36096a005c071000e019c053807f00ce00c400087490f0e395c21b873d02b2054c2938c99082e2e6c35185a10d3a1a04339869b00a21abc18787770432002c21c864d03b21e2203fc067006210843a4876b1cae1cf4252808900fe029e55c878c811308a4044407f97361a6c5aa85270eca08545bd807f076e141a044c497189a3a5466f407f974e0ae427f406780ce2cc421080a50112111c3c487590ed614b42aa869b0d4e186c31c80a700fe1e32053cbb9042637a46ec82bd171612e46bf8c50811300042a78b7d000e1d643a487850a5a33fc1df8a2e80cf1084051806708ee121404a80770112336c44740778942231403b8888812b121423b80a3094202540448776812b001c43687f91052222421c8ab50e7a12bc0ab846a80ef133455a40678842028c03b82f300ce10840038095014616043ff40959cae1cf203bc077012902662508cbc812b108405185810f1901de21080a30942163415f8b5b095e3a7c033c00700ce1d22038c0010f05019e473873c80a30f7c21a4041956233b2014c39d046d00060148141008200a42a58dab083a00040288daf031611c41b68dbc80a30104014854b1b5600040c58daf012a2294028831a80c312cc45f403984ca06b2014c041157200a403080cc805301843888091000201c401481c5000e00e43c0878d0746155435186770ed61d243c387890f0a02f42a28cfd11fe0b440ff8217036500e60308091000201c4014806700721c442aa869b16aa1dac3c687890f0a34b43b24071884e00a60008041000e0244691802900e202ac3b587870f121e142588a6d157207ec26986b914f101c603080290a9e01c46a9864280e3129c6918001000e010404885210f0e1e142ac8c6715721a7435182b30f1a1a0433b8229097619d46af8baf02f60df415a83f707f6144c5eb40619a461414020402980522ae402040298052348c020809100c2134c3c387890f1a12cc13f8b1680c3129c13140299a460004020809100c200a42a680c7199d01866d480071432010403084a714f609fc6dc803303521bc408040619a460004020809100c200a4063827f058a3ac2030cda91a460004020809100c209fc01480c7058a0262014c54f0e2200a452a83991122225c06284b30e4d01860208521094e28f428c8511186600cc13f81ad018634da014c7110aa61a8c2d0876b0f121e3401484e90e79000602082cb00e2081c00380411a460004053809100c202d40df827b0156290c0604071808216447108007008201dc05580011a460b5c048827b035a01840d282e71a2e10fc222810b19ae0dc435c811b0006298c52f8a7314a6296c5378071052902d62c88c7f1a2e09ec6a681170701029e2c8827d026218fc0538371016a17ea060c6b914d1000602080011a46057205ec7870f1230743c640a785d215b42224001825e348c000856d014d000600085910a420d8a000c0410002392c13d804081332d9457540019a46010400380010ada129c25580c90156030413d82e7059a06fc03084d3019500062228001095602f2000c0071432368c69180410122178c000856d018207040858099019309f42d340c1858e09ec17340998d7229d2000c0011a46178c0038a191b4601042908ab90132) (ReplayFast.packedGroup 6 0xf941c3401f931e00fc02f899106aa00244bf80750a4215ac2b185690a463aa417e8993003e0cb408685c9015a16cc068804e80bf148444c4037801206aa00bc017001214842b585630ad2148c4bf890d133607ac01181ab133204fc27083611c72071403f810d077a265a00bc01706160ddc1cf4017801214842b585630ad2148c0d5813f002e24944bf890d133230f42d585b5132e0ef4086807f038a30e200bc13f0a42148c01b846709b2057c55c8c8c801339bc06f877700be0024057801717fa042c48884f302cd042e737800901be005c19b801100ae042c2778e02821706844ca80df1cde005c0d08bfd015e05343bb4017802e02bc00480df0a42142c284851f08e202fc27781410012037c290851f015e02fc277805f0eee0d3409e8916802f017c00b40af80be0582004c05f0012005e0cb81951219002605780df1cde0cf4057801701be1ddc290851f001202fc4b78209118612143e94009828e017c28585690012042c24d891b00be39bc06f8c1512261ddc290831902c9042e02f8035123502be285850908da02bc6be400980be037c290851f001102be2b4850b1cde037c60a849b00be148428f8197123600d4004c3190012244202fc52101be0c643bb803b82e205ba00bc0df0eee39bc290850b0a12148c0e280170076067418f818f19ce0cec0574017838a037c7378017021605140ad8337002205dc02f890082ef037c737815b066e0044721877702ee0d8402f893082ef017c493417186d23a1a0b7c9a902db0d844e04169804600844b1415b828a037c3bb815b0bc602be05781651a1e244a0b2c34706aa24420adc93112520d54480414583422edc492410b828a042c09ec1a11329042e0a280170216037c3bb813d122e26bc1aa89bc828b005c08581c501be1ddc5db880f027b037c3bb8e6b069d042e06f8521125a042c18c89268217037c3bb83591261005e08581c501be1ddc290814502ca005c18c815b02ce04f4488416786c20d6448b415b8a42037c0e2810b028a059400b83190eee06840ad41418eee14844d783591d01005e06f87770a42142c284851f002e05044d283611226065c23880fa82cb05140b289b3002f037c7378337182a0cf400b839f10fa06f20b2c0df0eee14844de831913560d5c4e0414581be1ddc0a28355069205044d54145828a058648d8147834226620a2c0df0eee0d441a389a90283037c73a410b81be148418c810b01be39bc290850b0a3e15a400481450282305424f803512d6072c4be414581be1ddc1a2897b039625a20a0c965039625e2085c963039625da06fc5210a3e148c0b0810b01be06840a08145015602a449a890301ca25120a2c56b0ac615a4291895d028a246a0a0c1a1028e05044ae85ad1235051e28f871b0a42033436240df821605841a0895b02ca24340398bd5121a256c2b585630ad2148c06f814682cb2664737850b0a12065c00281651322113c238851f11860f9c4cb41658ac60dbc208410b82c20594284850f0232045c136810a82cb05840ca851f05c60254284850f022e046413941618ac639ca0aec1571cf1056e4ca814d86b2263a085c5210ad6158c28f85690a46042a0a4c5210ad6158c2b4852319c2051e055810c828b037c05580f08287017426c414192d6066c4cc413d86ce269a09bc2bd042608ec3088633026e0b7209cca0f05b904de15e861d0c661acc5c5865b05b634a46a081f100f210045e040b5876a02d2038c03100e104d601b807f000504be145842300aa177a088c39b0221019e0ad8066817707a40fe838b05860bb42e24077829e00c403b86050d1a02ec029876a80ef2e3434f8077047104b652688808257055c65b8d60824f1a1c1248bbe81531d4401880a88223278450084551415043e0b588d2818b03146b0410b8156043a05ec3f1017a042a087c0a9021b24fc2b7410b93aa039453f40418082358a083cab119dd041635d809f0e89040e0808007013e00ba080c1090e622e0439440c784261a645ca409797a20e742b0888d0342210204ac007052101de28080310aa9019636a84a90b1608d40638d670412162427e8c8508620c6438583110156147c1058077024e0b5458f8a6b08f2019437380970129019610e833d08c6019203bc4cd00ed030624780c081ff120427340fb8682074206dc52d15c20af40a780da81e703145f240db8122167a061c5550d3a1a8c30185a10177073c13a84e8815f246c4d98349135502a63a8802919c1028e69a874681332ee437140978996030a04ac4ef09da0e746078057193a003c32a4077873a16340558ab9095a14ec2068643025e028c148807680fb293c21f406d894e01b42c68409073a10bc3f4406d894e163420f8d230a4231dc04b849f03aa0a6c1fd405b8ea2099a01dc017002205e2017c8070129005603a81b500421ac2002c00514ba0eec5664005802a0014540805b158a2b3468c89dd06be02a200acbfb146a16bc2f480051502036c07d400580b62b1456680db000a0234549802f002a2774011812d0b52172c5138ace802b0014082805501322b1c00a807d025500be02d8ac5159a0d74568400580b62b14566800506be00ba002c03b000a00be01789dc800b2a6c02d8ac5159a036c036800480772b3c01d8a93159a036c5138b750b5e02a44ee80f3020902a606d80ba8077))) (q (q (ReplayFast.packedGroup 6 0x5c027839f003a0ddc008890b1232017c0d380151c3a0ccc48e84e10bc223b200ac0170012013c00e80111216017c0d385210a3e00fc47684e102862472008c04f073e00741bb8017003e0024290851f002a26244af8983086601342d88669034e00ac01f88ed00220cbc28f803f118600242908e6705de285425b898c802300244af8433068215ac2b48441067e261c0088b491246009c5e5402b86ee0d042908563088e0ccc2458e7302d5005600b8009034e0e7c1a08017003a007c03a804f009616c43348015088e387401584e112da26b4219800b091500ae2238341091a12240c58028802b00541cf8341002e007400f804f0a42147c291802f007e00ac27081eb11da38e40ab80388057013c01f802b0a3e232a01fc50b0ad2017401880cf006900ae02780170a3e005400e8b83005600e61dc89628057013c00b8015073e00741bb8341004e0ee44d6897700b22382013c51f0a4200245a580310d7e021473780a6802b0e7c1a08017003a007c03a804f009616c4334860d06ee25a44d48433005626dc0138039007e13844e188e11886123c00a897a807f148428f88ed00f600c45a5897a80730d042238e1d091213844e1402b802e25a4027801d135210cc1cf8341003e01d402585ab0bd60bd4189401d802e007401c802b136d00e6004898912d215ac2b48e8903c624bc00580ac80570e7c1a0801d123200244c4801712d2008470985a90c820dac4d8804f05f2024c02484470286270a00ec01d073e0dac73e401d92ea00fc0358017009e0e7c1b58027005600e40578965123e007402d40af805625d41a080211c2616ac2da805b181a24a202dc3410012148428f80930b82111c0c683e50d7e042201cc017009e009c1cf8341001226144af80210b8231141e48447129e00e40c6403f873e0dac73e8521180e005c1cf836b001215ac28f85690a46078c4da800b015e364401f895f0ffa05743a0403f891e005c0058569001215ac0f18027073e0d04284851f0a4602e448f805b007e1afc24c8b4a8173005c0058eaf015b147c05640af8ad200242b581e30a3e259c4c3892b015b07343a0406b802e02b448a8e8900d502b61cf836b1cfa25d41cf836b1226005c48480091216009c1a0856b0a3e15a40f18901039a30342db8bdb065a0cac22383c3031a1afc2ee406b921200244858901039a15a42b581e30a3e002c3a0405f921210cc4884027802e009a027c9c11236017c0278017068200244c5896b00ea008402585a90b96047c08c811d138a255c05e8a2712b1017e48d89c1007a017a027c01712d6246c02789b300422704004898b134601d40f4806b138901361a080090096013401580e317f624f2046c5210eee023448c89b10692026618c89a8811b1ddc290805f12260d14734405f8eee14841af8e82809f023400b80091236270401e834106d6069c70e804e807b15ac2b185690eee05c402f803d012b0eec078408d802e158c284857f138a268c48d896b004200244c581e900ea270403589b316ce05c426c804e80d70d4c1c88c0280b3123c00a404f8012246c4c5896b134627144e38075004207a41ca8c02807f240400a89208057002403a806b1245009e00481a6803f05a4488802b1211005e00b801f03221424285803f00be11c40138c0b0ad2193c2848a10804f007c01f805f002e064428f85090a1611c401388c309aa00ee4b78eaa804f005c00f81910a12142c01f805f08e2302c004852100ba009c01a84d3136626e448d898b12e6271c742838d00ea11542c983410631009e28585690c9d007e01d805d00b2005c13f828b003e0ad4013809b0a42143c2b5804f053e00a43d5404f8236045407e403b80b2005c00f827f0516147c3b9875f057a2f743d2401f804e007c08f899d077a267a00fc02700b2007c01d8950803f009c02c80d1003e0d04004808d1302243c02785a90b96267c45189a0811b009c02c803b81360ffa013c0270a3e00ec2908b7c804f016400b803b0322009c07a8e62804f111c06880090a42148c4818945127a250449c8c3d03ce16a42d58bc30b6a2f640c1893b026602340138134811b002449e81c503ae30e4001408b889e230a03fc943089e24e202cc07f0076005c0048521123226244d48075004630f42d585b50116251409381c500b22fec497408b8a42147c29180a880ff00ec00f801706ee021403f808b1206035c0708905022e241a045c523015501fe04283410012148406e808d03221a1c093808b038a253c4a681e700fd023604280e501c60374499811712690216290851f02021c6c19980cd02d501fe03f860b17be013c61e80dd12a501fe03a85090a1e147c10082d7012a00c4139871b01ba039408c894a8077007c1a08017029e00242b585630a3e15a4291803b1cf6246c4c589c1004601fc0788e130b52172c0428687011602344ab895901ba02e404c871a810b172c004898b01de255c0c8897300ea034467b89a3015a021408e8958815b0f1c4e2407f803e00ec73d83bd138100ee1bb801f8eee007c01d891a803f007c3bb803786c20d7448c401f8eee24440b889a8802f005c00485210ad615a4291890d131e00fc01b813f133238dc02f899106aa007c223844b1336135403f8e891886077a03fc997038a2434004897f00ea142c2b48993093e075c492801d0b82) (ReplayFast.packedGroup 6 0x5fc0f5802480d31054051815302b201e404c815700f2084c30380691a1217a435986b5024a184430f81748133084c29983951a821acc35a86110d2a187c5ca886301a60262051c415057a084c29986371a5219740a58c7302a6056435980790c222e545f480998592192204bc8c5119a12c44644061812e12dc03040938ea6041415e8092812f231c46684bb1181004e03b840c801f004c007842d0372127204ac0771465024e21080a2812310840964001812e0002032c0650001023621085bc811716240004089911a0002042cd71000102065d1800080ff1584000407b971e000203bc58b000101d629f800080e3108443b406b8842207202fc42110d1016e210886c80b3108416a4057884221e202ac4210e05014e2108704809f10843f6404d88421faa025c42110fd012621087de808b10843dd404388421b4201fc4210f7900f6210884a807700042ad8840802b0004642801480730a3c0004037990a000201ac281000100ce1d185310a0d00c610985330c1100be37580050dd900b6022877680570fbc3bb402987d21dda005c3270eed0006000878a800b11e43bb40018002032400240018016014c3ac8005001600040a780330a4e029401480810d862f9c1f68777062a00ac3604029806e0012005c033000a02940148b9b0d3a1844062802f006600a40058527000a00c4000873b005a1d5a018c0a5000a002c00080770e7900be002806d0f1100a6002803300da02940188091029e00a401787bd0f5e11ac06d80170c6e0e542fc402f805202940028091029e00cc018806d0ee21d7423580db0d262f9c31b839503d607e41e38dc28053001401980a50e7a02440a780310eb203543b5400b806a0014052800b0002053c5dc87588017014c005825700660014036802f00521ed4429803517361a8c2d080b103f613a406084af1b1e217a014c03517361a6c5aa86a30b42149c3d98849109603040148c7901763692017c033006a2e6c34e8611005e0012005c033006a2e6c34e8681000a08a4005816302e60ec4640878702521e1201bc0cb014900ce02e878c805f03cc0524005800a1e0a014c48f096600a2016c14f018500ae098812e800b001c0028748805300d42ba40278112185a001c0030415007e0018230803b14e4130401784260af43094015911a22c2008c2bd0c2218cc09c400986221dda002c0710051000e28685690a3e158c2b585090022000c002801500aa39c41b78d7d002e00540088e7100060dbc6be80090ad2158c27b8055000a147c128822f007606644cd897f09c2266200bc3db077634644a4894301e2398400b4015803a005400180110a42142c284851f004e007c05f4027802a004407b80050ad6158c2b48094803f066423640158eee0014290801513220d1473f40158eee001400a898f06ba2662002c003001215a42b184f7000a000c00885210a16142428f801f1382015468c8997128a06642368102803f000c00885210a16142428f89c1017e11b40cc8996803b000c0048e76802f112c4614005802e004473885090a1a25541ec89bf000a0dbc10640059382000c4e189b11afa001200bc9970ac6004407c840c800b0f3422588b080070044002819f00060eec4e0801d000a004400f80270332005a013c3bb0005007e001801f003a00441b7836d077600242b1856909fa148428f8989004e25a2001c01f003a001400880090a42158c28f8569000606644c489691382005c1b7836d09fa009e4dd89a909ca10cc476401792e2270428585090a3e26c4238808a8007148c00b80ab0ad200242b5802703c6005c00f801d000a0044290850b0ac6147c07880030bba06645e88da70fb5009e28f801d002e1c6c00f800500220024290850b0ad20664013802b005a2fec49b843307ca2f4408784ad1b4e1362016c56b0ac615a401640278ad6158c2b48027005b2fec078402b97f62502013c011000a066400f801d0a16142428f836d08e2230c5fd807e802f005c00fc01f1cc5000e0048937127a0734001401f803a0014008851f0a4603e40cf8b7700ae00b401987510ad200242b581e30a42158c28f80f1126e24f44a08003086607343eb401d800a0044004856b0ac615a4291805d1cc6048407c819f004e007c0158b77005a078c498898b12d603c40e6801c803f017400880430a42148c01880cd003e1cbc406883d013e03ac2ec8d8c805700440028e6301f2009c738805d00221424286836f13820f543284027804e27040028027095e21340088e6301f2148428f852300620774015802f17f602a44a2402f85ae00244c48689125d00ae008819f12d1009e00280111cc603e4257856b0ac615a400f8b9b0d46168401380f70129009e00885210a12147c2868e71072e0e741b783d504a203fc0b5401f80221484284850d006203340ee83ed02d631a45dd8776803b1b7c04f87a6802f015400840158022148473640059ce20054008850b0a12147c00b836f1332265c4c8801d000a11c422788c31c06398200ec011002e26641b8898f002a064c4b084331c06052200bc39f002b148428f8017073a1ddc4cc8319131e03ec17284cb006900460088015073a007200ac08d002a1ddc00f8369002200f400b401f8eee39d4488803712350076008801780123a3200ac9190a4202640b68776802339c400485210a3e)) (q (ReplayFast.packedGroup 6 0x56109801100ba00543978055011a1c7402886310301005600a802f07ca2352005c0190056002a00cc749003e017400980390e5e01540068d410d6618446708b9480171d2400f805d0026002c00c803711a900663a4801f001600bc029400b8a6e084c1d180b70016140c00c400f9b821864004800f078100be0068aa6805b354c008401380da004601c86c1000e004c04f80108027004c02e802d006a00bc024402d80ba004c12b80d101260042009c0110776004a00ac3e500bd004e0098119002600c401b81170242017454580b7005a201440186ad002900c601a87e0805f36043ff4011800e00443a4402d800e00d402480b700bd0046008801f806a1d62008c2130022007c01b805f016e14e41d183e50a06175430e865f01ce03a432d801d07a20f4c03981ef0722171c3178404803f007c3078dc0803f14cc00882130c360a8400f803700be00cc05b865b003a0e8c28183d1058204ec1e985d50802114c07380e900e62eca00fc01107ca014a008cb950c1e184430d8633002200b402e801107ca007a016c863057a023a008cb950c2e196402e803700220f041d188b500532e5430886330c1e2d540898d291a820af41ca81f105b6136c16e401180ba0ed403b8b950c2e168c30782a10c36084c00886c900f6149400f80b7114e196c00e8a9107a6039c07482bb0722048c142401f806e22d200dc58d073a01fc01d400d801a12ec01a882b095e007c031801a803f003401a84b7105a001c01a800d0e8a12bc045806d006a00e400684bb003e1bbc41c8c8f0f5a001404f8894803f003401a84af00da163401c80290986131422384a109ee007c0fa80a7014a044456e857300ce0b6c08f81190c661844016844d089600bc54180d9153900b651c80730b8a18ec5da85a9008e08fc3478d0b150900a6006803500d500360038029001a12ec25b84af0ff6013c2508ab50052003425b804f00da013425d87fb0942163422384af000a00e437184f7003e029c0528add0ae6019c08c811f017900a601b800d000e00e4371802d057a12dc0188803016e00a400582ad0c6a02b416e4031801a001c25d87fb057a12bc2c684a1010213d2016c00d0976001c3fd84b7095e018c3a7400f876e0ed4083823a801b0034016844d001e00f420a82130a5e35dc2f9860f077e2e52007c00f001a105410984c3096e131429782bd0156218c05780a90c661a541e58037012900b60068213098a00b415e8b8b0062187430f86110c6a358403482da805b003420a82130a5e00b412e861d0d2a00f61d18052805b00340078415042612ec25b852f0ae212bc016808500be0e8c34a861d003a022c01c8042805b0ad4025803f05560242007c00d1ac61854307866d016a35da006c4bb096e111c257806f001e015c038858d094213dc01c80a7014a0154006844d08aa00f400f8111167e15cc033811f02322abc546401f8d060ce4183849a801b003c03784af096e015c25d8071007201542c684a109ee0294053852f003e00342b98ade801b031c56c809b023e0464006401f801e01bc2578045096e015c25d8071007201542c684a109ee029405384c3098a112400f815502a200f40168053806e017a016c2130a5e111c1e1801d067a18740888695005a0e9c1d485be807b018c02b401f842608e4307861b003a021402f400f80de12dc25d806d009612bc2518491035e020c3078bcd187600f4007861b083e31741098d3f00fa00e4029808700be01d400f4087888e12bc1e1865b003a11042b98b40810703b46b0406f897612dc03780390106084c3078b8d0c36028c5c5408380da35840a78d231b821cd2037c0450426130c262852f016211440be808310c6028c5c685d71ac205540378ce91b820f2c04383a50b3101be02284af0a5e131425b84c30162028c5c68d6102aa11440be808310c6084c2eb8087074207d40fc85bf07ee0bc43ca8ceb00dd028e29784c509860114228817d0106218c15e86350d6a0b7416d8d2903f2084c0598b950146183a059c0d31781020e15e82130c3a169430f86110d2a1adc31a8d61172a020c69482db02aa07e40fb85bf0cc60e9c20140b1857a00c4056c1210025028e28383cb1b85025e62781b70a321ce2022c4bb096e12bc04b80a300ae022c02240a380da012c656803e812f12bc25b84bb0146025c03a82bd0426130c262852f01562e2c4318451016602a4319869507420f62051c2130976130c25b84c5095e028c05640af98e609c467440a380da0af401c808b01461b62056c2bd007202b40578cad01461b6a057c039057a028c39540ad80720af439a80a38156196a04bc09711b61f3c65688d0812f01b404587cc812b084c02f82bd098612dc262852f012e025422680ab04b9025602f82bd042612ec25b84af01460b6c3198611047602b404f8094815b00e404f87228147130c02f852f057a025c26284b70156218c1388c7304260b7431986110476105434a80a3002d02ae30f863501530b7413882da812f10541098d630256183c2268d58812b01b42c6805f0072001c04586e30e421c7436b84a102ae13dc0fa8ae08103111c1ce833d006a020428884af094212745a5809500cd0186030809680ff349c03f40a7834201fa052c19500fd00e601c807e81470e541e580830ce605640a98cef08060bdc2ca86668133) (q (ReplayFast.packedGroup 3 0x136404b4003800a1d24001871700c22a9a00ac3190016003c15e80090072001402c8b1d00561c5a006c09f0019003e00288c4801b04dc014400b800a022402d4005801600b400f8749001a002c01680050e92007c0048041002200e4032400d813e00ac0028213001d002e00f801100ba1634009803500721d2400588fd002a003400c88d5005e017a00cc09f0a6e084c1d180b70a06175430e865f01d2039c32d801d07a601cc1948ca917be284c0108023004e08f2006c53704261cbc02a808d0e3a00345b08d41004a02641d186b30d6a1adc0be8dcb0c22198431c841b08a62e5416e83cf0142027403c84010b7d) (ReplayFast.packedGroup 2 0x89000601740088085000209ac00d4003800e004c044805d006a00e43a4800b000a003c0018729001a20da001c0051052002400787490016084c001863715c211ac00b8d6d1ac20e540f580790c2a183c2e2866d0c3619ac5c584c70875000e3a4800502ae1f2c0a7800f0072002c00a800305e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18871 : (runProg 6 (evenMask 217) (s18871,get4 s18871 0) p18871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h78 h79 h84 h102 h106 h108 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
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
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u3 := (R (R (R (R Z4077 u14 14) u38 38) u78 78) u102 102)
  have u5 := (R (R (R (R Z4079 u14 14) u38 38) u78 78) u102 102)
  have u109 := (R (R (R (R (R Z5004 u14 14) u38 38) u45 45) u78 78) u102 102)
  have u112 := (R (R (R (R (R Z5005 u14 14) u38 38) u48 48) u78 78) u102 102)
  have u111 := (R u112 (R u109 (R u79 Z2431 79) 109) 112)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s18871 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5384,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1203 u20 20),(R Z6867 u116 116),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2418,Z3524⟩,⟨⟨(R u1 Z392 1),Z5651,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1429 84),(R Z7217 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2677,Z3803⟩,⟨⟨(R Z596 u108 108),Z5954,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1695 65),(R Z7729 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2941 57),Z4829⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z6498,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R (R Z1894 u5 5) u38 38),(R (R Z3261 u111 111) u125 125),(R (R (R (R Z5003 u14 14) u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5438,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1265 121),Z6894,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u121 Z2541 121),Z3579⟩,⟨⟨(R u42 Z460 42),Z5697,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R Z1497 u125 125),(R Z7444 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u126 Z2800 126),Z3861⟩,⟨⟨Z758,Z6054,Z758,Z758⟩,⟨(R (R Z1763 u102 102) u106 106),Z7777,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u126 (R u121 Z2996 121) 126),Z4872⟩,⟨⟨(R u84 Z1013 84),(R Z6590 u111 111),(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z2083,Z3335,(R (R Z5052 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,Z5508,Z87,Z87⟩,⟨Z1317,(R Z6992 u28 28),Z1317,Z1317⟩,(R Z2610 u116 116),Z3642⟩,⟨⟨Z522,(R (R Z5744 u38 38) u102 102),Z522,Z522⟩,⟨Z1571,Z7538,Z1571,Z1571⟩,Z2840,(R (R (R (R Z4740 u14 14) u38 38) u78 78) u102 102)⟩,⟨⟨(R u65 Z843 65),Z6138,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R Z7831 u111 111),Z1818,Z1818⟩,(R u121 Z3048 121),(R (R Z4935 u14 14) u78 78)⟩,⟨⟨(R Z1074 u69 69),(R (R Z6694 u108 108) u116 116),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R (R u42 Z2160 42) u58 58),Z3385,Z5249⟩⟩,⟨⟨⟨(R (R (R (R Z297 u69 69) u72 72) u78 78) u102 102),Z5580,(R (R (R (R Z297 u69 69) u72 72) u78 78) u102 102),(R (R (R (R Z297 u69 69) u72 72) u78 78) u102 102)⟩,⟨(R Z1365 u28 28),(R Z7124 u108 108),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2655,Z3719⟩,⟨⟨Z559,Z5854,Z559,Z559⟩,⟨Z1646,(R Z7631 u111 111),Z1646,Z1646⟩,Z2885,Z4787⟩,⟨⟨(R u84 Z892 84),(R Z6362 u28 28),(R u84 Z892 84),(R u84 Z892 84)⟩,Z1834,(R (R Z3123 u108 108) u116 116),(R (R Z4965 u14 14) u78 78)⟩,⟨⟨Z1127,(R Z6816 u116 116),Z1127,Z1127⟩,(R u42 Z2244 42),Z3447,(R (R Z5316 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5405,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1221 84),(R (R Z6879 u108 108) u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u112 (R (R (R Z2501 u108 108) u110 110) u111 111) 112),Z3546⟩,⟨⟨(R u1 Z405 1),(R (R Z5658 u38 38) u102 102),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1435 84),(R (R Z7253 u28 28) u108 108),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2689 u20 20),Z3824⟩,⟨⟨(R (R (R (R Z621 u5 5) u14 14) u15 15) u45 45),Z5974,(R (R (R (R Z621 u5 5) u14 14) u15 15) u45 45),(R (R (R (R Z621 u5 5) u14 14) u15 15) u45 45)⟩,⟨(R u65 Z1704 65),(R (R Z7737 u28 28) u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2949 121),Z4837⟩,⟨⟨(R u84 Z947 84),(R Z6518 u108 108),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u7 Z1984 7),(R u126 Z3301 126),(R (R (R (R Z5009 u14 14) u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5459 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1274 121),(R Z6898 u111 111),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 Z2548 121),Z3594⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5703,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u126 Z1533 126),(R (R Z7484 u108 108) u116 116),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u126 Z2813 126),Z3866⟩,⟨⟨(R (R Z783 u15 15) u48 48),Z6074,(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨Z1782,(R Z7789 u116 116),Z1782,Z1782⟩,(R u57 Z3020 57),Z4889⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z6614 u108 108),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u57 Z2099 57),Z3351,Z5208⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5517,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1328,(R Z7007 u116 116),Z1328,Z1328⟩,Z2614,Z3651⟩,⟨⟨(R u79 Z531 79),(R (R Z5749 u38 38) u102 102),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u79 Z1582 79),(R Z7591 u28 28),(R u79 Z1582 79),(R u79 Z1582 79)⟩,Z2850,(R (R Z4747 u14 14) u78 78)⟩,⟨⟨(R u65 Z854 65),Z6166,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,(R (R Z7852 u111 111) u116 116),Z1822,Z1822⟩,(R u121 Z3058 121),(R (R (R (R Z4941 u14 14) u38 38) u78 78) u102 102)⟩,⟨⟨Z1079,Z6713,Z1079,Z1079⟩,Z2198,Z3413,(R (R Z5259 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15),(R (R Z5599 u38 38) u102 102),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15)⟩,⟨Z1388,(R (R Z7135 u28 28) u116 116),Z1388,Z1388⟩,Z2659,Z3754⟩,⟨⟨(R Z570 u28 28),Z5858,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1655,(R (R Z7648 u28 28) u108 108),Z1655,Z1655⟩,(R (R Z2900 u54 54) u64 64),Z4804⟩,⟨⟨(R u84 Z901 84),(R Z6386 u108 108),(R u84 Z901 84),(R u84 Z901 84)⟩,Z1838,(R u126 Z3204 126),(R (R Z4978 u14 14) u78 78)⟩,⟨⟨(R u7 Z1137 7),Z6848,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2251,Z3472,Z5340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5410,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1235,Z6886,Z1235,Z1235⟩,(R u112 (R (R Z2506 u108 108) u110 110) 112),Z3564⟩,⟨⟨(R u65 Z422 65),Z5676,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1443,(R (R Z7288 u108 108) u116 116),Z1443,Z1443⟩,(R (R Z2740 u54 54) u61 61),Z3830⟩,⟨⟨(R u109 (R u79 Z641 79) 109),Z5998,(R u109 (R u79 Z641 79) 109),(R u109 (R u79 Z641 79) 109)⟩,⟨(R u42 Z1726 42),(R (R Z7750 u28 28) u108 108),(R u42 Z1726 42),(R u42 Z1726 42)⟩,(R u121 Z2955 121),Z4847⟩,⟨⟨(R u84 Z998 84),(R Z6542 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u7 Z1995 7),(R u126 (R u112 Z3306 112) 126),(R (R Z5026 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5463 u38 38) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1280 121),(R Z6955 u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2560,Z3614⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5720 u38 38) u102 102),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u126 Z1544 126),Z7513,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2826,Z3881⟩,⟨⟨(R u112 Z803 112),(R Z6094 u116 116),(R u112 Z803 112),(R u112 Z803 112)⟩,⟨Z1794,(R Z7799 u108 108),Z1794,Z1794⟩,(R u57 Z3030 57),Z4895⟩,⟨⟨Z1032,(R Z6638 u108 108),Z1032,Z1032⟩,(R u121 (R u109 Z2126 109) 121),Z3357,Z5221⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5537 u38 38) u102 102),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1338,(R Z7051 u116 116),Z1338,Z1338⟩,Z2626,Z3690⟩,⟨⟨Z546,Z5804,Z546,Z546⟩,⟨(R u79 Z1595 79),(R (R Z7595 u28 28) u116 116),(R u79 Z1595 79),(R u79 Z1595 79)⟩,Z2862,Z4771⟩,⟨⟨Z869,Z6198,Z869,Z869⟩,Z1826,Z3079,(R (R Z4950 u14 14) u78 78)⟩,⟨⟨Z1103,(R Z6754 u28 28),Z1103,Z1103⟩,Z2212,Z3428,Z5283⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5606 u38 38) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1392,(R Z7163 u108 108),Z1392,Z1392⟩,(R Z2663 u116 116),Z3775⟩,⟨⟨Z580,Z5862,Z580,Z580⟩,⟨Z1659,(R Z7658 u116 116),Z1659,Z1659⟩,Z2920,Z4811⟩,⟨⟨(R u84 Z905 84),(R Z6434 u108 108),(R u84 Z905 84),(R u84 Z905 84)⟩,Z1857,Z3211,(R (R Z4988 u14 14) u78 78)⟩,⟨⟨(R u7 Z1148 7),(R Z6854 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u42 Z2258 42),Z3498,Z5361⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5426,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u57 Z1245 57),Z6890,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u57 Z2518 57),Z3570⟩,⟨⟨Z436,Z5693,Z436,Z436⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z7393 u108 108) u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2764,Z3854⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z6014 u108 108),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R (R Z1759 u102 102) u106 106),Z7769,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,(R u121 Z2962 121),(R (R Z4856 u38 38) u102 102)⟩,⟨⟨(R u84 Z1004 84),(R (R Z6562 u28 28) u116 116),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2036,Z3323,(R (R Z5046 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5495,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6980 u116 116),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R (R Z2585 u54 54) u58 58),Z3619⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R (R Z5740 u38 38) u102 102),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1557,(R (R Z7529 u28 28) u116 116),Z1557,Z1557⟩,Z2833,(R (R Z4734 u14 14) u78 78)⟩,⟨⟨(R u1 Z823 1),Z6118,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z7813 u108 108) u116 116),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u57 Z3034 57),(R (R Z4921 u14 14) u78 78)⟩,⟨⟨Z1067,(R Z6666 u116 116),Z1067,Z1067⟩,(R u46 (R u42 Z2147 42) 46),Z3376,(R (R Z5236 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),Z5573,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,⟨Z1355,(R Z7080 u116 116),Z1355,Z1355⟩,Z2635,Z3713⟩,⟨⟨Z551,Z5810,Z551,Z551⟩,⟨Z1614,(R Z7603 u116 116),Z1614,Z1614⟩,(R (R Z2876 u87 87) u103 103),Z4778⟩,⟨⟨Z884,(R Z6286 u116 116),Z884,Z884⟩,Z1830,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R (R Z4955 u14 14) u38 38) u78 78) u102 102)⟩,⟨⟨Z1123,(R Z6789 u108 108),Z1123,Z1123⟩,(R (R Z2238 u108 108) u111 111),Z3439,Z5302⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5640,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1423,(R Z7172 u116 116),Z1423,Z1423⟩,Z2669,Z3783⟩,⟨⟨Z589,Z5868,Z589,Z589⟩,⟨(R u1 Z1672 1),(R Z7701 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2927 u116 116),Z4817⟩,⟨⟨Z915,Z6466,Z915,Z915⟩,(R (R Z1869 u108 108) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z4993 u14 14) u78 78)⟩,⟨⟨Z1196,(R Z6859 u108 108),Z1196,Z1196⟩,(R (R (R (R u109 Z2344 109) u110 110) u111 111) u125 125),Z3505,(R (R Z5368 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5387,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1205 u20 20),Z6868,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R (R Z2423 u15 15) u45 45) u48 48),Z3528⟩,⟨⟨(R u1 Z396 1),Z5652,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1431 84),Z7220,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2678,Z3805⟩,⟨⟨(R Z597 u108 108),Z5958,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u65 Z1698 65),(R Z7733 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2946 57),Z4832⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6502,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u109 Z1914 109),(R u126 Z3291 126),(R (R (R (R Z5006 u14 14) u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5441,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1268 121),Z6895,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 Z2542 121),Z3589⟩,⟨⟨(R Z461 u14 14),Z5699,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1498 u125 125),(R (R Z7449 u28 28) u108 108),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u126 Z2803 126),Z3862⟩,⟨⟨Z775,Z6058,Z775,Z775⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z7778 u108 108),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,(R u126 (R u121 Z2998 121) 126),Z4873⟩,⟨⟨(R u84 Z1017 84),(R Z6594 u116 116),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u57 (R u42 Z2086 42) 57),Z3337,(R (R Z5054 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z5510 u38 38) u102 102),Z141,Z141⟩,⟨Z1320,(R (R Z6999 u28 28) u116 116),Z1320,Z1320⟩,Z2611,Z3645⟩,⟨⟨(R u79 Z525 79),(R (R Z5745 u38 38) u102 102),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R Z1574 u15 15),(R (R Z7562 u108 108) u116 116),(R Z1574 u15 15),(R Z1574 u15 15)⟩,Z2842,(R (R Z4742 u14 14) u78 78)⟩,⟨⟨(R u65 Z845 65),Z6142,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,(R (R Z7844 u108 108) u116 116),Z1819,Z1819⟩,(R u121 Z3055 121),(R (R Z4936 u14 14) u78 78)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R Z6698 u108 108),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,Z2189,Z3386,Z5253⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5586,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1373,(R Z7126 u116 116),Z1373,Z1373⟩,Z2656,Z3729⟩,⟨⟨Z561,Z5855,Z561,Z561⟩,⟨Z1649,Z7634,Z1649,Z1649⟩,Z2888,(R (R Z4788 u38 38) u102 102)⟩,⟨⟨(R u84 Z894 84),Z6370,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1835,(R u126 Z3200 126),(R (R Z4966 u14 14) u78 78)⟩,⟨⟨Z1128,Z6817,Z1128,Z1128⟩,(R u42 Z2245 42),Z3469,Z5321⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5406,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1223,(R Z6883 u116 116),Z1223,Z1223⟩,(R u112 (R (R (R Z2502 u108 108) u110 110) u111 111) 112),Z3547⟩,⟨⟨(R u65 Z415 65),(R (R Z5660 u38 38) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1437 84),(R Z7261 u108 108),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R Z2690 u20 20),Z3826⟩,⟨⟨(R (R (R Z624 u5 5) u14 14) u45 45),Z5986,(R (R (R Z624 u5 5) u14 14) u45 45),(R (R (R Z624 u5 5) u14 14) u45 45)⟩,⟨Z1712,(R (R Z7739 u28 28) u116 116),Z1712,Z1712⟩,(R u121 Z2951 121),(R (R Z4838 u38 38) u102 102)⟩,⟨⟨(R u84 Z952 84),(R Z6526 u116 116),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u7 Z1986 7),(R u126 (R u112 Z3302 112) 126),(R (R (R (R Z5010 u14 14) u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5460 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1276 121),(R Z6899 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2550 121),Z3596⟩,⟨⟨(R (R Z489 u78 78) u106 106),Z5704,(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R u126 Z1535 126),(R Z7488 u116 116),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u126 Z2816 126),Z3868⟩,⟨⟨(R u79 Z790 79),Z6078,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1787 u3 3),(R (R Z7792 u108 108) u116 116),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u57 Z3021 57),Z4891⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z6622 u116 116),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u121 (R u109 Z2121 109) 121),Z3352,Z5209⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z5518,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1331,(R (R Z7032 u108 108) u116 116),Z1331,Z1331⟩,Z2619,Z3663⟩,⟨⟨Z535,(R (R Z5750 u38 38) u102 102),Z535,Z535⟩,⟨(R u79 Z1585 79),(R Z7592 u28 28),(R u79 Z1585 79),(R u79 Z1585 79)⟩,Z2852,(R (R Z4748 u14 14) u78 78)⟩,⟨⟨(R u65 Z856 65),Z6174,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1823,(R u121 Z3059 121),(R (R Z4946 u14 14) u78 78)⟩,⟨⟨Z1082,(R Z6738 u28 28),Z1082,Z1082⟩,Z2202,Z3422,(R (R Z5263 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5602 u38 38) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1389,Z7137,Z1389,Z1389⟩,(R Z2660 u116 116),Z3756⟩,⟨⟨(R Z572 u28 28),Z5859,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1656,(R (R Z7650 u28 28) u116 116),Z1656,Z1656⟩,(R (R Z2904 u54 54) u64 64),Z4807⟩,⟨⟨(R u84 Z902 84),(R Z6394 u116 116),(R u84 Z902 84),(R u84 Z902 84)⟩,Z1845,(R u126 Z3206 126),(R (R (R (R Z4980 u14 14) u38 38) u78 78) u102 102)⟩,⟨⟨(R u7 Z1139 7),Z6849,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2252,Z3489,Z5346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5415,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1239 57),Z6887,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2507,Z3566⟩,⟨⟨(R u65 Z427 65),Z5677,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R Z7322 u28 28),Z1447,Z1447⟩,(R (R Z2741 u54 54) u61 61),Z3833⟩,⟨⟨(R u109 Z644 109),Z6002,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1735 u38 38),(R (R (R Z7764 u28 28) u108 108) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u121 Z2956 121),Z4848⟩,⟨⟨(R u84 Z999 84),(R Z6546 u28 28),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u7 Z1996 7),Z3318,(R (R Z5028 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5479,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1282,(R Z6957 u116 116),Z1282,Z1282⟩,Z2576,Z3615⟩,⟨⟨Z493,(R (R Z5722 u38 38) u102 102),Z493,Z493⟩,⟨(R Z1547 u78 78),(R Z7518 u108 108),(R Z1547 u78 78),(R Z1547 u78 78)⟩,Z2827,Z3882⟩,⟨⟨Z811,Z6102,Z811,Z811⟩,⟨Z1799,(R Z7801 u116 116),Z1799,Z1799⟩,(R u57 Z3031 57),Z4896⟩,⟨⟨(R Z1044 u5 5),(R Z6646 u116 116),(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u121 (R u109 Z2128 109) 121),Z3359,Z5222⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5539 u38 38) u102 102),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1339,(R Z7066 u116 116),Z1339,Z1339⟩,Z2629,Z3691⟩,⟨⟨Z547,Z5805,Z547,Z547⟩,⟨(R u79 Z1598 79),Z7597,(R u79 Z1598 79),(R u79 Z1598 79)⟩,(R Z2872 u103 103),Z4772⟩,⟨⟨Z873,Z6202,Z873,Z873⟩,Z1827,(R (R Z3092 u58 58) u64 64),(R (R Z4951 u14 14) u78 78)⟩,⟨⟨Z1105,(R Z6760 u108 108),Z1105,Z1105⟩,Z2213,Z3430,Z5298⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5619,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1393,(R Z7165 u116 116),Z1393,Z1393⟩,(R Z2664 u116 116),Z3776⟩,⟨⟨Z583,Z5864,Z583,Z583⟩,⟨(R u1 Z1663 1),Z7659,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2924,Z4812⟩,⟨⟨(R u84 Z906 84),(R Z6442 u116 116),(R u84 Z906 84),(R u84 Z906 84)⟩,(R (R Z1865 u108 108) u116 116),Z3231,(R (R Z4989 u14 14) u78 78)⟩,⟨⟨(R u7 Z1149 7),Z6855,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2262,Z3500,Z5362⟩⟩⟩,⟨⟨⟨⟨Z35,Z5429,Z35,Z35⟩,⟨(R u57 Z1248 57),(R Z6891 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u57 Z2521 57),Z3572⟩,⟨⟨Z440,Z5694,Z440,Z440⟩,⟨Z1481,(R Z7413 u28 28),Z1481,Z1481⟩,(R Z2766 u125 125),Z3858⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z6022 u116 116),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R (R Z1760 u102 102) u106 106),Z7771,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u121 Z2963 121),(R (R Z4857 u38 38) u102 102)⟩,⟨⟨(R u84 Z1007 84),(R Z6566 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R (R Z2052 u38 38) u48 48),Z3326,(R (R Z5048 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5496,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6983,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R (R Z2586 u54 54) u58 58),Z3620⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z5741 u38 38) u102 102),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1558,Z7531,Z1558,Z1558⟩,Z2836,(R (R Z4736 u14 14) u78 78)⟩,⟨⟨(R u1 Z825 1),Z6122,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1815 u67 67),(R Z7823 u108 108),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u121 Z3045 121),(R (R Z4922 u14 14) u78 78)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z6674 u108 108),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,(R u46 (R u42 Z2149 42) 46),Z3378,Z5241⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u14 14) u38 38),Z5574,(R (R (R Z269 u5 5) u14 14) u38 38),(R (R (R Z269 u5 5) u14 14) u38 38)⟩,⟨Z1358,(R Z7093 u116 116),Z1358,Z1358⟩,Z2637,Z3715⟩,⟨⟨Z553,Z5811,Z553,Z553⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7604,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z2877 u87 87) u103 103),Z4781⟩,⟨⟨(R Z885 u20 20),(R Z6310 u28 28),(R Z885 u20 20),(R Z885 u20 20)⟩,Z1831,(R (R Z3118 u108 108) u116 116),(R (R Z4960 u14 14) u78 78)⟩,⟨⟨Z1124,(R Z6791 u116 116),Z1124,Z1124⟩,(R Z2239 u108 108),Z3441,Z5305⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5642,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1425 84),(R Z7192 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2671,Z3789⟩,⟨⟨Z593,Z5869,Z593,Z593⟩,⟨(R u65 Z1689 65),(R Z7703 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2929 u116 116),Z4820⟩,⟨⟨Z917,(R Z6478 u108 108),Z917,Z917⟩,(R (R Z1870 u108 108) u116 116),(R (R Z3258 u111 111) u125 125),(R (R Z4996 u14 14) u78 78)⟩,⟨⟨Z1197,(R Z6861 u116 116),Z1197,Z1197⟩,(R (R (R (R u109 Z2345 109) u110 110) u111 111) u125 125),Z3517,(R (R Z5369 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5389,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1207 u20 20),(R Z6874 u108 108),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R (R Z2425 u15 15) u45 45) u48 48),Z3530⟩,⟨⟨(R u1 Z398 1),(R (R Z5654 u38 38) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1432,(R Z7225 u116 116),Z1432,Z1432⟩,Z2680,Z3806⟩,⟨⟨(R Z598 u108 108),Z5962,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u65 Z1700 65),(R Z7734 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2947 57),Z4835⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z6506,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R (R (R Z1920 u69 69) u102 102) u103 103),(R u126 Z3292 126),(R (R (R (R Z5007 u14 14) u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5453,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1270 121),Z6896,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 Z2544 121),Z3591⟩,⟨⟨Z469,Z5700,Z469,Z469⟩,⟨(R Z1499 u125 125),(R Z7457 u108 108),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u126 Z2807 126),Z3863⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z6062 u28 28),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1765,(R Z7780 u116 116),Z1765,Z1765⟩,Z3018,Z4874⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z6602,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u57 (R u42 Z2091 42) 57),Z3339,(R (R Z5056 u14 14) u78 78)⟩⟩,⟨⟨⟨Z159,Z5515,Z159,Z159⟩,⟨Z1322,Z7001,Z1322,Z1322⟩,(R Z2612 u116 116),Z3647⟩,⟨⟨(R u79 Z526 79),(R (R Z5746 u38 38) u102 102),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1578 u15 15),(R Z7589 u28 28),(R Z1578 u15 15),(R Z1578 u15 15)⟩,Z2843,(R (R Z4745 u14 14) u78 78)⟩,⟨⟨(R u65 Z847 65),(R Z6154 u108 108),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,(R Z7845 u108 108),Z1820,Z1820⟩,(R u121 Z3056 121),(R (R Z4937 u14 14) u78 78)⟩,⟨⟨Z1076,(R (R Z6702 u111 111) u116 116),Z1076,Z1076⟩,Z2194,Z3388,Z5255⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5589,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1375,(R Z7128 u28 28),Z1375,Z1375⟩,Z2657,Z3732⟩,⟨⟨Z564,Z5856,Z564,Z564⟩,⟨Z1653,(R Z7639 u108 108),Z1653,Z1653⟩,Z2897,Z4799⟩,⟨⟨Z897,Z6374,Z897,Z897⟩,Z1836,(R u126 Z3201 126),(R (R (R (R Z4968 u14 14) u38 38) u78 78) u102 102)⟩,⟨⟨(R u7 Z1132 7),(R Z6839 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u42 Z2246 42),Z3470,Z5328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5407,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1226 84),Z6884,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u112 (R (R (R Z2503 u108 108) u110 110) u111 111) 112),Z3550⟩,⟨⟨(R u65 Z418 65),(R (R Z5661 u38 38) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1438 84),(R Z7276 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2691 u20 20),Z3828⟩,⟨⟨(R u79 Z637 79),(R Z5990 u28 28),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1715,(R Z7740 u28 28),Z1715,Z1715⟩,(R u121 Z2952 121),Z4840⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z6530,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,(R u7 Z1990 7),(R u126 (R u112 Z3304 112) 126),(R (R (R (R Z5011 u14 14) u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5461 u38 38) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1277 121),Z6900,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2551 121),Z3611⟩,⟨⟨(R Z490 u106 106),Z5705,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u126 Z1539 126),(R Z7508 u108 108),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R Z2821 u102 102),Z3875⟩,⟨⟨(R u112 (R u79 Z791 79) 112),Z6082,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R Z1788 u3 3),(R Z7793 u108 108),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u57 Z3022 57),Z4892⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z6626,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u121 Z2123 121),Z3353,Z5218⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z5519,(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨Z1336,(R Z7043 u28 28),Z1336,Z1336⟩,Z2620,Z3670⟩,⟨⟨(R u79 Z538 79),(R (R Z5751 u38 38) u102 102),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1586,(R (R Z7593 u28 28) u108 108),Z1586,Z1586⟩,Z2853,(R (R Z4749 u14 14) u78 78)⟩,⟨⟨Z859,Z6182,Z859,Z859⟩,Z1824,(R u121 Z3060 121),(R (R Z4947 u14 14) u78 78)⟩,⟨⟨Z1088,(R Z6744 u108 108),Z1088,Z1088⟩,Z2207,Z3425,Z5279⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5603 u38 38) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1390,(R Z7141 u108 108),Z1390,Z1390⟩,(R Z2661 u116 116),Z3757⟩,⟨⟨Z574,Z5860,Z574,Z574⟩,⟨Z1657,Z7652,Z1657,Z1657⟩,Z2907,Z4808⟩,⟨⟨(R u84 Z903 84),Z6398,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1848,(R u126 Z3208 126),(R (R Z4982 u14 14) u78 78)⟩,⟨⟨(R u7 Z1141 7),Z6851,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u42 Z2256 42),Z3491,Z5349⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5420 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1242 57),Z6888,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 Z2509 57),Z3568⟩,⟨⟨(R u65 Z428 65),Z5678,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,(R Z7353 u28 28),Z1461,Z1461⟩,Z2757,Z3835⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z6006,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1741,(R (R Z7765 u28 28) u108 108),Z1741,Z1741⟩,(R u121 Z2957 121),(R (R Z4853 u38 38) u102 102)⟩,⟨⟨(R u84 Z1001 84),(R Z6550 u28 28),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u7 Z1997 7),Z3319,(R (R Z5044 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5480,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1288,(R Z6961 u28 28),Z1288,Z1288⟩,(R (R Z2581 u54 54) u58 58),Z3616⟩,⟨⟨Z496,(R (R Z5724 u38 38) u102 102),Z496,Z496⟩,⟨Z1553,(R Z7520 u116 116),Z1553,Z1553⟩,Z2828,Z3883⟩,⟨⟨(R u1 Z814 1),Z6110,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,(R Z7808 u108 108),Z1805,Z1805⟩,(R u57 Z3032 57),Z4898⟩,⟨⟨(R Z1046 u5 5),Z6650,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u46 (R u42 Z2141 42) 46),Z3373,(R (R Z5224 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5540 u38 38) u102 102),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1340,(R Z7072 u28 28),Z1340,Z1340⟩,Z2632,Z3696⟩,⟨⟨Z548,Z5806,Z548,Z548⟩,⟨(R Z1601 u87 87),Z7598,(R Z1601 u87 87),(R Z1601 u87 87)⟩,(R (R Z2874 u87 87) u103 103),(R (R Z4773 u38 38) u102 102)⟩,⟨⟨Z881,(R Z6218 u108 108),Z881,Z881⟩,Z1828,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4952 u14 14) u78 78)⟩,⟨⟨Z1107,(R Z6762 u116 116),Z1107,Z1107⟩,(R (R Z2236 u108 108) u111 111),Z3433,Z5300⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5623,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1421,(R (R Z7168 u108 108) u116 116),Z1421,Z1421⟩,Z2667,Z3778⟩,⟨⟨Z584,Z5866,Z584,Z584⟩,⟨(R u1 Z1666 1),(R (R Z7683 u108 108) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2925 u116 116),Z4813⟩,⟨⟨Z908,Z6446,Z908,Z908⟩,(R Z1867 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z4990 u14 14) u78 78)⟩,⟨⟨Z1182,Z6856,Z1182,Z1182⟩,(R Z2267 u48 48),Z3501,(R (R Z5364 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5432 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1250 57),Z6892,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u121 Z2535 121),Z3574⟩,⟨⟨(R u42 Z450 42),Z5695,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R Z1495 u125 125),Z7416,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R Z2767 u125 125),Z3859⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z6026,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R Z1761 u102 102),(R Z7772 u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R (R u121 Z2964 121) u125 125),Z4870⟩,⟨⟨(R u84 Z1008 84),Z6570,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u112 Z2073 112),Z3327,(R (R Z5049 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5498,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6988 u108 108),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R Z2607 u116 116),Z3633⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R (R Z5742 u38 38) u102 102),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1560,(R Z7535 u108 108),Z1560,Z1560⟩,Z2837,(R (R Z4738 u14 14) u78 78)⟩,⟨⟨(R u1 Z827 1),Z6126,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1816 u67 67) u103 103),(R (R Z7828 u108 108) u116 116),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,(R u121 Z3046 121),(R (R (R (R Z4926 u14 14) u38 38) u78 78) u102 102)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z6682 u116 116),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,(R u42 Z2151 42),Z3382,Z5244⟩⟩,⟨⟨⟨(R (R (R (R Z295 u69 69) u72 72) u78 78) u102 102),Z5576,(R (R (R (R Z295 u69 69) u72 72) u78 78) u102 102),(R (R (R (R Z295 u69 69) u72 72) u78 78) u102 102)⟩,⟨(R Z1363 u28 28),(R Z7097 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2651,Z3716⟩,⟨⟨Z555,Z5812,Z555,Z555⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7615 u111 111),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2878,Z4782⟩,⟨⟨(R Z887 u20 20),(R Z6342 u116 116),(R Z887 u20 20),(R Z887 u20 20)⟩,Z1832,(R Z3120 u108 108),(R (R Z4963 u14 14) u78 78)⟩,⟨⟨Z1125,(R Z6808 u28 28),Z1125,Z1125⟩,(R (R Z2240 u108 108) u111 111),Z3443,Z5310⟩⟩,⟨⟨⟨Z387,Z5646,Z387,Z387⟩,⟨Z1426,(R Z7198 u108 108),Z1426,Z1426⟩,Z2672,Z3794⟩,⟨⟨(R Z594 u108 108),Z5871,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u65 Z1692 65),(R Z7723 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2930 u116 116),Z4824⟩,⟨⟨Z932,(R Z6486 u116 116),Z932,Z932⟩,Z1871,(R Z3259 u125 125),(R (R Z4999 u14 14) u78 78)⟩,⟨⟨Z1198,Z6864,Z1198,Z1198⟩,(R (R (R u109 Z2346 109) u110 110) u125 125),Z3519,(R (R Z5371 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5403,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1219 84),(R Z6876 u116 116),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u112 Z2500 112),Z3545⟩,⟨⟨(R u1 Z402 1),(R (R Z5657 u38 38) u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1434 84),(R Z7248 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2683,Z3823⟩,⟨⟨Z599,Z5970,Z599,Z599⟩,⟨(R u65 Z1701 65),(R Z7735 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4836⟩,⟨⟨(R u84 Z945 84),Z6510,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u7 Z1981 7),(R u126 (R u112 Z3293 112) 126),(R (R (R (R Z5008 u14 14) u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5458 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1271 121),(R Z6897 u108 108),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 Z2547 121),Z3593⟩,⟨⟨Z480,Z5702,Z480,Z480⟩,⟨(R u126 Z1530 126),(R Z7472 u116 116),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u126 Z2809 126),Z3864⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u48 48),Z6070,(R (R (R Z782 u14 14) u15 15) u48 48),(R (R (R Z782 u14 14) u15 15) u48 48)⟩,⟨Z1773,(R Z7787 u108 108),Z1773,Z1773⟩,(R u57 Z3019 57),Z4875⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z6610,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u57 Z2097 57),Z3341,Z5207⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z5516,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨Z1326,(R Z7005 u108 108),Z1326,Z1326⟩,Z2613,Z3649⟩,⟨⟨Z529,(R (R Z5747 u38 38) u102 102),Z529,Z529⟩,⟨Z1580,(R Z7590 u28 28),Z1580,Z1580⟩,Z2848,(R (R Z4746 u14 14) u78 78)⟩,⟨⟨(R u65 Z849 65),(R Z6162 u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1821,(R (R Z7851 u108 108) u116 116),Z1821,Z1821⟩,(R u121 Z3057 121),(R (R Z4939 u14 14) u78 78)⟩,⟨⟨Z1077,(R Z6710 u116 116),Z1077,Z1077⟩,Z2196,Z3390,Z5257⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5597,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1384,(R (R Z7133 u28 28) u108 108),Z1384,Z1384⟩,Z2658,Z3752⟩,⟨⟨(R Z569 u28 28),Z5857,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1654,(R Z7641 u116 116),Z1654,Z1654⟩,(R (R Z2899 u54 54) u64 64),Z4800⟩,⟨⟨Z899,Z6378,Z899,Z899⟩,Z1837,(R u126 Z3203 126),(R (R Z4977 u14 14) u78 78)⟩,⟨⟨(R u7 Z1135 7),(R (R Z6844 u28 28) u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2250,Z3471,Z5334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5409,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1232 u72 72) u87 87),Z6885,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,(R u112 (R (R Z2504 u110 110) u111 111) 112),Z3563⟩,⟨⟨(R u65 Z421 65),(R (R Z5662 u38 38) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1440 84),Z7277,(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2719,Z3829⟩,⟨⟨(R u109 (R u79 Z638 79) 109),Z5994,(R u109 (R u79 Z638 79) 109),(R u109 (R u79 Z638 79) 109)⟩,⟨(R u42 Z1720 42),(R (R Z7744 u28 28) u108 108),(R u42 Z1720 42),(R u42 Z1720 42)⟩,(R u121 Z2953 121),Z4843⟩,⟨⟨(R u84 Z997 84),(R Z6538 u28 28),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u7 Z1992 7),(R u126 Z3305 126),(R (R Z5023 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5462 u38 38) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1279 121),Z6950,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2556,Z3613⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z5719 u38 38) u102 102),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u126 Z1541 126),(R Z7510 u116 116),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2825,Z3880⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z6086 u108 108),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1793,Z7798,Z1793,Z1793⟩,(R u57 Z3029 57),Z4893⟩,⟨⟨Z1023,Z6634,Z1023,Z1023⟩,(R u121 Z2125 121),Z3355,Z5219⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R (R Z5536 u38 38) u102 102),(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,⟨Z1337,(R Z7049 u108 108),Z1337,Z1337⟩,Z2623,Z3689⟩,⟨⟨(R Z543 u67 67),(R (R Z5752 u38 38) u102 102),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u79 Z1591 79),(R (R Z7594 u28 28) u111 111),(R u79 Z1591 79),(R u79 Z1591 79)⟩,Z2856,(R (R Z4750 u14 14) u78 78)⟩,⟨⟨Z864,Z6190,Z864,Z864⟩,Z1825,Z3071,(R (R Z4949 u14 14) u78 78)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z6746 u116 116),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2210,Z3427,Z5282⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5604 u38 38) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1391,(R Z7143 u116 116),Z1391,Z1391⟩,(R Z2662 u116 116),Z3763⟩,⟨⟨Z575,Z5861,Z575,Z575⟩,⟨Z1658,(R Z7656 u108 108),Z1658,Z1658⟩,Z2914,Z4809⟩,⟨⟨(R u84 Z904 84),Z6422,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1851,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R (R Z4985 u14 14) u78 78)⟩,⟨⟨(R u7 Z1146 7),(R Z6852 u108 108),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u42 Z2257 42),Z3495,Z5354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5425,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1244 57),Z6889,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u57 Z2512 57),Z3569⟩,⟨⟨(R u65 Z430 65),Z5679,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z7358 u28 28) u108 108),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2761,Z3837⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z6010,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1754,(R (R Z7768 u28 28) u116 116),Z1754,Z1754⟩,(R u121 Z2961 121),(R (R Z4854 u38 38) u102 102)⟩,⟨⟨(R u84 Z1002 84),(R (R Z6554 u28 28) u108 108),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2030,Z3321,(R (R Z5045 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5494,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1296,(R Z6978 u108 108),Z1296,Z1296⟩,(R (R Z2582 u54 54) u58 58),Z3617⟩,⟨⟨Z503,(R (R Z5738 u38 38) u102 102),Z503,Z503⟩,⟨Z1554,(R Z7522 u28 28),Z1554,Z1554⟩,Z2830,Z3886⟩,⟨⟨(R u1 Z817 1),Z6114,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z7810 u116 116),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,(R u57 Z3033 57),Z4901⟩,⟨⟨Z1058,(R Z6658 u108 108),Z1058,Z1058⟩,(R u46 (R u42 Z2143 42) 46),Z3375,Z5234⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z5557,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1341,(R Z7078 u108 108),Z1341,Z1341⟩,Z2634,Z3708⟩,⟨⟨Z550,Z5809,Z550,Z550⟩,⟨Z1606,(R Z7601 u108 108),Z1606,Z1606⟩,(R (R Z2875 u87 87) u103 103),Z4775⟩,⟨⟨Z882,(R Z6226 u116 116),Z882,Z882⟩,Z1829,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4953 u14 14) u78 78)⟩,⟨⟨Z1108,(R Z6783 u28 28),Z1108,Z1108⟩,(R (R Z2237 u108 108) u111 111),Z3437,Z5301⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5639,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1422 84),(R Z7169 u108 108),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2668,Z3780⟩,⟨⟨Z586,Z5867,Z586,Z586⟩,⟨(R u1 Z1668 1),(R Z7688 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R Z2926 u116 116),Z4814⟩,⟨⟨Z910,Z6462,Z910,Z910⟩,(R (R Z1868 u108 108) u116 116),(R (R Z3233 u61 61) u64 64),(R (R (R (R Z4991 u14 14) u38 38) u78 78) u102 102)⟩,⟨⟨Z1184,Z6858,Z1184,Z1184⟩,(R (R (R (R u109 Z2342 109) u110 110) u111 111) u125 125),Z3503,(R (R Z5367 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5437,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1251 57),Z6893,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u121 Z2538 121),Z3575⟩,⟨⟨(R u42 Z456 42),Z5696,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R Z1496 u125 125),(R Z7421 u116 116),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R Z2770 u125 125),Z3860⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z6046,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R Z1762 u106 106),(R Z7774 u116 116),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u126 (R u121 Z2992 121) 126),Z4871⟩,⟨⟨(R u84 Z1010 84),(R Z6586 u108 108),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R (R (R Z2079 u72 72) u102 102) u103 103),Z3333,(R (R Z5050 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5502,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6990 u116 116),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R Z2608 u116 116),Z3635⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R Z5743 u38 38) u102 102),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1566,(R Z7537 u116 116),Z1566,Z1566⟩,Z2839,(R (R Z4739 u14 14) u78 78)⟩,⟨⟨(R u65 Z840 65),(R Z6130 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z7830 u111 111) u116 116),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u121 Z3047 121),(R (R Z4931 u14 14) u78 78)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R (R Z6690 u108 108) u111 111),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,(R u46 (R u42 Z2154 42) 46),Z3384,Z5246⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5577,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1364 u28 28),(R Z7116 u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2652,Z3718⟩,⟨⟨Z557,Z5814,Z557,Z557⟩,⟨Z1637,(R (R Z7630 u111 111) u116 116),Z1637,Z1637⟩,Z2884,Z4783⟩,⟨⟨(R u84 Z891 84),Z6358,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1833,(R (R Z3121 u108 108) u116 116),(R (R Z4964 u14 14) u78 78)⟩,⟨⟨Z1126,Z6811,Z1126,Z1126⟩,(R Z2241 u111 111),Z3446,Z5314⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5647,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1428 84),(R Z7200 u116 116),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2674,Z3799⟩,⟨⟨(R Z595 u108 108),Z5872,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u65 Z1694 65),(R (R Z7728 u108 108) u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2939 57),Z4825⟩,⟨⟨Z935,(R Z6494 u28 28),Z935,Z935⟩,(R (R (R Z1893 u5 5) u38 38) u45 45),(R (R Z3260 u111 111) u125 125),(R (R Z5001 u14 14) u78 78)⟩,⟨⟨Z1202,(R Z6865 u108 108),Z1202,Z1202⟩,(R (R (R u109 Z2347 109) u111 111) u125 125),Z3521,(R (R Z5372 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18871 ok18871)
