import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s28278 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506559) (lf 90117) (lf 90117)) (node (lf 35736342749213) (lf 1117019164847685704) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115624272032) (lf 828744804740546580) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101321425) (lf 972885284000301124) (lf 15101321425) (lf 15101321425))) (node (node (lf 106507) (lf 1080987064931844192) (lf 106507) (lf 106507)) (node (lf 15503646887) (lf 108861583835156) (lf 15503646887) (lf 15503646887)) (node (lf 13490512069) (lf 8781587009179482718228) (lf 13490512069) (lf 13490512069)) (lf 130857655943338)) (node (node (lf 7674638256168252833928) (lf 8265042150715703230492) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 7231844327605877866504) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 7231916395095520575514) (lf 62127843434569) (lf 62127843434569)) (lf 140204243271870)) (node (node (lf 119307817394327) (lf 1116998272918487094) (lf 119307817394327) (lf 119307817394327)) (node (lf 12416639129) (lf 6493920523659648335884) (lf 12416639129) (lf 12416639129)) (node (lf 14564368585) (lf 7674701308757696561188) (lf 14564368585) (lf 14564368585)) (lf 3211569))) (node (node (node (lf 1204359) (lf 1008889888743620632) (lf 1204359) (lf 1204359)) (node (lf 106113677861009) (lf 136354073313370) (lf 106113677861009) (lf 106113677861009)) (node (lf 8338874188302428700867) (lf 828750302298767380) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442819) (lf 7969876249829001691198) (lf 15772442819) (lf 15772442819))) (node (node (lf 95118293049477) (lf 1026915283241369624) (lf 95118293049477) (lf 95118293049477)) (node (lf 828759099600830600) (lf 114362363281476) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 120410282221763) (lf 7969732112650693017622) (lf 120410282221763) (lf 120410282221763)) (lf 140203907735727)) (node (node (lf 99516071190675) (lf 136351522848812) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460881) (lf 7010510420318724866056) (lf 12953460881) (lf 12953460881)) (node (lf 132505178579089) (lf 7674584212968361459744) (lf 132505178579089) (lf 132505178579089)) (lf 3178761)) (node (node (lf 85232590831888008332066826) (lf 1116998273186922554) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 172627486793754) (lf 6272586616372495335436) (lf 172627486793754) (lf 172627486793754)) (node (lf 190221820584010) (lf 7305766428382346068006) (lf 190221820584010) (lf 190221820584010)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 136351656763446) (lf 2483134469) (lf 2483134469)) (node (lf 12013854883) (lf 136355549708400) (lf 12013854883) (lf 12013854883)) (node (lf 7822338331541218279556) (lf 8191102047635353419796) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 8781623064364780814404) (lf 15503777959) (lf 15503777959))) (node (node (lf 1695889) (lf 8043681219631762702360) (lf 1695889) (lf 1695889)) (node (lf 8633913990596238000266) (lf 5682263782215928414216) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495239061920055308) (lf 909828289865531414) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 16175194321)) (node (node (lf 7822230218758660702340) (lf 1117012565898772524) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 99517816152213) (lf 7969786148149640167432) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569923) (lf 8781442900588476366880) (lf 14698569923) (lf 14698569923)) (lf 3178773)) (node (node (lf 88521223397525) (lf 125358554218560) (lf 88521223397525) (lf 88521223397525)) (node (lf 96114251527134608588390430) (lf 7674566187574735667212) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1745053) (lf 972878685991010346) (lf 1745053) (lf 1745053)) (lf 3391835))) (node (node (node (lf 188423) (lf 116561655455816) (lf 188423) (lf 188423)) (node (lf 15369412773) (lf 1117021365884239974) (lf 15369412773) (lf 15369412773)) (node (lf 15503777987) (lf 7674701299961603538964) (lf 15503777987) (lf 15503777987)) (lf 1876169)) (node (node (lf 2214731785) (lf 1144050654995529752) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 7305586267904576503816) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 8191246163922941165590) (lf 7449731147) (lf 7449731147)) (lf 2089207)) (node (node (lf 18143619768341) (lf 136354073051226) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841239) (lf 7674728314962298044424) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564253847) (lf 7674737335355692335136) (lf 14564253847) (lf 14564253847)) (lf 3375389)) (node (node (lf 6375596059) (lf 1117004871196311624) (lf 6375596059) (lf 6375596059)) (node (lf 9371810785588751548590) (lf 855785093665898508) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 140202699612367) (lf 7305793455477668479024) (lf 140202699612367) (lf 140202699612367)) (lf 3375473)))) (node (node (node (node (lf 155659) (lf 105562176487435) (lf 155659) (lf 155659)) (node (lf 53330676293657) (lf 9371999941716876279880) (lf 53330676293657) (lf 53330676293657)) (node (lf 4765294659) (lf 7969669061156398088212) (lf 4765294659) (lf 4765294659)) (node (lf 15101272273) (lf 972886383511928902) (lf 15101272273) (lf 15101272273))) (node (node (lf 1155211) (lf 136354877988966) (lf 1155211) (lf 1155211)) (node (lf 1368229) (lf 104464342564896) (lf 1368229) (lf 1368229)) (node (lf 13490512009) (lf 7305604289999667413014) (lf 13490512009) (lf 13490512009)) (lf 62129856929895)) (node (node (lf 10134659219) (lf 1117004868243521564) (lf 10134659219) (lf 10134659219)) (node (lf 91882494649641645491191824) (lf 7969714090555602108424) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62128917192777) (lf 936849887898239002) (lf 62128917192777) (lf 62128917192777)) (lf 3162371)) (node (node (lf 119307817394325) (lf 136353670414390) (lf 119307817394325) (lf 119307817394325)) (node (lf 106115288703129) (lf 7305577262904345001996) (lf 106115288703129) (lf 106115288703129)) (node (lf 16711950553) (lf 7969930278730879074340) (lf 16711950553) (lf 16711950553)) (lf 3359035))) (node (node (node (lf 1335435) (lf 136349643530264) (lf 1335435) (lf 1335435)) (node (lf 7084274890716363292816) (lf 126459139752038) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 117111478853827) (lf 7674566191972782178324) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369543845) (lf 8781541996272953114686) (lf 15369543845) (lf 15369543845))) (node (node (lf 7526974222789667537028) (lf 6863008534118911098904) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90068884478223274941366282) (lf 5903588682303826657288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509461699) (lf 7674593214670058078230) (lf 129206509461699) (lf 129206509461699)) (lf 140203773452495)) (node (node (lf 99516339658901) (lf 9371765739143089799212) (lf 99516339658901) (lf 99516339658901)) (node (lf 8855301943827497320592) (lf 7674593206973476683784) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8855446076609906966728) (lf 7231871362397781671968) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3293449)) (node (node (lf 120409073868947) (lf 125358554169402) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 7305604284502109274124) (lf 105015911211163) (lf 105015911211163)) (node (lf 14698504347) (lf 7453376409769309945894) (lf 14698504347) (lf 14698504347)) (lf 3227975))) (node (node (node (lf 10000343173) (lf 981886982677020730) (lf 10000343173) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 1117015867520712794) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172896167501956) (lf 7305676346494193844244) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143297191) (lf 7969930299621600002122) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302663) (lf 8855355973274968883224) (lf 1302663) (lf 1302663)) (node (lf 26941055131661) (lf 6493920521460625080328) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980293) (lf 1071957876451164182) (lf 13758980293) (lf 13758980293)) (lf 132507124760752)) (node (node (lf 84022336846697872777953286) (lf 1117021361991925804) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 828761849185206420) (lf 909828288926007304) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14564368581) (lf 936849888300892192) (lf 14564368581) (lf 14564368581)) (lf 3162391)) (node (node (lf 10537361557) (lf 1026943873228472384) (lf 10537361557) (lf 10537361557)) (node (lf 140200686117051) (lf 7010501415318493364236) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825498701915) (lf 7674701312056231444522) (lf 69825498701915) (lf 69825498701915)) (lf 3375457))) (node (node (node (lf 1237127) (lf 136352864723016) (lf 1237127) (lf 1237127)) (node (lf 125905692565637) (lf 1144050660498456682) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 7969876226739257507860) (lf 44535120453701) (lf 44535120453701)) (lf 1117024664420122824)) (node (node (lf 5436088337) (lf 6863008536317934354460) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 6125012661583527231496) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 8191327228716233981974) (lf 14027448523) (lf 14027448523)) (lf 2023607)) (node (node (lf 48930482233367) (lf 16644866228) (lf 48930482233367) (lf 48930482233367)) (node (lf 7010591510958326464662) (lf 7453376393276635529224) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14161600663) (lf 7969930276531855818784) (lf 14161600663) (lf 14161600663)) (lf 3195173)) (node (node (lf 10805829787) (lf 136353670561864) (lf 10805829787) (lf 10805829787)) (node (lf 9371806279240076607646) (lf 936849886958714892) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9371954918371161129118) (lf 7674737344151785357360) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 702645114081869848) (lf 548883) (lf 548883)) (node (lf 87046201075363972785569808) (lf 125358554316876) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 13624713411) (lf 7231817312605183361044) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976446263456) (lf 972888582535184458) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1155085) (lf 139654620831870) (lf 1155085) (lf 1155085)) (node (lf 12416589989) (lf 12349390886) (lf 12416589989) (lf 12416589989)) (node (lf 14027399305) (lf 7231844335302459260950) (lf 14027399305) (lf 14027399305)) (lf 110620845065368920025317422)) (node (node (lf 10403111059) (lf 1026943870812553244) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849709) (lf 6493992579054663139336) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901350691461298487312) (lf 7674737332057157451802) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3252619)) (node (node (lf 6789122479188201341064) (lf 1144039661892517942) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526425) (lf 6051207673089068548108) (lf 12953526425) (lf 12953526425)) (node (lf 16711884953) (lf 7010555472807673069606) (lf 16711884953) (lf 16711884953)) (lf 3506491))) (node (node (node (lf 1597603) (lf 136349911965724) (lf 1597603) (lf 1597603)) (node (lf 8265006124671624741008) (lf 139653279285374) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125908377182403) (lf 6493992585651732906004) (lf 125908377182403) (lf 125908377182403)) (node (lf 196819964190790) (lf 8191327250706466537534) (lf 196819964190790) (lf 196819964190790))) (node (node (lf 253969) (lf 7084387477402337886232) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 6493884492663606050824) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478226456714) (lf 7453250300183650320406) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 9372026984762365821102)) (node (node (lf 117110136316053) (lf 1116998272247398444) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170899) (lf 7231889363602151653384) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906933904) (lf 828755800662294560) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3244301)) (node (node (lf 8043618171440365453450) (lf 1117015865373229114) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 104466155389082) (lf 6051252709085342334988) (lf 104466155389082) (lf 104466155389082)) (node (lf 1843419) (lf 828759099868315690) (lf 1843419) (lf 1843419)) (lf 3424585))) (node (node (node (lf 11074117765) (lf 136351925231674) (lf 11074117765) (lf 11074117765)) (node (lf 11611185315) (lf 1080989269927788640) (lf 11611185315) (lf 11611185315)) (node (lf 12027628456416746422278) (lf 7453277320681902964756) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1892581)) (node (node (lf 1695903) (lf 1026943870544117784) (lf 1695903) (lf 1695903)) (node (lf 97318390292621) (lf 7453151213295266594824) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432077) (lf 7453367393773962166294) (lf 14027432077) (lf 14027432077)) (lf 1859795)) (node (node (lf 10268893331) (lf 136351925567546) (lf 10268893331) (lf 10268893331)) (node (lf 34638307581975) (lf 1071957875511640072) (lf 34638307581975) (lf 34638307581975)) (node (lf 972894631594852500) (lf 7305766425083811184672) (lf 972894631594852500) (lf 972894631594852500)) (lf 3293463)) (node (node (lf 10537312397) (lf 1144039662563606592) (lf 10537312397) (lf 10537312397)) (node (lf 140200686117039) (lf 828755799320117260) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101321423) (lf 8781541985277836836906) (lf 15101321423) (lf 15101321423)) (lf 3424615))) (node (node (node (lf 9739988966106397196292) (lf 123159530496096) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540203047) (lf 108860778528776) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453641) (lf 7674737328758622568468) (lf 44535120453641) (lf 44535120453641)) (lf 199018987479082)) (node (node (lf 11879456909) (lf 7084387479601361141788) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 7674539163777948139528) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 828750302701420570) (lf 13893198023) (lf 13893198023)) (lf 2089087)) (node (node (lf 48930482233353) (lf 139654621200510) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653869361651826838) (lf 7674755336560062316552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999917878626533526) (lf 7969759141945038684196) (lf 999917878626533526) (lf 999917878626533526)) (lf 3211559)) (node (node (lf 10671579287) (lf 8855446071655795523656) (lf 10671579287) (lf 10671579287)) (node (lf 175926223028256) (lf 7674701295563557027852) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332689952801) (lf 891817192172601406) (lf 53332689952801) (lf 53332689952801)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 918817895927611416) (lf 1138821) (lf 1138821)) (node (lf 123708011454623) (lf 1117015866581188684) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161600707) (lf 8191048004439824875540) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 1071971072872398928) (lf 15369789603) (lf 15369789603))) (node (node (lf 81000834017446539126980612) (lf 1026906487148216344) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351817) (lf 13960151120) (lf 1351817) (lf 1351817)) (node (lf 58829979623499) (lf 6272631657866327261206) (lf 58829979623499) (lf 58829979623499)) (lf 132507192090831)) (node (node (lf 7748434236364146507923) (lf 1117019161894895644) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 7969732104954111623176) (lf 11879686289) (lf 11879686289)) (node (lf 132505178595529) (lf 6493992592248802672672) (lf 132505178595529) (lf 132505178595529)) (lf 3449251)) (node (node (lf 7969822190145161560200) (lf 1144050657008795702) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9150449853405433594008) (lf 7305586270103599759372) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 123709622395033) (lf 909828290939273254) (lf 123709622395033) (lf 123709622395033)) (lf 3408193))) (node (node (node (lf 1409359877) (lf 16644472971) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 1144040763417411686) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 6494001592850987663380) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 8191246189211708604484) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187979) (lf 1116998270905221144) (lf 1187979) (lf 1187979)) (node (lf 129205167022243) (lf 7453115184498247565320) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921925) (lf 7969786155846221561878) (lf 44535388921925) (lf 44535388921925)) (lf 62129856716849)) (node (node (lf 117110136283269) (lf 1117004869317263404) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824099) (lf 7010555456314998652936) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 7231916398394055458848) (lf 14295916691) (lf 14295916691)) (lf 3244303)) (node (node (lf 18143888236557) (lf 1144050657277231162) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956091) (lf 7010483400919983849484) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843413) (lf 882806693443436586) (lf 1843413) (lf 1843413)) (lf 3375437))) (node (node (node (lf 13221798021) (lf 136352327884864) (lf 13221798021) (lf 13221798021)) (node (lf 12148121765) (lf 136354878750822) (lf 12148121765) (lf 12148121765)) (node (lf 13490512067) (lf 891813891221798932) (lf 13490512067) (lf 13490512067)) (lf 16712081637)) (node (node (lf 1140957193) (lf 136354743910424) (lf 1140957193) (lf 1140957193)) (node (lf 96768634470564) (lf 5903633718300100444168) (lf 96768634470564) (lf 96768634470564)) (node (lf 5436465223) (lf 8781532967083465801750) (lf 5436465223) (lf 5436465223)) (lf 17114800375)) (node (node (lf 12282159251) (lf 136353133527116) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091735) (lf 7969849198544423469064) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967054535) (lf 8781505950983259668512) (lf 14967054535) (lf 14967054535)) (lf 3195163)) (node (node (lf 4228128799) (lf 1144050657679884352) (lf 4228128799) (lf 4228128799)) (node (lf 140200551866527) (lf 828759097855049740) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862815) (lf 936849889374634032) (lf 140202833862815) (lf 140202833862815)) (lf 3539307))) (node (node (node (lf 13490004101) (lf 16644735115) (lf 13490004101) (lf 13490004101)) (node (lf 12282290339) (lf 96766418878476) (lf 12282290339) (lf 12282290339)) (node (lf 48933166948361) (lf 7674755343157132083220) (lf 48933166948361) (lf 48933166948361)) (lf 131407411765419)) (node (node (lf 14026940553) (lf 1026926278626246684) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 6272613635771236352008) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 7674566195271317061658) (lf 16040714439) (lf 16040714439)) (lf 210015244501054)) (node (node (lf 84122774184073) (lf 1116994974383554614) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974297) (lf 8191327221019652587528) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108007568218308758) (lf 891813892295540772) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3195179)) (node (node (lf 14966579351) (lf 136354744303688) (lf 14966579351) (lf 14966579351)) (node (lf 106115691323553) (lf 5903633724897170210836) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457250336) (lf 1071961177267748926) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 155653) (lf 155653)) (node (lf 35736342732825) (lf 9371981927318366765128) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115624206496) (lf 7231799298206673846292) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025179345) (lf 1071964475802632260) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 221195) (lf 136354475335776) (lf 221195) (lf 221195)) (node (lf 8486322024707295297670) (lf 114359142055956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 110514274869385) (lf 8191327227616722354196) (lf 110514274869385) (lf 110514274869385)) (lf 129207784521898)) (node (node (lf 1543675923) (lf 8855337961075482624028) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446957) (lf 7305631303900850290696) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395977) (lf 7305703371390492999706) (lf 53331750395977) (lf 53331750395977)) (lf 140204243140798)) (node (node (lf 119307280507017) (lf 8855337975369133785142) (lf 119307280507017) (lf 119307280507017)) (node (lf 16711622839) (lf 828743704692031500) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 7674737337554715590692) (lf 16711885013) (lf 16711885013)) (lf 3244337))) (node (node (node (lf 1335431) (lf 1035911486239457304) (lf 1335431) (lf 1335431)) (node (lf 123705863905425) (lf 125359359688800) (lf 123705863905425) (lf 123705863905425)) (node (lf 1613893) (lf 7010483405318030360596) (lf 1613893) (lf 1613893)) (node (lf 15772442787) (lf 8781532989073698357310) (lf 15772442787) (lf 15772442787))) (node (node (lf 112711552835717) (lf 1116987275788779544) (lf 112711552835717) (lf 112711552835717)) (node (lf 1400875) (lf 118761215164496) (lf 1400875) (lf 1400875)) (node (lf 129206375243971) (lf 828753600967917590) (lf 129206375243971) (lf 129206375243971)) (lf 140203773485287)) (node (node (lf 117108257235091) (lf 6863008545114027376684) (lf 117108257235091) (lf 117108257235091)) (node (lf 16174817457) (lf 7231871349203642138632) (lf 16174817457) (lf 16174817457)) (node (lf 123709085524113) (lf 7969732118148251156512) (lf 123709085524113) (lf 123709085524113)) (lf 3211529)) (node (node (lf 102815008792731) (lf 8855337977568157040698) (lf 102815008792731) (lf 102815008792731)) (node (lf 172627285327898) (lf 828747003226963980) (lf 172627285327898) (lf 172627285327898)) (node (lf 190221619118106) (lf 7305793449980110340134) (lf 190221619118106) (lf 190221619118106)) (lf 3195205))) (node (node (node (lf 2483200005) (lf 136351656796214) (lf 2483200005) (lf 2483200005)) (node (lf 15235080355) (lf 1144046260975550576) (lf 15235080355) (lf 15235080355)) (node (lf 8412634141899923931268) (lf 8781397857995132813332) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143526599) (lf 7969930297422576746566) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302667) (lf 8265042148516679974936) (lf 1302667) (lf 1302667)) (node (lf 8633913991695749628042) (lf 5903624711100845686792) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724082885) (lf 936849887629803542) (lf 114912724082885) (lf 114912724082885)) (lf 16175194289)) (node (node (lf 7822230220957683957892) (lf 1026943871886295084) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 855785093397463048) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569875) (lf 855785095008075808) (lf 14698569875) (lf 14698569875)) (lf 3195157)) (node (node (lf 88521223397517) (lf 136353670496320) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691405495) (lf 7969714092754625363980) (lf 106115691405495) (lf 106115691405495)) (node (lf 1679517) (lf 999900283755282474) (lf 1679517) (lf 1679517)) (lf 3473755))) (node (node (node (lf 319495) (lf 1008916276754251848) (lf 319495) (lf 319495)) (node (lf 15369281669) (lf 1117024664419172454) (lf 15369281669) (lf 15369281669)) (node (lf 15503843527) (lf 7305793440084505690132) (lf 15503843527) (lf 15503843527)) (lf 2040049)) (node (node (lf 3288473609) (lf 1116987276057215004) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 7674521149379438624776) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 7674755344256643710998) (lf 6375989319) (lf 6375989319)) (lf 17114783927)) (node (node (lf 13745439023113) (lf 125359359426656) (lf 13745439023113) (lf 13745439023113)) (node (lf 100617327796375) (lf 7969876220142187741192) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577667223) (lf 7969885240535582031904) (lf 16577667223) (lf 16577667223)) (lf 3391773)) (node (node (lf 4228112407) (lf 9371864833728054919240) (lf 4228112407) (lf 4228112407)) (node (lf 9371810785588751548574) (lf 882806691430170636) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 140202699612319) (lf 7674728336952530599984) (lf 140202699612319) (lf 140202699612319)) (lf 3408241)))) (node (node (node (node (lf 286731) (lf 112159246352395) (lf 286731) (lf 286731)) (node (lf 87045020344130017658339344) (lf 1117024662405906504) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5033730115) (lf 8191029990041315360788) (lf 5033730115) (lf 5033730115)) (node (lf 15101272225) (lf 999907981276201030) (lf 15101272225) (lf 15101272225))) (node (node (lf 1269899) (lf 136355146457194) (lf 1269899) (lf 1269899)) (node (lf 1450151) (lf 108862389141536) (lf 1450151) (lf 1450151)) (node (lf 14564270277) (lf 7674539171474529533974) (lf 14564270277) (lf 14564270277)) (lf 69826572574827)) (node (node (lf 10403094675) (lf 1008922875233304604) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333678096) (lf 8191075019440519381000) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53331750363153) (lf 8191210137324945391642) (lf 53331750363153) (lf 53331750363153)) (lf 3187075)) (node (node (lf 119309428007061) (lf 1144030865799495734) (lf 119309428007061) (lf 119309428007061)) (node (lf 136902151184565) (lf 7453151215494289850380) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101272217) (lf 8191291207615796346916) (lf 15101272217) (lf 15101272217)) (lf 3391803))) (node (node (node (lf 1597579) (lf 1143997877564981272) (lf 1597579) (lf 1597579)) (node (lf 8264866511433774596240) (lf 128658163007594) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125907571876035) (lf 7969714097152671875092) (lf 125907571876035) (lf 125907571876035)) (node (lf 125909249589412) (lf 7969930293024530235454) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 7527046280383705464964) (lf 7084369463003828371480) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102816082665643) (lf 6051162634893771505672) (lf 102816082665643) (lf 102816082665643)) (node (lf 129207314768067) (lf 7969741119849947774998) (lf 129207314768067) (lf 129207314768067)) (lf 9372026984762366017742)) (node (node (lf 117108525703317) (lf 7084387488397454164012) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282405043) (lf 7969741112153366380552) (lf 12282405043) (lf 12282405043)) (node (lf 8265082710607389065360) (lf 7305658338692754096160) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3326217)) (node (node (lf 6862900449933387776138) (lf 136353670447162) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 102816351084699) (lf 7453178237092054122508) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066955) (lf 7674737338654227218470) (lf 122610245066955) (lf 122610245066955)) (lf 3260743))) (node (node (node (lf 11074084997) (lf 1008908580441292858) (lf 11074084997) (lf 11074084997)) (node (lf 1315075282931302404) (lf 136354744451162) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1630279) (lf 7674611227969055965204) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 8781623070961850581072) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433735) (lf 1117004867975086104) (lf 1433735) (lf 1433735)) (node (lf 24741897609229) (lf 828743704423596040) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 7305766419586253045782) (lf 112713566560397) (lf 112713566560397)) (lf 2023651)) (node (node (lf 10256524826167014998022) (lf 1117024660526858284) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 99517749035156) (lf 936849886690279432) (lf 99517749035156) (lf 99517749035156)) (node (lf 14564368533) (lf 972878685319921696) (lf 14564368533) (lf 14564368533)) (lf 3211543)) (node (node (lf 88521223348365) (lf 1117015865775882304) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691372719) (lf 7969732107153134878732) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913153249393756454942) (lf 8781505956480817807402) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3490145))) (node (node (node (lf 1368199) (lf 116561923891276) (lf 1368199) (lf 1368199)) (node (lf 125906229436549) (lf 1144050660901109872) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 8191237155624174780436) (lf 48933166964805) (lf 48933166964805)) (lf 1925227)) (node (node (lf 5436219409) (lf 7084369465202851627036) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 828747002958528520) (lf 4228243495) (lf 4228243495)) (node (lf 14027448519) (lf 8781623039076013375510) (lf 14027448519) (lf 14027448519)) (lf 16712130777)) (node (node (lf 48929945346057) (lf 136354878357606) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925158) (lf 7674737322161552801800) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577716423) (lf 7305658340891777351716) (lf 16577716423) (lf 16577716423)) (lf 3227941)) (node (node (lf 10805829783) (lf 1026940575230410824) (lf 10805829783) (lf 10805829783)) (node (lf 1581121) (lf 972878683977744396) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 7969885249331675054128) (lf 1843297) (lf 1843297)) (lf 3506545)))) (node (node (node (node (lf 548899) (lf 819738704393715736) (lf 548899) (lf 548899)) (node (lf 106113677910173) (lf 136353670594636) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161584323) (lf 7305604288900155785236) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 999910180299456586) (lf 15504023779) (lf 15504023779))) (node (node (lf 42334217805837) (lf 139654620864638) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879620745) (lf 104465013653546) (lf 11879620745) (lf 11879620745)) (node (lf 14564270217) (lf 7305631311597431685142) (lf 14564270217) (lf 14564270217)) (lf 110621361578709332299202606)) (node (node (lf 12013723795) (lf 1117015863359963164) (lf 12013723795) (lf 12013723795)) (node (lf 12953460911) (lf 828752500516749320) (lf 12953460911) (lf 12953460911)) (node (lf 114912858317001) (lf 7969885237237047148570) (lf 114912858317001) (lf 114912858317001)) (lf 3318163)) (node (node (lf 7969714099905612644488) (lf 1117019163639726134) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16711688377) (lf 6272568601973985820684) (lf 16711688377) (lf 16711688377)) (node (lf 123709622493337) (lf 7305703377987562766374) (lf 123709622493337) (lf 123709622493337)) (lf 3309887))) (node (node (node (lf 7158066364012550996100) (lf 837764098019508268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8265006124671490523280) (lf 1053968770869837926) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 125908377215173) (lf 7305649324896429572116) (lf 125908377215173) (lf 125908377215173)) (node (lf 196819964190758) (lf 8781623061066245931070) (lf 196819964190758) (lf 196819964190758))) (node (node (lf 385055) (lf 1116994972370288664) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 828739306377019400) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058123378647646346) (lf 7231916392896497319958) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 9372026984762097385646)) (node (node (lf 99516339626117) (lf 9371810775139363586092) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550856883) (lf 7305676339897124077576) (lf 12550856883) (lf 12550856883)) (node (lf 8855446076609772716176) (lf 7010528447911373914144) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3293453)) (node (node (lf 8043618172539877081226) (lf 136354744188986) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816283967642) (lf 6125039685380314759180) (lf 102816283967642) (lf 102816283967642)) (node (lf 1794261) (lf 7010555475006696325162) (lf 1794261) (lf 1794261)) (lf 3195211))) (node (node (node (lf 13221601413) (lf 1144016569262653498) (lf 13221601413) (lf 13221601413)) (node (lf 12148056227) (lf 136354744500320) (lf 12148056227) (lf 12148056227)) (node (lf 98531217785703672605851654) (lf 7674638249566820237332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1974503)) (node (node (lf 1695919) (lf 8855446045267516456984) (lf 1695919) (lf 1695919)) (node (lf 95119232770189) (lf 7674512142180183867400) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758931085) (lf 7674728322658879438870) (lf 13758931085) (lf 13758931085)) (lf 1859763)) (node (node (lf 10671562903) (lf 136352328220736) (lf 10671562903) (lf 10671562903)) (node (lf 170428463505430) (lf 7231979435594699227144) (lf 170428463505430) (lf 170428463505430)) (node (lf 14967054547) (lf 7674701306558673305632) (lf 14967054547) (lf 14967054547)) (lf 3326231)) (node (node (lf 720662262378037388) (lf 1117019164310814784) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140200686117023) (lf 7010528436916257636364) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114603743) (lf 7969930282029413957674) (lf 17114603743) (lf 17114603743)) (lf 3391851))) (node (node (node (lf 9740205138888510980100) (lf 123159530528864) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 114358336749576) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964745) (lf 7969885233938512265236) (lf 48933166964745) (lf 48933166964745)) (lf 199018785882154)) (node (node (lf 14026940557) (lf 1026922980091314204) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 7969687068957837836296) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 7010483408616565243930) (lf 14966972619) (lf 14966972619)) (lf 69826438225983)) (node (node (lf 10330573015638421454868) (lf 7379535399074901999670) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9076653868811560468630) (lf 7969930263337716285448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568621060246) (lf 7010555471708161441828) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3227943)) (node (node (lf 12819095707) (lf 1117015866312753224) (lf 12819095707) (lf 12819095707)) (node (lf 1441187619047604256) (lf 7674737324360576057356) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332287299617) (lf 909831590682116158) (lf 53332287299617) (lf 53332287299617)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 116558434197528) (lf 1204357) (lf 1204357)) (node (lf 106113677893785) (lf 136354744336460) (lf 106113677893785) (lf 106113677893785)) (node (lf 15235342531) (lf 6051252713483388846100) (lf 15235342531) (lf 15235342531)) (node (lf 15772475619) (lf 1071978769453793374) (lf 15772475619) (lf 15772475619))) (node (node (lf 95117487743109) (lf 1116978479695626264) (lf 95117487743109) (lf 95117487743109)) (node (lf 1515697) (lf 114361960628286) (lf 1515697) (lf 1515697)) (node (lf 99739700883462732043010058) (lf 6493992586751244533782) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 132507192090799)) (node (node (lf 1220629) (lf 1117021360918183964) (lf 1220629) (lf 1220629)) (node (lf 16174686381) (lf 6272640657369000624136) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353743) (lf 7010501426313609642016) (lf 132506252353743) (lf 132506252353743)) (lf 3482023)) (node (node (lf 1269787) (lf 7379562422871689527354) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 7453160222693544607756) (lf 1531963) (lf 1531963)) (node (lf 9150593986187708924056) (lf 936849888703545382) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3473729))) (node (node (node (lf 2483101701) (lf 864791193341919286) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 1080992567657365610) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 7231871355800711905300) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911047) (lf 7969930296323065118788) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187975) (lf 9371810764144247308312) (lf 1187975) (lf 1187975)) (node (lf 6862972516324592599178) (lf 7674476113383164837896) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 855785094336987158) (lf 44535388921869) (lf 44535388921869)) (lf 202317723713616)) (node (node (lf 6641530511650192507012) (lf 125358554054700) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550824083) (lf 7231916385199915925512) (lf 12550824083) (lf 12550824083)) (node (lf 1794259) (lf 7453277327278972731424) (lf 1794259) (lf 1794259)) (lf 3260687)) (node (node (lf 15944730714125) (lf 1117002671636152384) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956087) (lf 7231844329804901122060) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843405) (lf 891813892698193962) (lf 1843405) (lf 1843405)) (lf 3244369))) (node (node (node (lf 7231862348606289805445) (lf 1144019867797536832) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611185285) (lf 136355147186282) (lf 11611185285) (lf 11611185285)) (node (lf 13893181639) (lf 936849887495585812) (lf 13893181639) (lf 13893181639)) (lf 16175112393)) (node (node (lf 2214731789) (lf 1117019161626460184) (lf 2214731789) (lf 2214731789)) (node (lf 96768634470540) (lf 6493929528659879837704) (lf 96768634470540) (lf 96768634470540)) (node (lf 6376005711) (lf 7453376400973216923670) (lf 6376005711) (lf 6376005711)) (lf 2040055)) (node (node (lf 12282224791) (lf 15302557876) (lf 12282224791) (lf 12282224791)) (node (lf 135802505339063) (lf 8781505937789120135176) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577716441) (lf 7305793446681575456800) (lf 16577716441) (lf 16577716441)) (lf 3244315)) (node (node (lf 6375612447) (lf 8043699260418551283784) (lf 6375612447) (lf 6375612447)) (node (lf 140200551833775) (lf 7010555458514021908492) (lf 140200551833775) (lf 140200551833775)) (node (lf 14967070927) (lf 972878686393663536) (lf 14967070927) (lf 14967070927)) (lf 3162479))) (node (node (node (lf 10268844169) (lf 1008926172358901850) (lf 10268844169) (lf 10268844169)) (node (lf 15503515811) (lf 104463000387596) (lf 15503515811) (lf 15503515811)) (node (lf 48933703852041) (lf 8191264177221939052564) (lf 48933703852041) (lf 48933703852041)) (lf 129207851638955)) (node (node (lf 11879587985) (lf 1116998271173656604) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 6493974564656153624584) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 7969714100451206758426) (lf 16040845519) (lf 16040845519)) (lf 140204310388927)) (node (node (lf 101715094462613) (lf 7379562420672666271798) (lf 101715094462613) (lf 101715094462613)) (node (lf 136901614297269) (lf 5534689831825006821388) (lf 136901614297269) (lf 136901614297269)) (node (lf 1777753) (lf 909828290805055524) (lf 1777753) (lf 1777753)) (lf 3244331)) (node (node (lf 14966841503) (lf 1144039663100477512) (lf 14966841503) (lf 14966841503)) (node (lf 106115288670369) (lf 6051207677487115059220) (lf 106115288670369) (lf 106115288670369)) (node (lf 12986944728738332016672) (lf 891820490707484740) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 83571943604235) (lf 286725) (lf 286725)) (node (lf 53328528777241) (lf 8855491107652069310536) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115221553312) (lf 7305586274501646270484) (lf 106115221553312) (lf 106115221553312)) (node (lf 123710025179297) (lf 909835988728627270) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 352267) (lf 16644866183) (lf 352267) (lf 352267)) (node (lf 11879637157) (lf 104463939911706) (lf 11879637157) (lf 11879637157)) (node (lf 14027399367) (lf 7010456384819777716246) (lf 14027399367) (lf 14027399367)) (lf 1071985919098699946)) (node (node (lf 1812111379) (lf 1117002669220233244) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 7453205256490795139080) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62127843418185) (lf 855785094605422618) (lf 62127843418185) (lf 62127843418185)) (lf 140203706269886)) (node (node (lf 88520954912905) (lf 9371846809433940754486) (lf 88520954912905) (lf 88520954912905)) (node (lf 136901614297241) (lf 7010429357724455305228) (lf 136901614297241) (lf 136901614297241)) (node (lf 14564368537) (lf 7969885242734605287460) (lf 14564368537) (lf 14564368537)) (lf 3309873))) (node (node (node (lf 1597575) (lf 1080947482513244184) (lf 1597575) (lf 1597575)) (node (lf 123708011454617) (lf 1035951073825439840) (lf 123708011454617) (lf 123708011454617)) (node (lf 11953832472922519257092) (lf 7231844334202947633172) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8634112179769926238370) (lf 7674737351848366751806) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112711552966797) (lf 125356406407192) (lf 112711552966797) (lf 112711552966797)) (node (lf 58827831877675) (lf 5460866824533992112136) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314784459) (lf 7231871356900223533078) (lf 129207314784459) (lf 129207314784459)) (lf 140203773485263)) (node (node (lf 99516339626131) (lf 7084369473998944649260) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686353) (lf 7305658325498614562824) (lf 16174686353) (lf 16174686353)) (node (lf 132505178546321) (lf 6494001599448057430048) (lf 132505178546321) (lf 132505178546321)) (lf 3227913)) (node (node (lf 102815008776339) (lf 9371846811632964010042) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276715) (lf 7010456379322219577356) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967070923) (lf 7674728331454972461094) (lf 14967070923) (lf 14967070923)) (lf 3162439))) (node (node (node (lf 4630683653) (lf 1144014370239397942) (lf 4630683653) (lf 4630683653)) (node (lf 12013887651) (lf 139654621462654) (lf 12013887651) (lf 12013887651)) (node (lf 8412670170696942895236) (lf 828755799856988180) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 127008828350631) (lf 8191291226307494019142) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433739) (lf 8265060162915189489688) (lf 1433739) (lf 1433739)) (node (lf 1417261) (lf 6051198663690790535176) (lf 1417261) (lf 1417261)) (node (lf 14027432139) (lf 972878684648833046) (lf 14027432139) (lf 14027432139)) (lf 132507191877809)) (node (node (lf 7822230220957885309060) (lf 136354744074284) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101167217918116) (lf 882806691161735176) (lf 101167217918116) (lf 101167217918116)) (node (lf 119311307530389) (lf 882806692772347936) (lf 119311307530389) (lf 119311307530389)) (lf 3227925)) (node (node (lf 10805813403) (lf 1144030866470584384) (lf 10805813403) (lf 10805813403)) (node (lf 106115691405487) (lf 8191075021639542636556) (lf 106115691405487) (lf 106115691405487)) (node (lf 1008926177527169180) (lf 1071957877793341482) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3318163))) (node (node (node (lf 581639) (lf 125357748445256) (lf 581639) (lf 581639)) (node (lf 99517413499013) (lf 1144050660230021222) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 7453367392674450538516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1974473)) (node (node (lf 5435957257) (lf 918833290499686428) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 7969669054559328321544) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 7969930271034297679894) (lf 7449731143) (lf 7449731143)) (lf 2023655)) (node (node (lf 48929945346069) (lf 136354475704416) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642742935) (lf 8191237149027105013768) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967005383) (lf 8191246169420499304480) (lf 14967005383) (lf 14967005383)) (lf 3244321)) (node (node (lf 6375596055) (lf 125358554284104) (lf 6375596055) (lf 6375596055)) (node (lf 9371810785588751483038) (lf 891813890684928012) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17114587343) (lf 7969876242132420296752) (lf 17114587343) (lf 17114587343)) (lf 3441009)))) (node (node (node (node (lf 548875) (lf 123154362793995) (lf 548875) (lf 548875)) (node (lf 87046200935750735069642768) (lf 9372026963314640552008) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033746499) (lf 828747003763834900) (lf 5033746499) (lf 5033746499)) (node (lf 15101206689) (lf 1071965575314260038) (lf 15101206689) (lf 15101206689))) (node (node (lf 1400971) (lf 136355549077616) (lf 1400971) (lf 1400971)) (node (lf 1515687) (lf 114359947362336) (lf 1515687) (lf 1515687)) (node (lf 13490495625) (lf 8191048005539336503318) (lf 13490495625) (lf 13490495625)) (lf 69826572574823)) (node (node (lf 12013707411) (lf 136353670201372) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 8781370829800298774536) (lf 11879702701) (lf 11879702701)) (node (lf 62127843385361) (lf 7305793443383040573466) (lf 62127843385361) (lf 62127843385361)) (lf 3195139)) (node (node (lf 119307817394313) (lf 1117015865104793654) (lf 119307817394313) (lf 119307817394313)) (node (lf 12416622745) (lf 7674512144379207122956) (lf 12416622745) (lf 12416622745)) (node (lf 16711885001) (lf 828755801064947750) (lf 16711885001) (lf 16711885001)) (lf 3440955))) (node (node (node (lf 1335443) (lf 116558702632988) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624773784) (lf 131956697890928) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 117111747289283) (lf 8191075026037589147668) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 8191291221909447508030) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980976582794) (lf 1116992773347000344) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 129204361732267) (lf 6124949611188743929864) (lf 129204361732267) (lf 129204361732267)) (node (lf 8043708269824413548682) (lf 6494019608349008805910) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 9372026984762366017710)) (node (node (lf 99516071190661) (lf 1116994973712465964) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550840499) (lf 6494019600652427411464) (lf 12550840499) (lf 12550840499)) (node (lf 8855378520966094717072) (lf 7674593220167616217120) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3178765)) (node (node (lf 8043492070650799079562) (lf 1144030866067931194) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466155454634) (lf 7674539165976971395084) (lf 104466155454634) (lf 104466155454634)) (node (lf 122610245001371) (lf 7969885243834116915238) (lf 122610245001371) (lf 122610245001371)) (lf 3293511))) (node (node (node (lf 13221568645) (lf 1053944576715079738) (lf 13221568645) (lf 13221568645)) (node (lf 1315075282931302404) (lf 1117024663613866074) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 56629748359235) (lf 7231916391796985692180) (lf 56629748359235) (lf 56629748359235)) (lf 9076870067985174806694)) (node (node (lf 1695879) (lf 125358553890840) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 7231790284410349322248) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432133) (lf 8191210135125922136086) (lf 14027432133) (lf 14027432133)) (lf 2023635)) (node (node (lf 10256632915856673923078) (lf 1144050656337707052) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 101167217803412) (lf 972878683709308936) (lf 101167217803412) (lf 101167217803412)) (node (lf 119311307415701) (lf 999900283084193824) (lf 119311307415701) (lf 119311307415701)) (lf 3227927)) (node (node (lf 10805813397) (lf 9371954901322555981888) (lf 10805813397) (lf 10805813397)) (node (lf 106115691372703) (lf 8781388846397831544844) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913288357932668928030) (lf 7674737340853250474026) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3514795))) (node (node (node (lf 1630343) (lf 136353133191244) (lf 1630343) (lf 1630343)) (node (lf 8412526040113556504708) (lf 81372987424776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 8781532965983954173972) (lf 40136939708425) (lf 40136939708425)) (lf 61030076604459)) (node (node (lf 9731940489) (lf 1116992773615435804) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 7231817306008113594376) (lf 7449468967) (lf 7449468967)) (node (lf 14966989007) (lf 6051252716781923729434) (lf 14966989007) (lf 14966989007)) (lf 16711884985)) (node (node (lf 18143619751945) (lf 136355146793066) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925142) (lf 7969885227341442498568) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14966907031) (lf 828755800930730020) (lf 14966907031) (lf 14966907031)) (lf 3309861)) (node (node (lf 12819112095) (lf 8855419050058031251528) (lf 12819112095) (lf 12819112095)) (node (lf 35738356162593) (lf 999900281742016524) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018385) (lf 7969903263730184568880) (lf 53332690018385) (lf 53332690018385)) (lf 3539313)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837753102903230488) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910169) (lf 1117012568046256204) (lf 106113677910169) (lf 106113677910169)) (node (lf 15235326147) (lf 7674539170375017906196) (lf 15235326147) (lf 15235326147)) (node (lf 15772459235) (lf 972891881070067792) (lf 15772459235) (lf 15772459235))) (node (node (lf 80999653353768227677749252) (lf 7379400274593406222360) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450149) (lf 130853293113386) (lf 1450149) (lf 1450149)) (node (lf 7969930299079227113608) (lf 7674566193072293806102) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507192090855)) (node (node (lf 12013756563) (lf 9371954881531346681884) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607919) (lf 7305649318299359805448) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178595533) (lf 6125057710773940551712) (lf 132505178595533) (lf 132505178595533)) (lf 3326211)) (node (node (lf 7969822186296669536392) (lf 1117021362663014454) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 136902151184537) (lf 6493929530858903093260) (lf 136902151184537) (lf 136902151184537)) (node (lf 119311307448473) (lf 882806693175001126) (lf 119311307448473) (lf 119311307448473)) (lf 3350935))) (node (node (node (lf 1089541) (lf 136350985707564) (lf 1089541) (lf 1089541)) (node (lf 2617548835) (lf 1080990368634110054) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853765) (lf 7674584206371291693076) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911075) (lf 7674737355146901635140) (lf 16040911075) (lf 16040911075))) (node (node (lf 647199) (lf 9371783742546483036184) (lf 647199) (lf 647199)) (node (lf 102816082649251) (lf 7231754255613330292744) (lf 102816082649251) (lf 102816082649251)) (node (lf 8634058124478159274122) (lf 7305703369191469744150) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 9372022478413690945710)) (node (node (lf 117108525670533) (lf 1117002670293975084) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388643) (lf 7674611221371986198536) (lf 12282388643) (lf 12282388643)) (node (lf 1745107) (lf 828759099197227040) (lf 1745107) (lf 1745107)) (lf 3162383)) (node (node (lf 1286173) (lf 1144039662160953402) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 6493974566855176880140) (lf 1564735) (lf 1564735)) (node (lf 1794253) (lf 7305703380186586021930) (lf 1794253) (lf 1794253)) (lf 3293515))) (node (node (node (lf 11074183301) (lf 900825487650652224) (lf 11074183301) (lf 11074183301)) (node (lf 15369281699) (lf 1117024664016519264) (lf 15369281699) (lf 15369281699)) (node (lf 12027736546106338197510) (lf 855785094202769428) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2040039)) (node (node (lf 7600842271574581133446) (lf 1117015863091527704) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390243469) (lf 7969660047360073564168) (lf 97318390243469) (lf 97318390243469)) (node (lf 936861435992506508) (lf 7969876227838769135638) (lf 936861435992506508) (lf 936861435992506508)) (lf 1728691)) (node (node (lf 12282175639) (lf 125357748813896) (lf 12282175639) (lf 12282175639)) (node (lf 105015777091763) (lf 7305766411889671651336) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564352199) (lf 7969849211738563002400) (lf 14564352199) (lf 14564352199)) (lf 3424537)) (node (node (lf 2214846491) (lf 1117021363334103104) (lf 2214846491) (lf 2214846491)) (node (lf 140200551866551) (lf 7453250294686092181516) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101321375) (lf 882806693846089776) (lf 15101321375) (lf 15101321375)) (lf 3441003))) (node (node (node (lf 9740205143287027277830) (lf 131955623518320) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10847144907794593103878) (lf 81373255860236) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852101) (lf 8191246162823429537812) (lf 48933703852101) (lf 48933703852101)) (lf 131407411962059)) (node (node (lf 10805715081) (lf 9371783744745506291740) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 6051252706886319079432) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 7231844337501482516506) (lf 16040714443) (lf 16040714443)) (lf 210015244632158)) (node (node (lf 10330573011789929414664) (lf 954865387798216758) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115288719541) (lf 8191291192222633558024) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108004269683425430) (lf 7305703376888051138596) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3309863)) (node (node (lf 14966579355) (lf 1053967670552903752) (lf 14966579355) (lf 14966579355)) (node (lf 175926222913568) (lf 7969885229540465754124) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401457315920) (lf 972881985465417790) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 981868290979348504) (lf 1335429) (lf 1335429)) (node (lf 106113677893777) (lf 1117024662674341964) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161633475) (lf 6125039689778361270292) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 7305793463174249873470) (lf 15504007363) (lf 15504007363))) (node (node (lf 95118293082253) (lf 9371648634557661675544) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450121) (lf 118760007204926) (lf 1450121) (lf 1450121)) (node (lf 99740291179273090748661770) (lf 7305649325995941199894) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140203907735783)) (node (node (lf 10182728842672787832836) (lf 1117024659453116444) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 106114751766673) (lf 6494001586253917896712) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724066449) (lf 7231862355198526914592) (lf 114912724066449) (lf 114912724066449)) (lf 3514795)) (node (node (lf 50031738724379) (lf 954868686601584698) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 7674521151578461880332) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 972878685722574886) (lf 1794139) (lf 1794139)) (lf 3506497))) (node (node (node (lf 4630585349) (lf 116560447463478) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 136355147055210) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 7305658332095684329492) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911015) (lf 8191291225207982391364) (lf 16040911015) (lf 16040911015))) (node (node (lf 1302673) (lf 7527172385566955733016) (lf 1302673) (lf 1302673)) (node (lf 8633859947400709554314) (lf 7969624018563054534664) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 882806692101259286) (lf 42336231399437) (lf 42336231399437)) (lf 202317723713584)) (node (node (lf 7822122132367603810436) (lf 136353670332460) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 6863008549520194945170) (lf 7305703361494888349704) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728707) (lf 7674638256163890004000) (lf 1728707) (lf 1728707)) (lf 3293455)) (node (node (lf 18143888187405) (lf 9371846814931498893376) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705591) (lf 7305631306099873546252) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843357) (lf 909828291207708714) (lf 1843357) (lf 1843357)) (lf 3342673))) (node (node (node (lf 1105927) (lf 918844284475113544) (lf 1105927) (lf 1105927)) (node (lf 15369347237) (lf 136355549839472) (lf 15369347237) (lf 15369347237)) (node (lf 15503794375) (lf 972878684514615316) (lf 15503794375) (lf 15503794375)) (lf 1974501)) (node (node (lf 3288473613) (lf 1117021360649748504) (lf 3288473613) (lf 3288473613)) (node (lf 95119165653132) (lf 828744803935240200) (lf 95119165653132) (lf 95119165653132)) (node (lf 5302214727) (lf 7674737329858134196246) (lf 5302214727) (lf 5302214727)) (lf 16712130743)) (node (node (lf 6715326495144419672198) (lf 16644735156) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107859607) (lf 7305793433487435923464) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967054487) (lf 7674728328156437577760) (lf 14967054487) (lf 14967054487)) (lf 3277083)) (node (node (lf 2080595991) (lf 8265060189303468556360) (lf 2080595991) (lf 2080595991)) (node (lf 140200551833759) (lf 7305703363693911605260) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114587355) (lf 1071957878195994672) (lf 17114587355) (lf 17114587355)) (lf 3285391))) (node (node (node (lf 13490135177) (lf 136354072715354) (lf 13490135177) (lf 13490135177)) (node (lf 12282355879) (lf 114358605185036) (lf 12282355879) (lf 12282355879)) (node (lf 12101460473106039095304) (lf 7969930269934786052116) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 130857656139978)) (node (node (lf 14027071633) (lf 9371810766343270563868) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 828750301493461000) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 7305658335394219212826) (lf 1712209) (lf 1712209)) (lf 140203773386943)) (node (node (lf 119307280507029) (lf 954868686333149238) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953526455) (lf 5903624713299868942348) (lf 12953526455) (lf 12953526455)) (node (lf 53332287234073) (lf 936849888569327652) (lf 53332287234073) (lf 53332287234073)) (lf 3309867)) (node (node (lf 8191210140627843104918) (lf 8634112164368642523208) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 869299194036617376) (lf 6124994653782087483412) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1585320401054597152) (lf 909834889216999492) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3408255))))) (node (node (node (node (node (lf 548869) (lf 100064618266635) (lf 548869) (lf 548869)) (node (lf 53330676293661) (lf 1117021363870974024) (lf 53330676293661) (lf 53330676293661)) (node (lf 1597507) (lf 7674521155976508391444) (lf 1597507) (lf 1597507)) (node (lf 123710025113761) (lf 936857586492899398) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 614411) (lf 16644866187) (lf 614411) (lf 614411)) (node (lf 11208532105) (lf 12349341728) (lf 11208532105) (lf 11208532105)) (node (lf 14564270279) (lf 7231817313704694988822) (lf 14564270279) (lf 14564270279)) (lf 1957999)) (node (node (lf 1812127763) (lf 9371846795140289593372) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 7674566185375712411656) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192781) (lf 891813891624452122) (lf 62128917192781) (lf 62128917192781)) (lf 1148553160883421374)) (node (node (lf 101715631349909) (lf 1117004869988352054) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526453) (lf 7231790286609372577804) (lf 12953526453) (lf 12953526453)) (node (lf 15101272265) (lf 8191246171619522560036) (lf 15101272265) (lf 15101272265)) (lf 3424567))) (node (node (node (lf 1204363) (lf 136349643497496) (lf 1204363) (lf 1204363)) (node (lf 123708011454609) (lf 136354475966560) (lf 123708011454609) (lf 123708011454609)) (node (lf 112713432342723) (lf 7305631310497920057364) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789637) (lf 7969885257028256448574) (lf 15369789637) (lf 15369789637))) (node (node (lf 6346382602072256233604) (lf 136351522684952) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90067113590792198824411146) (lf 5682227753418909384712) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416439491) (lf 7305658333195195957270) (lf 120410416439491) (lf 120410416439491)) (lf 140203773485231)) (node (node (lf 117110136283283) (lf 1116992774689177644) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607889) (lf 7453232278088559411208) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353681) (lf 828753601639006240) (lf 132506252353681) (lf 132506252353681)) (lf 3260681)) (node (node (lf 120409073901723) (lf 1117004870256787514) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276699) (lf 7231817308207136849932) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967070875) (lf 7969876236634862157862) (lf 14967070875) (lf 14967070875)) (lf 3211591))) (node (node (node (lf 9463472261) (lf 900822189384204346) (lf 9463472261) (lf 9463472261)) (node (lf 15235113123) (lf 1026943874973302874) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172895966150788) (lf 7231889370199221420052) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726941383) (lf 8191327255104513048646) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695883) (lf 1026932875427676184) (lf 1695883) (lf 1695883)) (node (lf 26941055131685) (lf 6124985639985762959368) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 999900282413105174) (lf 114912724082829) (lf 114912724082829)) (lf 16174948529)) (node (node (lf 1237015) (lf 1117019162968637484) (lf 1237015) (lf 1237015)) (node (lf 101167217918100) (lf 891813890416492552) (lf 101167217918100) (lf 101167217918100)) (node (lf 117112149942421) (lf 891813892027105312) (lf 117112149942421) (lf 117112149942421)) (lf 3293461)) (node (node (lf 86322065875085) (lf 1026940574693539904) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405471) (lf 828752500785184780) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826911) (lf 7453340383171314171946) (lf 1826911) (lf 1826911)) (lf 3342687))) (node (node (node (lf 1122439) (lf 125357748478024) (lf 1122439) (lf 1122439)) (node (lf 125906229502117) (lf 1117024664687607914) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 7674728321559367811092) (lf 1646665) (lf 1646665)) (lf 2040009)) (node (node (lf 3288604689) (lf 136351522717724) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 5903651732698609958920) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 8191291199919214952470) (lf 7449862223) (lf 7449862223)) (lf 16577781943)) (node (node (lf 18143619768329) (lf 128658162745450) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322647) (lf 8781532959386884407304) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967005335) (lf 7674755349754201849888) (lf 14967005335) (lf 14967005335)) (lf 3277089)) (node (node (lf 6375858207) (lf 1080980472224153672) (lf 6375858207) (lf 6375858207)) (node (lf 9371810785588483047582) (lf 909828289194442764) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114587295) (lf 8191237171017337569328) (lf 17114587295) (lf 17114587295)) (lf 3457393)))) (node (node (node (node (lf 286739) (lf 702645113813434392) (lf 286739) (lf 286739)) (node (lf 87046201075363972919787536) (lf 1144050658216755272) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13356277955) (lf 7010456383720266088468) (lf 13356277955) (lf 13356277955)) (node (lf 123709622460577) (lf 936859785516154954) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1663115) (lf 136355549110384) (lf 1663115) (lf 1663115)) (node (lf 1368201) (lf 118757993938976) (lf 1368201) (lf 1368201)) (node (lf 14564335817) (lf 828750302432985110) (lf 14564335817) (lf 14564335817)) (lf 69826438324327)) (node (node (lf 14161191059) (lf 1117012564825030684) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 6272631650169745866760) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553901283135817486237712) (lf 7453376403172240179226) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3227907)) (node (node (lf 119309428072601) (lf 136354744156214) (lf 119309428072601) (lf 119309428072601)) (node (lf 16711622837) (lf 7969660049559096819724) (lf 16711622837) (lf 16711622837)) (node (lf 14564270233) (lf 7453250308979743342630) (lf 14564270233) (lf 14564270233)) (lf 3473723))) (node (node (node (lf 1597587) (lf 116558702665756) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624773776) (lf 16644866260) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907840311491) (lf 6125057704176870785044) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 8781587032269226901566) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046286980775231620) (lf 9371765728147973521432) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 102815948431523) (lf 6272523563778688778248) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634004080183119200394) (lf 7305676347593705472022) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8855513644349823500462)) (node (node (lf 117108257235077) (lf 9371783753541599313964) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148170915) (lf 828755799051681800) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609906966672) (lf 6494019613846566944800) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3195149)) (node (node (lf 8043618172539944263818) (lf 1026943872825819194) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 104466155454618) (lf 7969687071156861091852) (lf 104466155454618) (lf 104466155454618)) (node (lf 999919527894007962) (lf 7969930279830390702118) (lf 999919527894007962) (lf 999919527894007962)) (lf 3342663))) (node (node (node (lf 10000375941) (lf 1080966174479351866) (lf 10000375941) (lf 10000375941)) (node (lf 160531180961796) (lf 1053967672163516512) (lf 160531180961796) (lf 160531180961796)) (node (lf 56630151028807) (lf 7305703368091958116372) (lf 56630151028807) (lf 56630151028807)) (lf 16711999717)) (node (node (lf 1433759) (lf 136353670168600) (lf 1433759) (lf 1433759)) (node (lf 97318390292645) (lf 7305577260705321746440) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 7305793441184017317910) (lf 114912724033677) (lf 114912724033677)) (lf 2023603)) (node (node (lf 10256632915856606773254) (lf 136351657132086) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1499191) (lf 999900281473581064) (lf 1499191) (lf 1499191)) (node (lf 14295802005) (lf 1071957877122252832) (lf 14295802005) (lf 14295802005)) (lf 3277079)) (node (node (lf 10805813389) (lf 136354744238144) (lf 10805813389) (lf 10805813389)) (node (lf 140200686117047) (lf 7305658327697637818380) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101321435) (lf 7969885246033140170794) (lf 15101321435) (lf 15101321435)) (lf 3539297))) (node (node (node (lf 40133852274697) (lf 119860995645530) (lf 40133852274697) (lf 40133852274697)) (node (lf 30239724199971) (lf 82472499068936) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933703852103) (lf 7453376399873705295892) (lf 48933703852103) (lf 48933703852103)) (lf 199018987479114)) (node (node (lf 10805715085) (lf 9371765730346996776988) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 7305604282303086018568) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 6272613645666841002010) (lf 16040730831) (lf 16040730831)) (lf 136905708208312)) (node (node (lf 48929945329673) (lf 136355549446256) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076626847213796245654) (lf 8191246156226359771144) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568621060294) (lf 7010528450110397169700) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3162407)) (node (node (lf 14966595743) (lf 1026943873765343304) (lf 14966595743) (lf 14966595743)) (node (lf 175926223028272) (lf 1071957875780075532) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690018337) (lf 7969930285327948841008) (lf 53332690018337) (lf 53332690018337)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 900803497418096664) (lf 1106053) (lf 1106053)) (node (lf 123705863954585) (lf 1026943874033778764) (lf 123705863954585) (lf 123705863954585)) (node (lf 13624729795) (lf 7969687075554907602964) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 999913478834339920) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000833945388945089052676) (lf 954848893110288408) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1515685) (lf 104465416306736) (lf 1515685) (lf 1515685)) (node (lf 1663051) (lf 7969714098252183502870) (lf 1663051) (lf 1663051)) (lf 140203907735787)) (node (node (lf 14161240211) (lf 136354743943196) (lf 14161240211) (lf 14161240211)) (node (lf 12953460909) (lf 7674584199774221926408) (lf 12953460909) (lf 12953460909)) (node (lf 123709085573321) (lf 6272631663363885400096) (lf 123709085573321) (lf 123709085573321)) (lf 3350935)) (node (node (lf 7969822190145161576584) (lf 1117024661197946934) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16711622809) (lf 7231799293808627335180) (lf 16711622809) (lf 16711622809)) (node (lf 136903762026649) (lf 891813892429758502) (lf 136903762026649) (lf 136903762026649)) (lf 3375425))) (node (node (node (lf 872488965) (lf 16644472967) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 136354878619750) (lf 2886000675) (lf 2886000675)) (node (lf 125907571875973) (lf 8191093040436098662420) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007367) (lf 7969885260326791331908) (lf 15504007367) (lf 15504007367))) (node (node (lf 81605370723245044590002182) (lf 1026926278357811224) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167055019) (lf 7305541231908302716936) (lf 129205167055019) (lf 129205167055019)) (node (lf 1679437) (lf 7674638250666331865110) (lf 1679437) (lf 1679437)) (lf 1974385)) (node (node (lf 117110136348821) (lf 954875282731925548) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388627) (lf 828759097586614280) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 7010555469509138186272) (lf 14295916739) (lf 14295916739)) (lf 3211535)) (node (node (lf 18143888236565) (lf 1117024661466382394) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244535) (lf 828750301761896460) (lf 35738356244535) (lf 35738356244535)) (node (lf 1794205) (lf 7969786166841337839658) (lf 1794205) (lf 1794205)) (lf 3342667))) (node (node (node (lf 13221666949) (lf 136352327852096) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436579) (lf 1144050659827368032) (lf 125906229436579) (lf 125906229436579)) (node (lf 113812943986883) (lf 882806691967041556) (lf 113812943986883) (lf 113812943986883)) (lf 1892553)) (node (node (lf 1187857) (lf 9371954879332323426328) (lf 1187857) (lf 1187857)) (node (lf 792728653582860428) (lf 8781316786604770230280) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 8191237156723686408214) (lf 5436465227) (lf 5436465227)) (lf 135255098540210)) (node (node (lf 10671546515) (lf 136352865091656) (lf 10671546515) (lf 10671546515)) (node (lf 101717107957911) (lf 7674701293364533772296) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564352151) (lf 8191210140623480274976) (lf 14564352151) (lf 14564352151)) (lf 3162395)) (node (node (lf 2214846487) (lf 1117024661869035584) (lf 2214846487) (lf 2214846487)) (node (lf 140200551866543) (lf 7969759128750899150860) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862863) (lf 891813893100847152) (lf 140202833862863) (lf 140202833862863)) (lf 3457387))) (node (node (node (lf 9731907717) (lf 16644735111) (lf 9731907717) (lf 9731907717)) (node (lf 11745419427) (lf 87970325725196) (lf 11745419427) (lf 11745419427)) (node (lf 44535120437257) (lf 8781541973183208931348) (lf 44535120437257) (lf 44535120437257)) (lf 131407411962027)) (node (node (lf 11879456905) (lf 7379562406379015110684) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 6125039683181291503624) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 7305631313796454940698) (lf 14966972615) (lf 14966972615)) (lf 210015244632126)) (node (node (lf 88520954929301) (lf 1026922981836144694) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416639157) (lf 8781587002582412951560) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568620961942) (lf 7969786163542802956324) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3162411)) (node (node (lf 12819095703) (lf 1080989268317175880) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389089) (lf 7969930265536739541004) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457315872) (lf 999903583229689918) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 1008889888475185176) (lf 1597573) (lf 1597573)) (node (lf 123708011454621) (lf 1144050658485190732) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235375299) (lf 6493974571253223391252) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 7674728344649111994430) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552868493) (lf 7379472332187444281368) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515657) (lf 130854635290686) (lf 1515657) (lf 1515657)) (node (lf 113813212455107) (lf 7674584207470803320854) (lf 113813212455107) (lf 113813212455107)) (lf 140203907735759)) (node (node (lf 10182728842672787832836) (lf 1144050655263965212) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 132504104607917) (lf 828753600028393480) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353741) (lf 7305649331493499338784) (lf 132506252353741) (lf 132506252353741)) (lf 3383707)) (node (node (lf 85231410240267290920763402) (lf 1026926280639512634) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 172627486793770) (lf 7969669056758351577100) (lf 172627486793770) (lf 172627486793770)) (node (lf 52232909840411) (lf 1071957877524906022) (lf 52232909840411) (lf 52232909840411)) (lf 3522881))) (node (node (node (lf 1409392645) (lf 1008906381149601846) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 1144042962440667242) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167502018) (lf 7674593213570546450452) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781959) (lf 8191327254005001420868) (lf 16577781959) (lf 16577781959))) (node (node (lf 1433745) (lf 954873082366459928) (lf 1433745) (lf 1433745)) (node (lf 8633913991695816810634) (lf 5534689829625983565832) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388872717) (lf 891813891356016662) (lf 44535388872717) (lf 44535388872717)) (lf 202317723467824)) (node (node (lf 7822230220957885309074) (lf 1026940573351362604) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101716973740181) (lf 7674638242969750470664) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728659) (lf 7969786161343779700768) (lf 1728659) (lf 1728659)) (lf 3326223)) (node (node (lf 1279039888305635348) (lf 1117004870659440704) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 96111964126363120197550110) (lf 7453205258689818394636) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1745101) (lf 936849888971980842) (lf 1745101) (lf 1745101)) (lf 3359067))) (node (node (node (lf 73735) (lf 116561655423048) (lf 73735) (lf 73735)) (node (lf 12148056197) (lf 139654621593726) (lf 12148056197) (lf 12148056197)) (node (lf 13893165251) (lf 7305766418486741418004) (lf 13893165251) (lf 13893165251)) (lf 2040037)) (node (node (lf 5435957261) (lf 1117024659184680984) (lf 5435957261) (lf 5435957261)) (node (lf 96768634421388) (lf 7231799291609604079624) (lf 96768634421388) (lf 96768634421388)) (node (lf 6375989323) (lf 7969885235038023893014) (lf 6375989323) (lf 6375989323)) (lf 17114783975)) (node (node (lf 1253401) (lf 125358956773466) (lf 1253401) (lf 1253401)) (node (lf 105015642841255) (lf 7453367386077380771848) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577667271) (lf 8191237162221244547104) (lf 16577667271) (lf 16577667271)) (lf 3293467)) (node (node (lf 4228112411) (lf 1026932878648901704) (lf 4228112411) (lf 4228112411)) (node (lf 7084410014100092207262) (lf 7969786150348663422988) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14967070879) (lf 7305766433879904206896) (lf 14967070879) (lf 14967070879)) (lf 3309935))) (node (node (node (lf 7379382255801213173892) (lf 125359359058016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503581351) (lf 104463537258516) (lf 15503581351) (lf 15503581351)) (node (lf 12101460473106039078920) (lf 8191291198819703324692) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 130857656139946)) (node (node (lf 14027202705) (lf 8043681221830785957916) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 7010483398720960593928) (lf 16040583343) (lf 16040583343)) (node (lf 53331750412361) (lf 828755800259641370) (lf 53331750412361) (lf 53331750412361)) (lf 140204243271902)) (node (node (lf 101715631349911) (lf 1026926280371077174) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115288719513) (lf 6124985642184786214924) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272277) (lf 1071957877390688292) (lf 15101272277) (lf 15101272277)) (lf 3178801)) (node (node (lf 1318945) (lf 8855473093253559795784) (lf 1318945) (lf 1318945)) (node (lf 106115624272048) (lf 6493929535256949604372) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101321433) (lf 936856486981271620) (lf 15101321433) (lf 15101321433)) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p28278 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11520a7c061029d052e030814a829b01840a6414980c2052224dc0870935025e04080968f971fc43e847b18fe21ec23c3c7f10f0d1d563f887548ec71fdc3b1470f8fde1c3a3b5c7ef0ed51d163f787448e6b1fcc39a47098fe61c223d0c7f30fb51e7e3d0879e8f8f1f343e547c58fd21f5a3cac7950f8d1ef63ca87bc8f471f143ef476d8f8a1db23b3c7dd0ecd1c363fa870c8ed31fd43d147158fea1da200ac71500291c3e38780148e1b1c3400a47098e120052768c0e100be3b42797c2f70d2e0f241614ec180c63b02121c6db04853a860468ea08a6702342994e9f811a3a7a256c08f095902be04480ae8157022405544af811e12ba259c08f09650a0e03582828587023416142bb811a0aea15ec08d05790afe04682be9caf023472b42c1811a0b02232c06d08c90576034815c80ff019c03f40a9811202a2053c089014d02b604480ac9ca7022c72941ad811606b20d5c08b035506c604581b09e1b05ec7864e4d80d639323bbc77705513c2e03481eb02fe0572768cf0b00e105de0f5806902ee3b42796c62100651fee07187fa9e57183c2984f2983de18141154f27846a0b341254f258a7616ba3c9c7c50f2533066cc835119811ede3ca87b68eaf1cb43f987569e47040c0b08148888f00bc2234f2183d6035272cc45d0ae91cee0468e5884eb018c13a40b78e7602da78fc0ff09d60352478c0ff09da035238bc717013123a647483bb11e13c7618980d49e3718142ba4f198f4a1c823f6c7ed0f421e7c1fa4e8980be3a22760c2e91d811ece3fa87b28963023c2584f1781f608aa78ac36507d112d604784b49e27077c0418f129d9f0d447674f13820e0d443884f11806e02623bdc7250ef53a261858e891d811cfe39f80b69d8b017c0b3814a8e6b1cd405b47759d8a09d2399c7330ee93c3e02f8f0e8f071c943c1407580be01d2787c03b00e13ba60b380e105c63b3e02f8ee90f8a1dd4139800f000a3b3a774c05f0e521d44774475b9dc21d6a3bec7c50ef93c3608483588f5f1e543d747178e2e02da39bc737016d3c2e77b820a9e130bc41f242a7810a0a9a3c5c7f70f153bd677087648e671f1439942d5811203c416a8ef48e171c2c3de4eaf8af206042b747c18fee1f023c4ceaf0f111cf639e80b69d0f0a5c16f47778eee3a1c1824f0787de1c7e38f87889e0b0a141b54f0383e60fa2780c29507fd3b6e20280ef1db53bfe27780d49dfb13ec2f4471381da1c4a75cc0bd01863ae21acc06903ee0d640ae4efb8fe61dda3b9c7ef0ee53bde3b287258fde1c923fdc0631ded1c4603087108e9b1fec3c4473981a20fa2388c0b70e721c443a6814e9df30a5c16c41858092061277bc03900e11cbe3fa872e8eff1dfc1834ef580a2029a779c7710ef31fd43bc4ef1843e1012776c0631dd91dbe0ea81b9016e025c38bc7350fe61cb2389c089008e029a385c0b70e2e1cfa003c76f0eea1c2c38987210f5a001a777c739016d001e00380728f531fbc3d44eed846e09d2775c40d08a93ba6038800302913b9e04a83051dcb1cbc3fa87809dc7023c27480d49dbf3b7c05b4edd9dba02da770c7ef0e993b7e3a687ef0e713b7639d874f02911e163898784800f001c2294edb8112072c75c47498fe61d2276ac0611da93b66030803b01c2059c0388ebd816e3af4390475d8fba1d72765cecb0edd3b5e3f9876e8eb31fd43ac47a58fe61e920d7c08b035d3b560838ed3816e1ce4388874d02953b46084815c9d9f05240388ecd8e923b2e3f987208e871fd43a14ec3811a3b0a764c7130ee93b1e3fe87d38fee1f4a762c775016e1c4c39e4ec385ee0afa0d9c08b03653b0611b8272836704440d94ebf860a1dfe05b877f1d7b1fcc39a4ebb852a101275cc04f014d3ade05e87e7817e0fa238dc71b0fcd3ad61308e8e87c7022c0d943e187c6033c1f042438b061bba120c24104861b5a759c15506dd06fe0ce81be9d6303f4117479d86560d1a3cbc23d00651c7e38f87968e3b1f2c38e879d07e13abe38f879707e13ab61968131068d3aae1c986ee8a4314843644ea98db21c02753c0fd08091efe3fd87be8e331c643c383529d4b0ebc1d8833905790c56193831501a93a8e016802f0c493a8612382f905793a7e17b82ba8a670bd415e45298a5203042994e9d803600bc2204e9b847608e41d94e99875e0ecc046823905ee0af274bc3c9075d3a4e2dc8e929d2b16ec749c22d045607b41ff4577882e15da748c08f09e2105c25a4e8f870e0d12746c10902753a2e31b86d69d131dbc743c7f30efd3a1606080d1045539ee73d85749d0701b43728464830b019c07a818500fd1d3e3ee874e9d03119473fc6370c7e1b5a73ec32d068939ee0f786e10bd139e606380cd006508f611d823d0dad39de376818f0b3539d627d80d49ce71b2c36885729ce306242cd4e6f82ee39b6084813c846702ec064822e845b08cc05e822c9cd71b643774e6989da14c2733c0cf045d399607d83289cc70bcc3594577811e13c425645718aee1b342b84e6189da14c405e85e89cbb023c2088e5c9cbf13b42f44e5d898613a42564e5b8a7a14fc36a834504af09ac12b80329cb30be415f4e57847e0aea72ac4990b45145e28b852301a91fe63fd87f89ca7045c0d645398a6e14e40194e5186061afa727c3b7073d393611f82f50505286628285091431) (q (ReplayFast.packedGroup 6 0xa941d186710f1f1f143c745678186009c0ae83b510b60c8c061802702ba33bc6078843077a224c37083b50e021c0c2b3904b17c2023c06380c5011a00a44438f5d1f724112825c02701860e440ae504990860ef44494cef872a112242dc3ff02fe100a422c2a519dd20ee42d8845077220ea42dc3b7077a216a823c2dd052a0b6a822c6af067a410e30986d6a08302340448c22a07f0224046831f05b533ce047808b0a7617742d74c23862e0b6a5f0c17b02ee10025dcc08901162f825d2c25905b92e16044808b0e332e145d24147828e1c625c2cb85184606ec5dc4ba5974a33ca81cc089011633c45d181bd18191c660ce83a10e321e320c0c027018605740c085c1207e3c2c81c503f804e030c0ae81810b82022404581d302f640e6224887883030224045817d0302074a607cc0f20712eb60de81b7175940ee34b86c8981f40ec4284ba5981e06f45d24b85836e06e45c2503d83762f0a81dc02701860e5c0ae5039804e030c0ae8851206f1b6c2c886ee909317244244be19a0a2f840dd8c54a06b2f840dc8d42848b091412386d6a0670214170873ca06313ec37e86b2a05f03fc297502d80c608d43844f81881e3e02815c4e1081a40a63178454a04f12bc2da84b4a04b021c26f873483cf0bac0f38eeea04703740738aa8849708d412550218712407e096834ca03b07cc1d481aaa03719ac15e501981f6405e0f680d4a02b03ec0f780d4a027380423b8e14a023316c23b8c568097012c03f500f88b200ca804c06920112e1e25d84b9170d40360b1816f1971402e32a8464a01301b42b8500789f21bfa621c2e305ce310a321c55908361bfc32184648c93192414150058376047a801c2f107bd400679987309ee7036401b8f710c0e14ac0da8f729fff0a5c58b4ffd811a0bdc06a4ffb8cfe3a427fcc115074e0f8c2ee83e09fef1c343914ff5807201c2769c0611da51dee3bd82a69fe708dc1534ff180b200ca7f7c61d0dce1b5a772cee5060d3f3e2788fce9fdb3024605855918093b7e0eb8edf02993fae1d48e9e9fd31b741bd86ee9fcf1f0c3e2868b0cdd3f962bf858708813f8e0e684009fc30bc41f44fdf8ff21bd27eec7c710013f6e18b84049fb304a41a34fd784b20d127eac13107120d1a0a2c10b035504fe0a2801b027d3f4e1bd836c9fa30bdc1f34fcf882e1192224c6db0ddd10fe21f801f08913f361c7834c9f9703cc0554fc980a6132c20884409f8f1b4c3154fc5865a0eca7e1c26706953f06196834a9f7f0e241a64fbd8dd215e27ddc5350aa13ee6130834c9f6f01f40cc4fb586560d227d9c6e902aa0db27d8c2b307653ebe30a867c9f5b1ba40aa85850ae53eae19184049f530bdc1f24fa78c32185c0194fa58d4203527d1c13706953e8617f86ae8ec309841a2474d8e9a1d827cfc31f0d913c0e11c82bc9d930c5c1ff47ad85ee0ea4781400b80c61eb43d48ec91dde002c13a4d0b810e138439a4ccd811203bc06a4c8d80a602a2642cc8503ba3332642cc8d190a07946854c8d83c6077c0f38c8c9ee303f47b84ccd83c2077c666445388a63c6403943bf85ca0fb41df4f9d8c3619f26f0cf9d1bd611e46f04f9d88da11cc6f24f9b8b6216ec0d6801b01513e6602380a89f2f1b8438045998b3218427cac1e306a205227c9c15d0aba06627c8c10b03d207040d54f2d8c463cb27c7c6430c8e1b5a7c6c6250dad106620d84190dad3e2e26881cf015133066608df29f1310542204f8789d611927c2c69f0dfd3b2e11a8f0f1d9609ca7c1c32b06893e0624084649eff01a40fb80d49efb1b842e987029ef70154084834302f604ea7bcc1f902b93dde35286fe9eeb1a5c3404f2180d23c827b9c4b7012d3dc6303822e9edf07ec1ef4f6d8dda166a1cec39d03be067a7b5c33307653da61e380d49ceb07ec73a4f67827a051408683449ecb1acc358861b0d053d8e34c80d49ec310542224f4d89f63d327afc36706c21b5a73ac2ff1ce93d7630a8682823b04743a287309def3bdc1064f4d8dfa3d327a7cf4f02393d6e25f80969eb316ec2204f5789d614aa7aac0f303a213440544f538062110a7a8c1b502393bd677a814a9e9f1d243a04f4d85fe1aca7a5c12504a600ca3adc14b0eb60682762cec50e813d0e7a183de9db30b1405545698ad21fda03aced900e93d2639280729e8f13e420784649e8b0f841ef86e11e870bfc37f4f418dc21bfa79fc1f71e7b04240ae4f3b83ba052a79cc6fd05fe0f9a79bc02d02260d1c1364f358c521112799c72500e13cc620784449e4701c4740c7210e921f5a3bbc2c905c2021474080050eed3c7e770814a9e2703f41154f118f3e0fc2775c5bb045d105620a84130dad3ba61ef83e105fe3b9e37085d30dfd3b663908ec58e92052a74ac7c70be93a4e09d85c10281010606e8041059a3a02744c0fd0a550dc6374837286d30da436783708eef0b843bb4e8181023b9a38bc0810e2d1dd603187748edf036c3b747f780da3a023fac2e31d11001e03280068fe7075c76c47f185d63c4a3f7c4df1dd51fa62e18e948fbf170474947dd83ae3c8a3edc06d1e3d1f5e0eb8ec48fa3075c77447cd81023c42039c05f00e501c602f8070833f020c0cf427380c609ca04cc08101310aa604282a88343020c0d0445380ca114a04ac08101291276043849c88a30194228445580ca) (ReplayFast.packedGroup 6 0x426c3748edf07220f9c71347a380da126c0338a708937142424d839311191d6e0c5854d0b351a4e0c78230893711a423884ff0a06142c2848393019a03240338021213a2d145b2849b0b6617a43498aed0b8206b2349c6f100ce01a456f806b1646017404181dd0fe22d4c37e8b6705da18bc5ed449b80ce11a4034847115be11bc5b184670b3639dc0af818b0ab62c0442f81d70206052c3a587511dc21ecc3d187650d2616743ad8aed0b5a2d7c206849a8d27019c0348adf03ae01ac59180cd019200842f486f11daa2bb40d683e3036a41e41058edf07d62d4c79c8b6705da18bc3494ed581061fc476a8b5305da1bf45b350a7819200842e181aca14b1b542bc509d804a005c233909d21471974222509d88de15245bc909d21431b8484d509d819a0324848c5b30bd13b7e02e835105d6201c76f4ac1954e2b0c55281b915812a9e5538aa903762b9a553c1bd036e2a9a08ec11d012d202e0338081010e202c55984cb1691348e76985851009114e17682e316a21b0c59b40138f4a2d1a002c013000a114a566c31f0809224e23b8cce90eb019c5a2487188ee058c65e485f80da217c238847718c5217e036806710ab2b3c2348acc902f01a4033909087270e4c2c188710cce218c42f85090cc621d23d2c47108ee37ea228c7210f4a11421c9c8931a46218c40b8449072621525bcc06d00ce2de42388e4690ab032405d82310cce01b40338025002e198c32f8855213e2db42348b63213a111284fc06d00d211c466f81671ac5215640f85091049205e33388931a46032405d806900ce008400b881708920e4c1c7823110aa325c58481630db630ac84d814084e33c3c39082710e69348e44986670db6348a84ec6db21353d6e036806b00ce11bc23d8b2490c73d6c1cb8862a1331e0c1835097819201b40348ce51c860d443178e2b1e72392a431c6db10c6425c7ad80cd019202ec036806b00d2019c118866705360a5c32a86630a62348c5b98ce51b5e390c6c48d691bde059c42a82e3100a208c22787f29a47348c84d90989a47426c40d4b1999422c640b38d22a13701b403485350ae94266438857d10bd425e1c98f5aa12b2d340b48adca123423c8488acb00d2019c849c16115b94246034908f00ce2bf2847d08f02ce05b4600508f9842058c647508d95c60584569508b819a02ec2da852aa113058c661508782ce35323f4c0bb019a14c429586c70fd13f7e0b1816718593a567ef87c890033a54400508587de420e3cf880290c71bb47ad485590c6205c1048854a103040c769507f82ce05b4603507d8b82170c220507b8792100a83cc06b00d20f5483bc33306e53d6e3338f5aa0eb01b4034806720e732fc5a381671a8d417613390459f8e0d127adc663019a02ec2988a98877f033405d904483b307641df4ecd8dd210623abcecd0299002e171800a800f001c13a41e181be07840dd859f1eb61d5c82e5071846a0bb413a4f498b8204ea3ddcf490f7541be02380ed00fd41b600f8025005600c429c8550a0d739e4232506989f21192833c61b0d093c5617d8f14a0cb1bf435a50638996418620884aca0bf03ec1fc822f045218140ca505d820a06ec0d0505b8dc61c0282cc2e701ba3bba3dac49d0d221e8c3da5057810a020c59a83a915e11cf603081e50e79415607781c3014d414e29e841f0dad1d6e0ee8107036e05843ad47c589ea19d420f84ae8f871f143e143a3833a0e8a34ec69d20a31b7c37f504f8a6a412e37486d687071b741c186eea0731b8c1e787029fcf07b47fe4d8f9fce363a6e3c6e90add367e19881270695363e2e485a0888f006c2234d8d87760fc2439c053015d21be7018b5108da3832435cd8d1b3219b46cf4847908e20ba427c089011a099c16e48478112023418b825905ad20ce12c834c8b2f165c377482f905e214441781811b1e198c419884f1096031c05c8667108e14c42848089011a2fa46df82c90596376414a8d7c905f06044178d73105e16f40c08835106216ec044808b10da024c2d8886f10f920be417818110d616fc2d9887d106a21cc2e0883090e721b4044808b012621be0ce8ba290d720bc43c4861859a2f42417c181048621cc0c0904b105e090c2e180c7017214ac430886b0a062a62417c181048620bc0c080c30172009c00c8dc7206e08ac09e9039033a21ba826c5050d75412e2c68448a09341245ce84b9172d412625d84bd19a541163608530a06b19541414dc78302031406180b919e640dc2db83e9045610026c7c1811ae716242244cef844a1012658c7f90ded30362c785729707308460681b9170506061c98180981f1b9472c4bdb8d261e8c39e4bc985960b1c5ed4bb997920b246b94a7b854a12646e38cb106a2363a42dc089011a0b6a2b3c089011a0b720c0c3871071051e061802702ba29ec1c88c0f0ace0604061802702ba29ec81b88311086031442d83e919e6051c43e485b804e030c0ae885b206e20c4044808b177234140bb903490b70e5442d883094f7159c0c080270186057406283df14f6216c1cb8830950b18d436b4a7ba06e29ec4184a7f833a341253dc089011629ec5428879107206ec0988a7e90b705fc0bd8b848acf303c01380c302ba159c42d8be18b22224e1cb844890b7210c1db88588acf0ed46078027018605742b3855d0b22158c38190488747))) (q (q (ReplayFast.packedGroup 6 0x305c0dc880e8f57019c536401180ce01ac56382e3001b0a6c564400980d2019c55f81d7019a02ec298806b158e01b4567805d0d8e0efc5648ad71886039c272862f0012115400680111da500263d587a90e9e3bbc004814a97ef16fc2cd40418bd60102539d0a12121224636886cb0ae922260108017029b170c09e40418082053441bc39310ee119c06680bb0b7e14aa0a6c23302991c9614d8b3e829b019c539404188ce0e4c392814d0082062c400c54b0b35010641b8473029a1c9411984670726033405d806b100240242988daf052e362401d8235053637bc07182e30082209c0388ecb07220e0439090971dae09d2020c06b1b5e0b8c0348ce5019202ec0af81671ad208ac11881b503960fac0208bf6900320dc239846d0466119c1c98025002e194c4448c471896197422290a11122200437a4c4b9c760efc7204c4788e611b423380cd017601ac3178daf1a3e369a41bc14d0726311c2be8877104e04c441b4c478e4a05341c980c9017601b46238d63030e344a623c06d00d2337c0b38827071a20da61dc6530a612a06372909a829b05340368a8097b7131c5c4414d8e4a08cc233846d08e61dfc6338c7d0a9205323e8c29718691ed60358c3f05c6038c11a8069180e03243498c2920fe075c3e88f0f1d9e0d3c3908c611dae3ce413a862f19011a4e06480bb0d250536239846708da1dfc63e8c6700d630fc0348c070726008c2cd8e77178e057c6148c3501c2075c01d8f0f046a1c8439187490e2a0a6c0a687d7049a314c1a88107058a0b1c6308c151fd6312a3bfc0cd017614ac29886c7077e13346368c4d01c61dfc2628c648eff01ac61d862f05da13940348c03019a02ec29584b70a621adc06580c900ba00840118087081a1ed4335866d188e0af4162877f211607742e181ad18211c961198467019a02ec036872518b63164295846d099a315a392c2330e4a35440c48bda9aa308cc23380cd017601b46a88e091c2a11b429584cd1c013546036823308ce033405d847308f2381c6fd8d1f899a14aa5edc467072601b42cd854d0fd22ea2392c467072601a4392815f0afa41d42368bdb0b36153465e8cf782ce35125edccc502ce352a392c39300d2019c3928197104d1c961c98725104d2ef625b806d00d601a402e846d007a365c65f8d471bae0bb407081d700e21c8439187291a161cbc3c28e050616131c103809717c92ea67038a7188da37fa392c23308ce01ac2c28a7108da1c946cd8d491bfe03845e38ba91af91c962368467019a02ec2958bbd0e492f1e01280171e691c9623380cd017614c42368025002e428c06680bb0a6201ac034805d1b2a32f46a283bf0d8e03840eb8e031baa01c427282ed0c5e1c94777800b8016003422a4bbd806e00ec5de84d117c52ef60128017088a133c3148bc694e3033405d806d00d2381c65f8d470a5603842858d07020e1f5c3a7872700e200dc01e8be5099e37ea285c0cd017614ac84590a68467119c1c9806d00d6019c01280170a16126c1198b471b2e11ec3d28e0914e231642a6859b088a057c3148d79175300ec5ed4a71846601b424d8067168e382c0348cbf00d6365c281850b0a12032408d8163020629c439087230e521d2439787430f0a3e546f88ba917ca2ef467b819120be070c79d8d0699ef126c033806d04662d1c0348cbf02c62d9a5dec06900da32fc0818067168e00e40b1806b1b2e02ec00b8dd705c60c1c1628f51014d2ea6033806d168e00e408d80c900d2008c04b87cd036a06f40dd82c51a8e341c7f5905f1b760b246eb4a7180ce01b45a3803900d232fc0b18070823b06f408e47a38f4633dc0dd8bbc8f4706f40db8ba88eb7197422142338f4611dc23d849b08ce0e4c03680690466057c5388d1f213e1d6c6678d2b82ce356a68fc0c90176344e0e6822a989338743f88d0c94e308cc0af87a308f6126c233839300da01a46898c491a3e058c5388cde9a3f126c3d1823300d211ec6898c4902be119c1c9806d18e629c6538859a9a2705b40b38fec989301b40348c9302c6309a538c0c90176170411542338f4611dc23d849b09fe140c285846700da01a4012801714e22d9c5bc8233088a31225bcc0cd00da01a403385850a6a2de40c985b31cf508ce119847708f601b40348c499c6e217c667818f0072040c7918d5a846711ec036806b00d218a4119818f1892329c6958c3d0072040c7914c5f8b6a429a624c6290c4e01b4034800f1fda327401c8bdb846a3c3c3918715049d003e0368bdb18920b1462f806d0e421c8c3a487150296000c0078103049a30ca624c06d18921c8462fcf0f1fea30ca624c06d00ba008c3a4814b029a0024081810706a21cd46098c5f05d23fac6244bdb831e03240368021004602cc0f181dd03ae354468f8cf71aca156c2a98ecb0dae0d3c1d38ff907120cf2119c06d00d601a4033801719be36b463981931b0a00e408182351e1e1c8439187490e5e1c540a58f95049a077471382c51a260fdc82a823317ea06d404b4b678726209a538c7a308ee11ec24d84ff0a16119c1c9882700da009400b818b030e38dc6b18b6714e211125b3c06900da337c0eb806b1b5a008c3148d8500763c3c11a87210e461d2438a87d7029a0934004810706a20b143f98d131c4e0ba47f58dce94e301b40358dad00d2337c06580c92142) (ReplayFast.packedGroup 6 0x1436035805d171a2dfc5c084c30c1e2e2c5be808702ce000a138c4e3096e1ea40f2829b00d6017404080d90a1a130c30782970e2e30e460f8c310fa2059c78782710ead1c5e06c8037010201ac02e871702ce000c0388c2f0e460b3439780988e2f01ac02e8c1d0e2e306a3e8c05d183e314461881670fde3c64787450d8a1a314a3d4c4b700d2301c267860f16f62fe40ed87a905362ffa3d4c06900ce2afc06c803700d62ff402e8717052e2fea008c00d001e00ec233842300221dfc541450d81b200dc0358c3f00ba1c5c3e8401180ce138c0348ad3157e2b3c26184cf03ca2b4455280cd017614c4033806b158e01741df86c715ae2b2481587a920b10036007803b09c621ec620846700ce11c440c8439001a17ac2f88e77158500360338acf0c522b140088069157e079425b805d0a1a1c2c075800c8e171c2c288450d8a1a1dd2567c081010e2a942658ad08eeb019c0358ac7046a00440348abf03ca017439f87950b9a1dd437886b7019a032c033862d0d1a1acc56b48199882009400b84670a92111201dc87b08ce3104007806d186a2de4638803b0bd617c461387738a9239da01dc06d00ce2b3c62786ed00d230140f284db01ca01ac61e846700ba009400b881918f63bbc39f876b0ee61ef401d8443096e144435b86690c5a0a5c13a8235186500ee3148c33007608d4127481980da019c5678c4f09b601a46028467004a005c63e8c2702ce16d422188190c5220343f98c3298fb16740368067159e313c0348c0503ca136c072805d18fa172e39f87950b9531f605d806d002e02040438083171231bc60981c3099602a2627c06b00da30f4171829b189d31ee066806d0102021c5c4906318dd2de643d8c4108ce009400b8b7898eb1a343184c7380da01a436886cb0af131b63468c6b87761bda61acc410c12119c06680bb1a3d21ee2338c41001e01b401280170a9211042dd84cd0b6a13248538c6d18d631647038e051a0e30d42cf818910f617c46a34c6d80ce009400b8549088216d485384c9099a16ec5a58acb16922bac61a859f031221ec2f88afc98d7119c01280171882152422085c3099a003c2e3806d00d200842388c5b02862f1c1a28c698daa31863678578989b312c5a384791bf5312e239846b168931060078c3b8b8e4022001c0e305c61cd47698721000601c258dc06d187617fe2ff8473110311c470a45ff9c12010623d8e06801f119c007888100822c6c2ff847108da11cc6208e3f0c0238ea2ffc00f1102010458d846700da17fc625847908f6310471a4c4b80da119c7218477188238da3adc75b0a5917fe58d8881001e010430085fe8f9b0b3480087cc988f0a8c72745ff88ce01b4723847908f638e42ff8e449887078c7674b1b80822204007846700da019c58d8c4316da2dac23a8c4116b9310e033846718862dcc2348c4116c5310e033846708de11ac6208b60986b009400b8c349883009400b854f1eb130ee0368067168e2d342378b4a986f02ec23380cd185b14b401280170eb51c5e1718235059a1c5c04c844f0e621dcc13a4b1b91020104536c60120110b86035806705c60b8458d45ff804a005c266854f088101064408609008105062a6888880830104007846700ce009400b81410bfe2dd45a78469031630dc5b245ff8bfe22020a6cb71097a2aea0a0c04100ce01b444085ff16dd0106440800f008205342bf846d08ee108c304806d00d2008400b8ba91c8a33740c58605028204f46b08343036a03840b381d714da360a0a6c881001e01042ff814c983335242388d469817356c2388d5c829b119c0128017029a302c2388c19185a30de2a68c3591121102616c18b0312353260cce3d0c1e357a605c06d004a005c71c8e0b16f31534220818b111105360a6806d00d2008400b80e116f238e47058ce10a9a062c0eb8141027a0d0c0da8a6d1b0d2de60a6846708e2182407080690042005c71e8e1719ce15340c581d7178e04f46c581b514db3bdc787414d88ce0094010801702be29b42a6814d088129b6036806914da11c471c8ccf0c0a34aa536ca6d1c7a334c30281671ab929b6301860f19ae059c6af4881808221fe1c98882907f033405d8c3a904b1ba483b47b580da01ac6d68f5b1b551eae6c2847b1b05003e41287ab00da019c56787b518e2316423d8c730dda217c233800f0a92166a007c0410f5601b40338acf0f6a31c462c847b104a2de40af806d00ce2b3c23d8c7301ca217c0348c0500d630f42338025002e2f1c2228627001e140432e8880904b1eac0368067159e1ed4638847b18e617fc63a481980da019c567847b18e6217c2338025002e110422185931032141432e88248f6b01b43d58c750c02010423380cd017614c432e887e8f571eac23684710082119c536877f18fe11cc23880c9017601ac0348c0718b630fc63e87b5103e059c614823107ee0df46308351107d1ed63e8839105361ed46294a6d88ce1eac236847308e201ac034805d004a005c2dc8a6d190631fc6208c0b18d6162c3078fe5178e30b47ef84c3186e038478788050b6231ec01d82350e46429c2068c19020e1c32536c5b900d2009400b85cf14da301c6338c7d178e11043028c35214e30a460a80e120fe041c7408f0e94db019c0348025002e180c3038c69181230ac0c9844102ce133c8538b8f03a6)) (q (ReplayFast.packedGroup 6 0x14ac2d285bf0b8616d40d687a31059169606680bb08ce13fe268852a88170bb41748dd0823b02c4001816d01c200e408e8f330ec904762f580b1000605b4070820d019206d4010806d000604743d185b1035904760da80bb002e16ec05440b180da019c0018b4701622db408e8b03081613fc3048b6a89ff17ac033806d00d22b840eb810302c2052c7708765019202ec074820d036a06f40db8ab71f362bba205c06700da01a45708003168e047458181d7020605840a58ee10eca1d443c2874b08ce102c5b580e90a3e08340da81bd09fe2ada28fc5f1046513fe074806700da01a457081d7020605840a587510f0a1d3c0358b250176017400b80a7058a13fc599851f05a214242808b3d101a0b8c05b44ff81d2019c036806915c2075c081816102963b843b2874b0ef201ac59280c90042021417482371da60a9c27f839b041a06ac0db8aee8817019c0368b03019a02ec29585310d6e170c205803f008a2adc2678b5c881712dc397806700da01a4570810300d62c9402e814f156e133c5ae84c70a3e2da4599840b03c1147e05d8017014e0b14035806d00ce2c941688b3d05c6039c183414f837a053a273c0bb002e0b4c05341e1810a08dc386414f81b6025a08ec06d00ce02c45b6806915c2040c23380cd017604740f0814f16d60f062e1852a829f1a4c1f5806700da01a457083f716aa078c0358b2507f62cf41718351029e1d443c983c10de2047407584e70e221fc40408aef03862ada273c06700da033406484db09ae2dbc5b485a50bd10786036806701622db40348ae1020616f408ec18f00d601b40338b2500d22b8406480bb00423ca4114822b16de0fec1fb860f03ca2cf45aa8b6b05c603ac1a884db0fe21c445778807104a06aa058c06700da01a4570816503c202c455b80bb002e0474054806d00ce13442698b6b08ea2d7208ec06700da01a4570816501622adc2bd811b039e064c2e0881a8163019c036806915c2040c0588aef03ba3b1408e40b1807e019c036806915c2040c0358b25019200840d683e3036a047c3a087450e921cc47ca814b16aa02c41d480950fde2cca0f0c57b00da01a42d985710b9e062e1c98876823b00fc802400f804a005c2dc8f58801b01140f0400981b60472001cc410006062c273800d08ce033405d852b00ce1bb43d48775158600240af8bf6801b03340c580bb08ce139c2988003001a003c036806b00d2019c02e801715962d1c58f8add168a138c0f28409077e1b1c4378b370c5e11543d7873f1eaa2aca273c003001a01b403384e7168e2d142348b4a89cf003400184e71882119c28f485f80da019c41fcb01160e11a4581481f88d22ca240ccabb08d22ad2400cb3b08d22cfa39fc08105c6037439f418b80060034620806d00ce062c5a38b4508d218245a54795a03a2baa2e6c06700da2d1c27180cd01961ebc3ca84550b9a18b431786f104e22d420c5c003001a062c62047ef85920b2c59e82911629062e01080170c1216e42de84e7031604f23e8c06900ce2b7c3b7c46915c5139e033885f15a509c636086b280073104233806d00d6000c1388d970a3e30f2138cc410ede18243b780031882119c13884e700da1ea43ba8c268f53033405d852b0192063c3bfc5c30455139e0018c4108ce01b462c8d4703121fa2138c0cd0ede02ec23385310d6e14ac138803d00063104007806d00ba07fc07081db0efe41d41df86c700e238345de872109ce0bb440687348eff076c07080cd017614ac036806900ba1dd46028167189e0efc63b84e700e21c84812873518de02045ed477583161dfa3b7c27108ee000c620846700da381c638851f83161bb428f471782ce151677b80708a3f008400b854b027a16f42cd450d859a0262138c003001a3104007806d1bf6318c138850d0a3e182c6ad451f80da37ec631818b00d2333c0b385888a1b01b471a84db01ca062c0348ccf0a1a302c2f88167103d1436036806b1b4601a466780c9017608c411583f703823122138c06d001a000c6fd8c4118c6062c233877f001a000c0368069199e31043078d5b02ce37ec631818b0dda209a001c0030b761c5a005c2e30edd000e001815f08e211b40068c4108ce1ea40af846700da01a45d48cbd0fd233da001c71708e211b400784e3001a310423380cd017601b4035806700ba1dd40f28271175236542868531077e1b1c4378dd50c5e038c00580028a1b162c2c4427188ce3104006846d08e209c40c5858b0a8909c62338c41001a11b423887170a1a1ea428f82708f5315143bfc6ed100115163bf8c668a1b119c620800d08da11c406680bb0b1214c4633800d001e31042e38c730a8a14322c4c589104d151603680690dca15e42a287d08eeb033405d8069197a334c601818b0eea1ea429847d18316206a3d4c57f11111dd60c5806900d6329428f86c119b218bc41f88228eaf183c6a2471788e211b40068c4108ce0504550450d8dda119c33482970c5509c6238846d001a2a820a0c0cd01761824295400d802e119c012800d188200ee2a48440801b21ec620800d03160502008c06b00ce2ca40748af6801b003c01d8c4110f6003400885eb09c6119c03386ed04e22b4c56784cf0a3e183c5528ac301b622343ba85b9178e2b12138cc4110f6003c01d800d00221ea40f284e3053609c428684cf1505) (ReplayFast.packedGroup 6 0x183c68f423384da0a82100ce1b1c2619b46e1419f80ce000c08d846700d2067a05ac7210e921c8c001803900de11cc08d846700d601a4033805d0322201411982011a9633146ce824b0fba075c0818e1109ba103405a4233800601a4390874900de11c46a48cc303ae040c0a540b5816a1c32100c0670006046c034819100de11c43048863104d077e0f2814a816b09bc39a40b18e421d24037847108da11cc00180691c0237fc65e81030162183c3eb8d44816301bc236806b1b2a11c46ff87290f0a1c843d08ed708ce033406580bb00da019c0118531077e1adc363886f1baa139431782e7060e3bb434882c5203636e2037c00308ce033405d806d00d601a405880b500de365c65f816303be08043d28e070c1e14ac29883bf0d6e1b1c7068dd705ce038c3fd87290f0a0c2c1f581da840302d40ef860b016201bc0368467000600e405a8069197e058c0ef82011c0e0394081806b1b2e019c02e80230466382c0f284db09c214046eb82e30ff61c8439a80850102020c6dd8be51a0e0a841698fea8a0301bc058800300d201b465f81630206119c01c80b503be080470380e50466382c0f284db09c2032405d83f9045e06d40a580b100de01b4001803900d232fc0b181031e9d1386034806d197e01ac6cb805d06d237c41758351100e3b72119c06f00da119c0588003007202d40348cbf02c6077c1008e070b8e0e4c1198882840301a40368cbf019a032405d805d0c1e04742958531077e2f9426186b70d8e383404080d91c0a01c46eb82e709c21c8439187290e6a1cbc3c281e50616382c1f58f7283bf02c4001806900da01bc05a80670236119c2ff819f832a14443f4406f816a02c40018467019a02ec0368069004a005c14d820100de067c8068deb08f637a43ad806d023a2f7406c8039096e077c391807083bf03640368069196a01ac6c9803900421cbc04b8099052e06d40dd8d751a060b2c2d28db51d9640741a88dde833f01bc10080b5000602c401c819f02c6040c0ef811d0f6a1fec391874309a60e7605d80171ea202a2125c025002e130c72e81e78b6611020efc19f02c600e4233806d03be1ed43fd87230e2a0a5c3d58f2717e611ec5fa41df819a02ec0128017099a1d6a0cfc0e3007201b4233806919be11ec0b78cdd00e21c8c394872f0f0a04745cc819f096e026416682971939067e034806d00d6329c17180cd0176009400b852d08861adc3148307059a327208ec0bb002e3e2a037c4670402000c05880b5053601b4034818f0a8a0a5c285816300de337465a8c9d0d26332c0ef8b99033e04740e181051911077e034806d00d6058c653818f007202ec02e8081059a077c0da8f29049633843b584db03cd077e16686070e621dac125411d80d201b40358ca705c6119c2a28cdd031e02ec02e8017033e070c08e8c890ebe1d7404181df0f0a02dc28084d7060e336c16284cb0155067e06480bb0c1608aa08ec06900da01ac65382e3019a032c02e8023036a070c644808303be0e740d0819f195e16741cd90630576336c16284d71d7e0fac08e469387ee0472303c2cd0129142e05a86ed031e209a100c0b100da000c05a850b04021bb40c7860702c6209a1fac30307e9181e036806911263372288c6072011142e14d850b07ee14422a2c0cd019202ec0c7860f07830f04115451180da119c06680c9017601ac034860d0a56170c2df822b1cee057c6f080e30a8a11e46678da30a2238722a2c0e300da01ac0348cdf1b5a389c288c2e31885142e23380cd01761834108c1db0a550806100847b08f238d2100ce3708ee390a0edc0c90176170c775411d8c161a4a05ac0b500da2a2a05ac003016200e4233806d00d601a4070816d023a08040ed850b016a075c65f8ca719ba32d423b847b0a3e1fec6678cdf0e461c9c39586ed0e2a1d9c3de82110a22220c2c988268a2301a4036806b194e009400b8bc70882327425b82350a220c0c126450b8162000c0b6806d00d601a42858dab19ba37a408187108a1702c4001816d01c200e428f854483b7080405880e1000600e403680690a16147c14d81db197d147e2f5851e8de3075c768450b823a02c4001806900da3374081816d060b038401c8f2284030474058800302da038406480bb00da01ac0348021002e06d40de81b7040236ac66e8bf31a22075c05381ab058a0e6c18282d505a2360c6e68f0f046a0ba43bd4305804203240d5839b00d201b466e806b1b5637a42d287fb1d9e1c847128efb203a3fcc6e64201800606f40da80b102da038403680bb00d601a402e801708ee142c3788cbf194e2e6466780a9014e132c162829b19b632d42d2808709ae1fec39087290e6a1e1410083048de300840da80c9000602c423b850b035606f403680bb00d6005c3788d97179e368c05480a70536132c6c98da9010e135c38b84e7075235ac6d082e50fe51c5e14d8ef88de3000c08181b5016211dc28581bd02da01b43788be505362f74388ce810ff51bc60648021035a02ec00b85b501511696036802105c60bac1748ddf203a36d2285c1b7036a05b4070806d017601ac034805d002e1e8c67e8d071912343405481d70996343c14d808709ae340c3fd82e31d79076e0eb8716823b04740eb806900da076c67081d519121804233850a823b000c23380cd019202ec0368021023a)))) (q (q (ReplayFast.packedGroup 6 0x3492059c001053602dc07480b10002063c0378003033e02cc06c80e3176902ce2338275098612dc0c7815f0206033405d80b30ff61c843a481df0422092c5e286b70c0614c213ac0cd0176009400b852b0b261102108c7fb0e461cbc01c8211013102ce01c8103176a02cc14b8d18849700e408187fb05c61c843948785060e08445df8297010e10348168bb08423040c3fd87210e923e54391872f007200840598097059206d40dd82971a36345c80e8cec833f02dc037846d000600e40588001031e057c0818bbb01660a5c68e40b78006057c05b40e980de000c0588001031e057c05b846d08e200e4081806d00d6302c69680e917820a5c0598d2081d303a414b8d2081d301ac696803900ba08d40cf84cb0536359c69e8087081a3fdc3fd40b3846a020406c8f0f0e421d2476b902d029611340598274816f040c18240b188ce02dc03780b108e211cc23680e9001e38ea074c0b7000602c40b1811b00d2019c07481930b72206a0edc1bd036e2eba074c511016f30ec037887f016211cc001816308e2040c000811b00d601a40338393104e064c0ff85fb0f9e1e7c05b8daf0722215c14d8def0ff61c843a48f9507e102de1c9846708e611b406680bb0a5601ac0ed84cd07ee0dfc6d38e2106a22102058c06f00ce02c4237846b016e2d84074818b88ce0334064806d00d2009400b8571031629cc22040e980de02c4235846f00ce02dc0748b60816f000c05880b70a2220da0c5c5bf031502de0b2811b08ce01b40348067032615c45b385b90b9e02dc0128017023a084485384408423046c0338aa703a6203a05bc11b1f76206a058c00300de046c0348067016202dc0c98211089e208c540881a842302c40338003023601a405b8193100a2c2400081d700d6019c595810305362d04171814981ce3b4a05bc46700ce01bc05b8b7308d22d8c007800100de02dc1258003020602c40338b7309b2052406480bb045e08441ce8ed30192019c0018001020602c403780b716e613640a480bb045e07740e28af2849701ac0338b2b05c6092a1cec06701d6092e14d8b40842302040418abd03862bca0a4c06b00ce2cac02e83fb07ee2d045ac82e301d60d440f18edd100a0dfc40340b780ce01ac595800108ce033405d85110a5605241fb8b59016e0d441bf85bf1079052623380cd0176144410840b180ce01bc001846702be058458480b116c611a45b9860d016f033406480bb078102c6033800302c22c240af8467019202ec012801701d241f411540018006019c00080b1016e058c0b28b4c816f02c4037806900ce2b742398cc48163000c08d8001102e019c037846700d202dc56e846d08e232f40589088816f000c0008163016e019c001811b0002205c0af806f08ce21d42348b4b0c1e1fa205bc467004a005c07480b7007503a6233800e816f0004001811b102e057c06480bb0efd02c606680bb04950006037800308ce01a403380b115ba040c05b8b1b169611a426c8b45029207942708b3708a60e7400080670162119c001806915ba040c05b8b1b169601bc2348b4509361d2c3a180e900d62c7c02e8501178e2c4c11a870d081a13245a4450180ce01a456e8103019202ec08f81b50b721614115439d80ce02c423380b716362d2c0378469168a009400b803a8003126c3a587430162019c03780b7169611a45a2800300d22b7408180810002202c55984b707391386033806915ba01ac58f8025002e0b8c0758ed31a46202c25b8440829303a4058806700de02dc5a581491635126e07480b100ce01bc05b8b4b1636000c0348add0206077c0a4cb4f0c0a126c43f40e98162019c05b8b4b00de1364001806915ba040c08d819115fa20140eb80e90a3e3c7c0a4445380860a54589414980ce01a456e81d700d62c7c02e80210eca3bbc10682eb05d206d40db8b430f2a2cba05bc06700d202c456e806b163e01bc001811b0a02312c5a28b4d081205243a9874f0f5e13840c88afd100a075c05b85eb0c0617345a740b780ce01a456e81d700de01ac58f8467019a02ec036805d0a620efc22986c710de2cdc27280e7016d13860378067168a10246258b4d00d62c7c233806d0c1e0efc43784e52051052603380b100de14046258b4d08ce033405d84e10c1e14ac03380b109a22acc262814889c3019c058800300d22b740818afd03ae052a0a4c06f00ce02c45a484dd010e12dc0018501168a01142048c4b169a01a456e810300d62c7c23380cd017601740a484e115fa183c29884530d8e317c59b8aeb01ba077439b4501899a30da270c08100d6019c58f80cb00ba008c3d9872f0e1a078424e8235165e19ac58982bd058a0b3c04c80dd166d052601f80810206075c0a780db0e621cb4770870f0e6a09bc0a442e783ae053c78f8730823b033405d84cf185902c605880e101c60364037847105ce37645ec811d1a690b9e05880e101b201bc236847308ce033405d82e70d8e14b429884e1099e1d5c70044e1976e183c5f542e781620364037847108ce01b458d8ba9016a2fa20cfc0bb002e02ac1ce82c50e8e1db412640b5804a005c269803a8163000c01c8071016202d40cf8b1b08ce009400b84c90075067e001806f08e201a4661810300d6366c58d87210072119c7078087081a40b46be8549178d02d605880b508ce033405d819f0497) (q (ReplayFast.packedGroup 6 0x1a04bc4fb03f61bf42f4406f83b640f467d406b80ba280c3448a0880bb1a3434589fc808703b47cc403b83ea0512012c61f0065008e31d9068802f19e48134015847e14ca008c4f30b5a17a2007c621094619f2005c6ab01a61ab2004c2b305b1000e11a8273049e1c543b84001819a02ec035806908ce000c03780010012002c0078473007211b42388cab19aa339408e829b173e32e406c80110a560efc25b8ceb0c5e0a5c650850d0e6641c2008c06900160024037800f08e611c46728c3b0c0233a2007c06900ce2b94237846b15c62b7c536818a801701a40338009000201bc233800f0016004456c85450ee60052008c467019a02ec01280170076119c2368471019202ec03485c3002232540c7822a802301a42a284cd1921002e0078009000201bc0018043007211b42388023012e12dc034806b00ba16d48538011099a13146528b97190e334414d808109ba002c65940118b7e12dc233806b00d200546548b9d191613245e38081029e04146718011193d025e0118467016a134400a402388ce05b40708471007201a406680bb00d6009400b852b002a32a422186290536327c65b82351e1e1c8c39787150046093476c8b9c807714ac01d80148087019c004806914dd008e0de8606801f1824233806f0012003c00ac0690fa211b42388cd2801302c400080150dda000c0b18009104d005600a80090162000c000802302c2010c30480150162000c000800900460584021860b10bd02160e180a88087119c06680c901761bb42cd85c10b7e08ac295885e8047002405880010006119c0118f6d019202ec0338021002e17042df85b30456203c0d680a9154d008e0048589016100560588001001215242338025002e11042dd8f6c80231cb4206902c801301bc0018001016202cc01180e70012136427e818f00d6019c00a801115ee2c9c28f808700860a6c58e404380ce01ac0c78af703ae057c081802102963b4c77082e505c21d94590820d036a06dc80e8ae8802b02c42c5806f0006000405880b30046039c004818f02be16142c880150a3e220a00ac467004a005c22084b709b2040c06680cb00ce01745828087081a2f1c14d8af515f6010c11a80eb05c6005476987af0f6e07940f1902b08aa12745858aff161a18b433590648013063c0af810300d6019c02e8085010200fc0048b7116522c1c26e840d03ae06f406d811f21021d043a4870904de1f72004c08508ce063c0af8275096e0a6c01f810300d6019c04b800915ed025e01f80910206119c03380e915f62c1481182e309ba10340a081e503ba078c5858ae715fe180c04b87a720560efc586409780ce0174010872f03c2025c57c81b52039050602e80e9007e0244040810300ce008476e81df06a21cbc0f08aff012e2be40da901d154d03a601f810305cd02160c7815f0206119c035806701d2047455c8aa9155a021c26e829b010a2ac2074c18f00ce2c1c392806716e21374043806b1652057c081808481cf008c0588467004a005c07385850881039e2648022810b0b8c04240b78b5a06b2042c1d70291008e00080b10166008c0c7800308ce033405d8067010a182429585c30b6a16fc8538aa71059021626884670281008e03780b3016e019c0748801016200040c7885f01ce075c0af8003020601740cf86b703b22d842048045041e008c77a81df0416078438681b5037a2cd411a881909ce2c5a011c067004602140418809166a2bc41bf86c908063cbc3d6420f81960324033802100460fac1f68b57041e0214043808320ae2cd45b88af105860f8c1ef83e50b5a1a5c1ad86fe841f019c5b080450812075c05b810300ba077c38682351ffd077e3a5814a83b301bc05980b700ce03a440082e3016200040c7885f01ce075c0af8003020602ec02e8021002e11a426c851f03b20fb45a98305041a06d40db8aed203a2cc404281bd0e16206425b80a883b3039c0eb81d8833f01bc059806701d220040588001031e217c07381d702be000c08181df033e147c0eccef5041d067e05b82e3031e217c07381d702be040c06480670042067c7ca83510ea23b843c9876503b2082c1cd81b5036e06ac578419f80ce2d840228409031e217c05b815f16ae0e440eb810300ce01744048ef50416092c0cf8b3503c21cda0efc067016603a40378801016200040c7885f07d60fb40ef84d9033e2d5a0efc067016603a40378801016200040c7885f07da077c40c80b705c6039c0eb815f0006032405d805d0042005c10884690a3e2d4c182820d036a06dc0538aed058a06ac80e839b166208dc153877d20650c160eb81031de908460c7885f07da02dc17180e703ae057c0338b5704224202125c067004206d40db901d15e108461f580cb0192019c82b838107bd077e03780b3016e019c074880105c602c4000818f10be039c0eb815f0006040c02e8081007e06f477a820d0416147c1f583ed16ae067c39a8741023d067e03380cb019213942718b7716ea40c479c86390c6a0d542a986d681d30a6c00040b780d6019c40f8b22816702c4000818f02be01bc001846708da03a405b80b3023a067c14d8d38833f01ac08e8d290206033405d87fb0e421d240ef8d5f0c0613fa059c0b701d201bc2368003007202c4000818f02be119c03580b31a522ecc14b827501b2345425b829b0f9a) (ReplayFast.packedGroup 6 0x22d61dc83f091270cac825488d98322bf2444c1510325095e12b8863111120b6373883d0dad2036406882c911304941a34883877225ca43fc40f20d521ee207886290ef2544152896c90eb1ba41df486f8d061a6c15d4869824a00ca431c32f066200ca41ec3351079217e06884648aaf158c2ab86d690af02fc06086b4908313bc295483d866e00ca41bc4ed0a5520b64d083bd130115f6467857d144d209e6cf834b065e00ca412c1370699208e374853f066e1b5a40fc6e91d65206e0aa8368903304a41a643ed9bea376c1f68d4a902f0edc45a480f933a0ef44be480d87760ee44bc480b82b63ef2404c10d021e1b5a403c0c101a208c2402c1ed07c9200611881d28ff7044c2ba47f58dda37fa299c5b70b860acc30a86830cfe13d429984ac8fe70f147b447f1852a0d123f7c5bd023d1fb66698adf08e2333a3f4c40f0fbb15d47bc856e8faf05dc2ba47d1817e02f41f347cd88421cca3e4cd6d1afe19b46bd47c3870e3eaa3e0c2f107cd1efe3ca83448f7b14f482984208f6f0a241b747b5871610023d9d0830ded1ebe1dd858918d5068e1ec81a3075d1cae1eb872b07591eae2bc845d0b3513fe3ba84fe862b0c5420247a98dca1b5c012c61d00491e9e1be8690823f170408f47a187aa1b8c00a479584a6097c019479387223eaa3a8c6e90ea1196e29e8fee823f196c08f8a2e8eff179437f40cd99621f8200ac333002a03323bbc30321091dce74a85f68ed740d4150475b8fda1afa3a0c3031ca2066c1f745139d5213ec12544dd8a26137232dc65b023e17044ad465b865a0e3c3b546598ae615d427b85e8823f16dc2e1811e8afb15f44f4419b8e361e6a08fc19b05ce196408f42b581a214aa0cdc11f0b820cb40cd81c90e81066e32d82b4823f1d6c08f832d0b821dcc513411f823e17043bb8a20823f047c0cd44c38ece17d20cdc5c10eee28f208fc32d1d6a0cb42e0811f0ee624f208fc77f065a17043c987771386233c5098303025212641a58e990336130c151811f076a0fbc3cc87c11ca91e4e3bf832d0b821dcc50985070cc2057c29489e90b3615f4551477f865a17043b98a408efb14f4288477b8a7a11642104779871a3f623bbc32d0ee51dd627984b08ee70e3c3b047718a7a1b5a3b6c4e909611dae1a2834703923a623b3c7c70fd51d96283850313cd1d7e3458c6a8ebb0ecc7e883ae8eb7197c17347578d161bd2396c3c90e590ad615a83b28ea70a8c338475187023aca3a7c6e10e510b9e2e0895c856b1c2400e8031056a1104173437182aa0dc238bc3c30e2d1d2e00e803108811d2624c84c28e8f10bc31547458e660eb23a1c4b109e613d4302474184c20d2a39fc6890ce11cde1d783b1011a1cca2f9c08b011a0ec22f7c5350a2117b62f68e2d0be6355a2f6c5ef0bda354a39acd551c5617c4718473386720cec019472d87620ebc04686cf0e5913fe74884b109fe15e22d1c5a30e511cc61e484008e5b0f2475283b10e570be4380472987921c0a393c3390c321b5a392c4991b1d1c5e37480cc8e2b0ccc1ea83ae8e230c0c35e44c98a6a13220e0c1c103591c3e0ae85788e1b081c2fb44c98b061322385c04f01e2029a00ac01507591c261d983af05ee0af2363c6e50dad17fe34785ff1d8e1bda173c2e705791ab61f383ac85cf186417346ab857a0eb2349c09317d91a4619183fe8ce71b9c1b74649819e08a2321c6e902aa15ca31ac3230d9118b637481551819181e372845d0add181636c86fe80a3014405746038dca410a2ffc68f0cdd17ee19983c3075d173e02880a88b9b0c0416c45ad81e602a22d2c65d12b50d6e274835a8b471b3c74b459387aa1b8c38144f1882e13c425745899e22200a2a2c25d05b114ce208827281b30364381451f875a07cc0d6451d85fe1b22065c0cb0ae1144637086d68a1b081c10188d0849f093c47c450b81a20f9a280c00110d113fe068815c89cf054c2b844e383e60f92270c02d07c5137628e80d4899b14f401944cb86360b7a264c6db0add12d627a82f90969130e33987c30b4512de36f864c896b0b0c01884b4893b0db424dc1f1022206b2233c0fd0a6111563e987e30d75114e18b826e8813102451d444f8cbe256a226c6db0dad10368088aca88131a3451943fb8d161a3c4ff43f78d161a3c51a43c180660cec1dfc53f0dad0e7629f81591f790e6e1d28702872b404c5a643938f7e1f221adc4f50d910c1e18e82de860b1a2451c42f5877226ca173c2390c550b9618b82de80bb01745024269887609a431542e185360b7a153c68d0ded09d602c82de84e70974315426f84ba0b7a127c205116d093603e8192847f08fc17a82c284971b64381423583d208ba108c25b05bd083e18c82de841b0be4358420b8abe190a0f1c1f91f25078612f8f4a83bf042479b401789ea005a0edcbc91771076606e877683af038c3fa41c385e24062008c1f5002102de0fa80b6833f0e542cb418f83ee3c520c5c2fd0c91053e1dd86f8829707ec79c414983de3dc20a0c3871f71047e19683ac823b0e5481b4103809e3d52075c6771d4103a617a8e5681cf194c3328464800b18bc00240db85f2035206cc6cf07590336199836a8197371c0bb40c9879e416a05dc58f0ae102d600d802f088a02ce2df844281630cb41d740ad81e602b2003c4f505f219e43574005800a))) (q (q (ReplayFast.packedGroup 6 0x123c79549d181f63c824dac4151fe1264607280728b5313d433c85a9096125fe78d85788c7318e454249778902008a499c0d50d3e3e1427686c8925f24bc5b184711c7524be234846d16e524ae1a2879d00aa04f2494c535176d248e18d8bce89cb13945c142f585ea273a45dc99113a20edc4da455f8abe25fc1de899e8abf0eec1dc89768aab157c2aa86d6915f22bc492892b077a24ca457c92312520edc49748179152205c45d48a9915222ba5cacd4b15fa05ac64748b7901a22da5c8cb9105960b1c5ca4b9197220b2464d4b8d82b62e2e3748572970f2e1c63347bb8f7631e425e8b8c8f7712fc25c8b8a89af03943dd84d68287013c0a144d78972135a5b4cb6905b9304e0d380b0981b0ecc0f983ac842f085c3084c098c1a3a22603c1f50b4e06ba454c8a911552b6607984d1106d271608a81aa935b03e456c48838776220a4c5c98b135a0edc4e24bd5840e06fa5d2c5350d8d2e8628385fc96f70a941818b7a909b0a944264b71811202345d2484d811e0224046808b01262f545d08499033a2132037c06f16e12ffe81f8a39023e1b4c5fb4b69803200a45b44b2d818a030c1f48b2c97fb16cc01380190b6e04f25fdc5c110f12da618d826c908f2c3c4234b11811e02348334ab19a86059c65d4aaf811a022c7b547a38f462da2555caaf16222aac1638ab096230b241658b1083b7022404681da965b06045964bf9818a030c41783de97ef023c046868297eb15342224b2d8be63b244174b0f811a022c7e24aaf955e2c3c1668b2c97e700c4017833c97db096440c4bdf824605442c2819497bb2f74157874497bb00cc0d4873697b702340478f5c97b30acc0048bd785ba2f4e07880a8979f096416c4bcb8bba3d023d9c3b90f6622d25e4c58f1f6d2f1e07a804a978b19343344bbfa07e20ba5dec3f906d5133e2678c8c97770a0c1504bb98bca3e125dbc5790ae616048344ac7870e1a42289c38b0a25168e0f781e90b45144e1e4851304963aa45638730976b186c351867e8b9b0edc72783ef054617325d9c3cf1d912ec61e483fe8feb1fd471d4baf855e0eca5d4c01d1ea52e9e02780ae974703d41154b9d88ee379243ac87500652b1627d8ac4946b1b842f3870280cb07d451a40618a7625e202fc05f00c201945704b998a6a2e5e37481550ae902ae2d885bd0359011e02380aa971f14d47d64b89877a0e7a5b3c68b0ce12cf615983b1075a1b4c08a80b70d052cd627d8b349477186c51d44e589ca2cf45b34b8186ee3e0a34ac6951f3913960de8b66800b13940024b7f80161abc27d870296fb0be41614b7b9c9e0edc7834b7995861c0a5bbcb77037606dc5dd4b77974e06f467a4b6996d22e225bac29d08092dc65c78c17037230aa5b7cc11037230925b4cc270372304a5b3cbb7036e2e8a59ec1bb19e10d0e1a18404966b0bfc3584171a12a05c40b38cc495b72b6c0b8816719712b6e56d816916812cce016813a966300ac2214b2f901204ea595c24505752c9e2ce81ac964b091474f49cd817a03442964915803600bc2214907806200bc19e841491ff241c48085c911fd1cd60fc8e5e8bdb17b439a48d780923a3244ec89d139a22ec10288fc913b227448a820311ad2276104820711392c861c88ec895af41bc1504225844a174c56b8610832f05540cb4b1d82620d32287c0e3213201ca26bc4d70a1d2c6e02c826c962f218c0198121068d2c5609885950aa12c4e09b879c961b1b8437f85dd161713cc2564b058daa1b3c2b9469986b61a6433e4215842a2c061e683fc95ff09843374afb8a7e15d257cc3750f3919be1ba8f8288ab1154337456b80b2279a0d0c56b0aca0912082c10503aa068257bc2bf0576091c33e420d8cf20832263c0f309d2131c054801f09592bd630a867e95e71a5c33f4af19b3a0d446fa4aef8cca1aca576c5b70bd12ba66639087169d2b9e1c88196896b19e425a430f863a0c3c06a4ae580ae3a7409e472d8792100c18e872c95c71b6437f82ff04952b66024807e95af3df477383d307a213bc06a80ff08092b5602b844095a30cc41a3472b8e020be439583b1022a06b2567c22715852b2618183f28d3f1a7c7d24ac787fe2b16179901495870f4c1e880d4957f31745a6816319891be62e486f8860f02741834abb817e03043584ab7819e03443584aad82b215d44688572955305641b74875907a21d2400c0890172030c40040ed8d9a1b3c08c40ab81da02aa10fc21f1f551d663ac872291530ee44544aa783f60f92552c4e90a552a860a98196916f22dc4ec4a8b8a7a1082541c15102312a0615a85e88ee31ba43b84a7390ae1b22135c2dd05be0c44161425784d6095a537d08f15fa424c56545ff893217fa536c4650bd215e251dc6950cfd0efe37283be9473022c04683b290c336c44308d6c89c3138415d41db83b636cc5e982cd1add279e04789e6946b07ec1d74a33946636dc5ef82cb1aed28ce51982c7059a2f5a519cbcb059235c2491c3bb0772248a177c2ef05e619fa509c2ef05750ad605e82b4940b0cb41a34a038bd2371a4ffc1f1022205724fec1f307c5279e2088032933b26746158ad502ce30224d0c31f05bd26764ce8ae502da325a4cec16102c62c2228ac5150d9125f617b82c292f3107425647cd8daa1b4c3e6497385fe1ad2468c4f708c922de4dc83b71331) (ReplayFast.packedGroup 6 0x1b846738574992f0f7451a41e1992e2b0c7cb4021805e008467881e117012f062c5821697572eac0dd81b918512eae53a81b71781021e37f83e8810302040438baa8b5716ac27989789927030c58783e490eb1dc443a4c8994a6297c52e8a5b1b1e292a631c9910aa12e6e29c8b148a871b5c2a0c5430a8200ca3acc6d118c5149e8248c89173612fc67144d389a63232154c61504e508de29386c883bb08dc17482a8820b04143ac8cbe83ab07540ee8c929a23188c158867e80eb05ac03a4d0f85660b6a4e2c0e91d860daa47ac1a90a8604621d3c1f3074e2712475c0bd01a214c22e5c5cb11d623d2686c3c90759340e7e7868091d323a47394cfd940a1e741f04cfb87c21ccc3ae4cf783ee0572562c701158a1c0a645cc8b03a533d62da8b98997f00e4070816d00e1322e2db81b281ff03fc298468f8d1e32fa1bad039079e0dd46454cf186ee1e722c4c589054d33b60ce8788874306741d04117836206bc24d8117005e0344675c4650af105fe0bf822c99d307d40d74789876e1e241d04ce78dc2103c5d9846499cb103c46849a591062692670c1ed1469337e3518668966300645984cdb89ea12b25c2c08905ad23f65c2883091df056408c48e991a222422e5c8eb11d1137e041859f09be172a128c25104b600ca475c8ef11fa0ef44754c63823200921d0c3b7074123be1dc83b711dd314e1ab8574829f336c0a74bff890218aa480cc8d05ad23de44a88f70412240245dc0430541157e2af88ba97db1a5c5e54bb98d9e1b545b14bb38bca401a5ccc11503612646091812f006525b63728c528d8b04244c84513961e144a2cac59512d9148e07f86c48447148c1114ad98c022b625b6c5bd17fd2cd61c68bec8dfb1bf459a48d782f2235a5b5c37d17652d8618f82d896bb16145cc420d89ea0832082c1b7020908561bf8214925f072c63141f18dc22ee20d9c1f10365133e07984ce8e570f5c39541df8036077a06dc67d0d0613e406d479781de3232042c0ef0109169e02a8796839307d408581c90b4d037617c86791e05025606e8ee5012911ae5ae892f08e611bc2358b6096bb2db45ae847908ea2daa5aece3508f62d725b6cb6d1c6d004e0098e0699b73f743864cd986fa329266bc6db1d553356190821d0809307660e862a99a7121c011496d825e10d42a8496792ce197c4b64cd18dc61c5419983d50939333e27d86b09997117437285350add33262c5857096db2db47214545862e1512663c2fb1c9a0eb2531c5bb087d29866e28bef05923772347ca6114c61a3c5334a618d161a345304cbf94ca29ac3448a6895632ac45a14cbd9a9e33240b38b508d8b13bc3624cbb8d1e18ca65cc6a31f39321e341867d17eb0be435940cd819a1aea307c60f1d112e4e02b8bf49723321c5c88b92996f2fcc20c4cb58aea04243ee4cb185720922657ce6b0aba092a651cd271946059c58f4cad85420bee17d828287cf07cc1f3437b86f63e0a655c19d04060edc0df874d074132a61a286cf0ddd329e1e78598994b322c3814ca187860ccc7d94bc982522f22394c3c919161ca264fc22119390e161c29036993b0c842024c9b891e14a255ec16702d22af2378c1670de1326655f86251d46007409d4c97958628d434f4c918dbe175c354c6a90dfd323e5c58dc702b2403a645c40107fe2b14380487b8ffa1e2c1d0406d80da21ea5afcb6109762d7a644d04919a1321e0488b9119320b346564c83803a00b409e4649817e1922640c133024a009263fc0571ec131f634b80c898f73d0c38149bd8aee136424a499182f63c3451a815c89d30edc1de89bc89b313a42564451932213642284c7983da08bc05f83de98ef02e4061822e903f09e440f44cd821e1332639c38104fa0f2c40d45d18ba2184427585708f1f19c43c7839e98e30e3c7eb4c6f9f4e099c3154c67821606b22d6c04f0b59318e0778c5f809e02a262ec267104f209c7e3834a913b22741168d4a98a7163c72c47738d2e3e5a2d0c5c90ee50e4e1c985a08e3f1a0c16e84f520c50fce1db8e4f0e3e0fca3adc5050eb5314601882bb05820be40074c4f966e376423b8dd498970e3440c4c4985660b72621c5070d75310612d84ca987f04cc7e04c3d8d2e1c0234dc69b1ec530ee431834a987319bc02a8af886f30cac1bc812d069130de19583791f6530d61958379103d30ce12c8b808b330cac33783751e0a0ffa111c2230b3130061818ac903361af256ec5870ae12afe017801f027505be6618c5b02c62d2a0b2cabf02ca30040b78adc82cb05ac0b28aca98630c7c1ff4b6d925e11dc5b64c2f8c3618543344b9581fe39a20b8c1711729209e218843d0a9e209a616c331024a3f0a615c6890d752e261528b88983f0acc34144a5894a1a0a132c26502720d2a270c203060634ec6a0866d1a5d07060f484e1140a042c0e04c1d8da61b2c1b548b1868a0d34086804f03a202a42df813c91530bfc80b48179152205c1dd83bd1161306e00586b309ea1a0a2d3c5a70359135e01e847709ad26462388990983301b406a802b08c9305e7e7867c976f18543154b838c763e040118669083618aa542c0fd0d8213bc5424977881e25da296c52d0b7614c25b9c0ff16e518f631e86b28c9719e45be46458c8a192c36b46fb8df619dc36b4b7385e63bfa362c6c50a612d8e12282c2950b)) (q (ReplayFast.packedGroup 6 0x6960d38d8282af0cec29f8157034a04624a1c6e101aa3dfc2f38572874724444a18a4f0746291a6e8c1f103c202f410e83148e631cc45d885a31e2d373e6338e9891eb0cec47a4145874e07cc0a283469b9b10d421488629b7336ec12f82531b713716017853d0fb92f261c68bc89b871b5419887dc9b770d141a6813310c536e64348863068d36de0fd81f70ae10f9e1968e7d1b6e0f9c74c4db7865a39f478183ac9a830cbc6a04db582a2362a6c7cd8f05b136ce26782de9b6303bc16d4daf886200ca625c261189536b6218832f19a136ae19682651ac9327655b83e8959f32940008acf193936a63ca8fc087130e241e387f304420c526d3caf51eba368e35284ac9993202409e4aad82aa3322350c53f15590f6e1ed86a120b5098e1308b8084ab098c12a80329b4302fc069852e9b3b40bc753852e904718544114d9783f617a2556c6e91559364e15a8eb09b1f173c16d4d8b8c2e23a26c4cf8709a908be06080d1045d231e75188088bb31b8c1ee85d89143226446380931141361e195892b1b0b3a8c4114d838a8216ba3d3c3c30f4d0e76195839d125535f629a857895ef2bdc3404d7b8a76177c40541fd82b607f26bcc0bd018217a2292c5810aa1146628c852501a935de02782de9aeb1b541b1857899a304e466840b3816615422fdc10b0361032681c84fb0191127619983c3093a17ea668c1270065005637183d5002a33421bcc25f06f1320641e88748d8f0e1c502832d1d1e094c12f899b099a1b1c3d48c810c36049c0908d6c8d8f13343634d718a7a1ea26b7c227193935b61968e8f070e35ae12f8e99140a2696085813c93370cb41c38fd690f7186c5d243bd877a1be40ce887a8fcf07b43f3822a930b0c5c56b82e492f70e1c41948838c22034429644e9910625ec44184e91335220e4d283b711062612694c24505812c9624d83728b27164c7f4855d1a5129de10385ab812629da290c6970b5630f2193c3270a411b3634b86e10a6a1dcc37f8b250d9916ae2d586cc82d72e440b58aaa96ff2ecc2b741c196fe1c020cac1c10329359e034800097cf2f9c4fc8e6b071e25526b2c5350f5100561fa801497cf27942c189f887e70c0c1f94b5f861a2ae618c80d493fb02fc73344bf8182034411444bd8bca035225dc4bd097312fc25d84b917c512fe6fe84bf17cd05365af814d097212fc55c44bd97d2383c25e8dfe8bb3176438146a98dc2179435443e393fa28d41f14d5f826e28126adc5830705353e36c860515c6353c63d4d3f95b634fa6aac85f1e7935460fb85788e0f1abc3834cf1826e33c26a7c0d10d5d3506641834a83c307c40f04c13879217cc1c486e1194906561e48387032a2ec43988c13064208aa442c3211a8107062d88195879202c4442832d070e2ec43988fd706260702000c0010329150e00085428a8300042a0475980021d620cfc001033d21d6000887498c7000463145a78002169a562c001158909460008250932300044c84cfb800233ea06dc00101b532960008ca498bb000462e4c3b800230ea637c00118dd133600084cc804b000401247a980021ea2640c0011901323e0008c8e904f0004413469b80021a6a0f0c00103c135360008ee2936b00044da456b800215aa5b9c00116e522a600088a8926700044994bdd80022f72416c0011059352e0008fa6878300041e04d4180023c725bcc00116f1144e00085128e8b00043a2430f80020c3a561c00115852b3e0008ace844b00041124b1780022c5a34fc0010d3d1f3600087cc93cf00044f342578002095a3f9c0010fe5218e0008862907b000441e44dd8002137218ac00106291e5600087948e670004399473780021cda69ec0011fcd34ee00090149a7300047fe41c38002070a666c001199923c600088f09a5f000472d40d58002035228bc0010a2d00ce00080328a73000429c4d2b8d2e0acc6954d2d852a1b22695c6cd0dfd34a619686d907aa3f4a693c32d07b201941254d258c421df2691c32d071a3f5a690c4f10b5d329e3718ca699c71b3c369832f187a3a7c5794cd985862df417b8700994f00041e78cd892f31b8c65340a5814a0b722d5c2f715ee16ac59246cd9eea338c579437580021b8c1ba45ab8d9a25e42d58f769a3f07dc63d4d1d8c361a8c3424d1b8da60ccc0a5867e9a330e3473e4d178dae34560008f2c9a1b04843dfc0010f7d0fd600082530f2a18842a1419b87ea066c3884ce38c422c2a621c6a320a11d9e3b38c42998b16447354c9f8bba15ca38ec71d0bf9072e49781cb0b7e04fa434c001026621a25afcb5f15692e6e1fc8fe2969f3ad43344b4984ce0b7a575c21b080900365658aeb15662d145a4800d169d2bc62368d60910b0cb46864501852e3f02000c50100022212280c6610cbe1402432c0a505bd1e4e5788cc48e531b541a340018cbe199c00088648dfb186c35184b6833f0f242f9872880cf1614033419595863292034c391193d019e09883890f3a019c423819e80cf019c0348194833f04c47df8fd50daa154402c806d0b7e0e2475683310b721b3c0cf8ce3173615ac01984310f2620cc36986cf0daa344c78086d30d9e1b5437e8bc585122f1237ec6fd0add344e33e868305f22caa5dcc2f717711e4e3c98691044215bc41b8e750c69339e06980869737165458b84291735338e1978fd4997f) (ReplayFast.packedGroup 6 0x3a2436483ff03da08ac05c8a051cfa015412984cd0512266c19680d7193a33340ff86b700e604f4017810b0fee0ecc23580dd03c901ce3438387140a39f402a8f3d0e620cb41f581270b662d140d685e9080e0ecc06e808100e601d408381e589762782083cb2305c60c2c3c2810708f211ec6ff4107969611d456f8b6509b61cf203ac3950976276a039c4ff09ae2cdc0398de7196634040f2810700e901ce01e80730e461da425d842489af37945a08def09ae37b227fc4ff154a11e423d8de2954b2cfc23a8b3a89ff2a945a044b389fe00bc2594ad39c5611dc710489f8dca3a2c65a4855881e3a0a3b7c76f113e11b423b8e248edf387c5a984711c3905860b0876e82db186c4ee416182da20fc0b0885493c71e8c560846d16ee29d45e381b9182127761df8d71006505b60b1816d178d276e4ee89e30b42276a42ac85515a51eee3dd8b8718c92f1e612846d184d05b60b68167180611b46024bc38da21b4c365861718de0d2c6aa8cb4973f034479e4b578d9e37cc23080971af92d56637862a957b2f1c6ea48d38cde39f41f448c9973e2af45e148c59416278428389f2917b17042e1843e8a6f1b5429b8cd10695227e5aa846916ad22066f8808f08222d12020c0411101225646488d30a0a2312349c89f117a1a4c44a4b1f8ca60bea3f6cd951b36135c58f476f8fda32b43b74e59961e20ba72bc01313f1395616a8eda95c31f9c0098be68edf1dbc5704e0d88d62f9a035cc9d07f90176035805c968b218c5a248c98a06142446447298e521542222c08f0946376217cc43f088a1044007802f0c421a0c17c8e0c989b28141f44a8f989a2a3a706c2bb027a28126a6c8eb0a4635347ce4e098caa29c26d2cbb713ce3d72594c9e70d052c8e5918b2908f23692591c47b08ea2c8a702ca191481220670488811699306e60d867e9baf19fc340808f1a290e2e1c584049bab06141a64d0b80ae3322683c05708892e763068f12954b2e746f74783894e16ba390c4c51549102e1a2832f14e1075623b8be881c73c3c23887211c1a341c702840b03aa342a038c0e306161e0c03842ed9bae37542368b3685d70ba417682eb1b9536fe017801f027933767b3834c993b02fc067822a93e310bc8224543961e0cb42a144eb89d603fa4c1c34d025a39f41348b4905b202a405f8b6292070bfc64e43fb93e2260c4814037807200dc53a406b80d60fea656c47708da3372538ccad07fd1e96025807f02720d32009c0130f4a29c45a54b479c32383c3368dbe808301045a5846f168d010623980409c8f05041308e47208939461c587b504960ffc07d8f289c031b4c2104ce78da6187430f8b4599a20d1a547cce71c01295e4d482a51275287648688cf144e08145474a0d91c2295c102891e87f70fec50649ed854a24f24d1c5031439119e07f84670809260e4d18a0d13060ef44f647a58f4a11a45a2473981a61ce2261c4c30d7d393e1a2834700aa39b2179c2f30d5d339e5a6846d1c112a167348531150a339a723c6291b5a0d125c9c057172600bc09e4e459d0a119a71fd05d04ce386e70d834c9413197c515405d80ba282264fcd4b107b20f4827482d9fde009441642fd85fa1c02134c269109e099c82e8345025a38fa3a3c53b0dc2327a134c267069609a4369874684d3099c427834b18761b4c1344e43865e10da5b4c08d01122da416d4d1984c234625bec6d306620cbc315842f087600ca21bc6cf16fa2ee4380412b825628e472189908857099c427905d068a10ac21b88629c870ce41578e41876630346334e3f885e218a71ecf8f0af138ee2308e398b361f7271bc43110c538d67518510918f231c09e4e318d9e370a6c5c5811aeb1b3c6e1845910c52f762848a16897b179c25e4ad7863623e24e4cad705bd23e616c82df1c9a2b5a286cd9f17ba18ac3698264849f23e4286824f1391082e4fd820a9a1b0cb46864c6f8c26362a363cb0f0d8d0656609819497831b3c6ba4bb38baa2f024fdc6e11765020e5f389fa8103020c0404bb9874a2ee238fc71f0cfd2e0e27c8b8292570cac495472b819e1caa228c47108a100161768004844b162c1124c5d909e31725eec84f18dd24462f98bdc8e8b17cc3a2425784ae36ea47cc8f9113208244884e2d83be0dba70dc0571ecd384e13f830d0541083e2c58f7d0ba63ba40fb8b04813f027c10747ab8f5639ca708c1391ac936361018d8c8d5b30343564df38dca1b4c6f98862814b09644198fd7065e02947b380a31c170b7c70182dc814b02944328e03861a0b0a2a3c6d7082a151c56a4dfd8bca359a6fdcb0f065a28140938d649bef18743be4c93818a324a6f9c4610c991b9e19586e706ee0a041b781590cb61e526f8c25f00ae0d32354c6a91acd37ae6688795069931fe1968f6118fe097c7e04de988c2370a6b5cd6b1cf937661c688631bb1092615182489bc311743728535196a3eea6eecf970bca2b0a6a1c27b1a85376658b802d0f7d359e3708d66959f0e1c5674ccb8a6a1604372845d1b8632d41a34c918b02332a567c6df19222b3a686c38d1a1a28126c1c25f2041350e157824889df13b427780869a0b3df47d08ee698ab16047dd450f85c6143a04ac2e3012907e636886d30d9604640fc8b4383ee1c0a523c5e71e8104166828df3168637dc6a18c550b3e04120d3c0a11881))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6c121811d07161ed41898321052a398c7f08f7f069a0d146a08eb903f6020636a86d3142613547fd857880e3195401d406b811201c201dc06b065630e457c866f001a0e1c01d87c30b7e39bc0404071811e02e4063852d09a900ee01d806b04c619a201dc03b00d701c403580ff8cba28ba035c07101fe01ac07f8479020e0e1c2308475069a0d1c198879488f302340448b0f05b620ba23ac10701fe0e1c13fc18900aa0d04129863713b9062632082a081ff041c038800d070e13ac13f80ff069a0d1c16a833101ba135420b879481ff0034038810709d609fc07f818884ff0064044808f161e20bc26a884f1e6106267e78313062e1c2c0c4826104be3cc426a88eb0fb506267e78387068a11d406e8d8881ff041c23180ff070e0c4c18b870b0fe21b1c00681070dca0e1c36a86d301ba2cac26a863b0b6a3fea083c00d00e2211c13f84790b6a0e1c3e18323158e07b4205825304be041c50283470daa1b3c1988e39031237f425741079ce2041c0bb84cd012e145473d44af8e7217a223cc071108e09fc0068b4f0daa1b3c1988e391b06376426b8475870e27c4334427f8ca61b94038800d070e09fc129825f08ea0d1c36a86d30662218c71c86a90d8e096462886510dca0a545e284790d06240c1ff44798b6a194424b84a3093e359c64444758dca0d0426687a90242166c65a427f8ca21b1c4fc86e5070e0d341a286d50da60cc419784751c7204b41ba85b51bfa398413f8317142611e4594801284ff0a841fe827f03f60fa223cc3130516333c01240718b7e00361c3800d0cde0cac3748071023a090c1fdce4f0f6d01c6006807104c600ec33440e38172030c115403b84c619bc44386e6801b01c401d80e307f60e1c22485590ac21b6c121811d0a52197c32a829504b2097c21f8fcf07160ffc0288e8508ca00bc20c813d065a0e9c3f38be71532003444a887120210fee1c384490ab21b6c121811d1cfa0d347b3801f00461bfc0f2900a86173f843da40e381c60e1c01d86db0486047403885290cbe0a5412c825f087e0e2c1ff805102fa0cb45028d6d199204f408583b30cf6004c25d89de82fb0e1c57040e3870e00ec0388243023a0d347b3801f00320d1436986d51a8239f422486db0caa38241898321062e0aec0718e5100020f4c2f28f3d0af1038e36d811d03ca035460d84af0b8a177c2bc89ff0b5d03862cd8f67003e2344232805f973e15ca01dc30b052a11e401d884700e20e1c1a286d301ba18ac334403b89b611e4185831706420c4c423830100e20e1c14a8669051639f41a683451a5e1b3c198832f165638e40968da506ea171c6fe904513ce00ec02e805f0af629142ba81530dea03543ff85db0e361af41fd405f918a282c26189f28077211c1c383450d9e0cc471c834d06ea37f46678e7d007611d4294804102be05f402f868f147a21ac4468b471afe2d4407080e286eb0dd42bc44db88f201c41c388471c8e19a223cc30b00e20e1c23c884708c2136c18986c70dca0c5c29482950ca218dc1458b83069a0d144fc8df30daa04b4595859b0afa19fc2788e051c96374c724866d1479136e6738ba506620cbc6f5447980e211e429483870ca210fc72b447986160a54423838719ce2e9437280671b8601c4294834d0a9a194472b430b80e20c2c23c806b80d60504334406b80d6135e130866880d7211c1c3834505421b54367832f0cd20bec03583fd025a3764822840f08e911e6423830b00e214a41c38479069a0d1c0a0825f087e27e44318461002511e6423847900aa0d0412984cd0f5204842cd889e88f31b941c3834505421b54320840508eb39c43eb437582fa15ba185c071070e019c1858141084a0dd433444259d0a10121bac34d04be211c129897b05120d1c43183310da61b3c502834d0a6a019c6f983750ad616cc2128ca507fa344c64e86b0884b218c1988cf716ad0dd623085b315160ffc25884050d461f9a185c06700e20e1c185832f06820a841ba806a871302f41f4406b85f601ac141437580e20c2c1c38139108e218c36781270a6a019c294865108c227e43ee854d00250c2e0938139108e3ad46b2866880e3198c03841e58e723a143da4071864601c20c4c107068e1b543678eae820f05dc7388570804b1b94012864c81bb37c4036407389e228ec7e74071870e01c4039866f065605540404073870e1014038822107fe07b40398bbf03c20fa439c82ff1d121b22039c40504420ffc0f68b0f065a0e245028e7d025a06240bb807301ba117c6ec40dd8ae2224427d85db0d323e7c6e740739eae20dc2b8407180e6166c038854b15f101c6039859b0a9201cc2cd8535070e101464e83ff03da03741f486e100e2090458f4071870e0ffc06e814500e6166c20281ed193a0fa42d986e100ea14d411580b91d0a3a2466686b707d6197415089f904be08f412c8b450d9a12cc009855908320d0400680710fda3662038c0371532313c80882e310e201c2006c00d153103761c380730b36152c5024073870e0ffc20281ed045602e474280730cde2be461c832b0dd20dd40408e6f02b214d482785a7083616cc50140818dd21eda039c38707fe10140f68c9d00e60fa403a87470dc23a1474485c50a6a15cc04b86c880eb05dc568815c80e70e1c73e8261070e2814039854f087d01ce1c384051d0a) (q (ReplayFast.packedGroup 6 0x3a3c36786d30b7216f4664807906162e0400183870cae102a185c0cb070e39f45c08b2d0626086674786cf0daa2e041c38d6f0006161c65a845b01aa01c42ea82190c210c1e2c38d7483f71b3c36a81fb1aa1032e1c3800301be0964130825f01962be41a38e591aea199c180c581145d0bae15d8c1a85d30a6424a420197ee21d2065c00301be0804065427f8c42375c73c86b284cf128c34140cb8196037c1a083870dd20fec06580df04be094c00185810a6a099c742827f079a08ac05c9091191d09fe1c380df06821ba41ff82851779099e1c38eba844f1994001421d84c228ba065c0df0196000c100c13704c207920ffc48b151505f626e8e5509a9032e0be80df04c2000c06581e58cce28ba0f0c91f141a16ac50f40cb81be097c4238253099a0e1c00181271bd6160422c85b307fe0d0c79f8e851cf6032a0c2c68f14c105f614a80de82ef0f1c0584141884e127c21040df80060e1c1a2866f108e037c03c84931ae9037e001866500060e1c1a2866f065e037c150865705f60ffa06fc3870cde0c4c001834d068a211c73e832f062e0aec0a08dbb0266195c19086cf0da61b5422c8d75091605dc6528f3f01bd05de2108c1b02ee127c25384b282ef16dc2e184b082830e1c1a28313000619bc423834d02823a140bb8d3b0d9e1b5408e4141870e0c4c190866f108e0d1436786d5069a19bc00184011e7e037c46981fb023b15cc243857881bf000422d85e50af101c6367848f090a370a031c04b00fe01241a64003870e000a006c4310c55000e0018299001900ee20c8574801b000c1a6818516e9000e00185bd0006003401d8af9039a1f0a01dc00d15fe00343748003070e2c4c1958c390cde3d8401d802b0172031c29880630026219a031c6e9051215a41b7403b801a30e41958003070e2be4092866f00c60a5406f400d800616f40018387001a047403885c104ce30b482e884f1a5e206473e834d068a36ec183840f0d9e38e432781cd0075047618f8acd186240fc0e681cf05b6084c17b8dd11899041e047808909762172038c847001a000c59a800d00060e1c6dc82591fae0c5c018802f0a7a20943678070801b003432f8e5900060e1c0068257006234bc2e08107043600d408e826114e104760018387001a170472c821b0b36084c03a821d06263ad406a86cf160a13dc6e14107870e101400681411cb2000c1c3800d04ae185c2e081290b360a5475a86cf1b8603743154035805e1b9471d400d801a198c1c38003006a0034202821b042601d472c8dd1020e0d1c36a86cf0b82166c2db8658820f0e1c00181cd080900360018387001a0d1c0998125006a396403180df839a0e2a031c6691ae236e2006c03500060e1c5758063065e0cb419886cf0daa00d472c8003070e36e40388341001a11241c583ff0426087403a8a8513ca288c516850902de2332040c6cf0daa2bb42bc40719c120a8471c86410cd1018e2e08002807b12ec5084035852a0c8c1c38003068a396441288191b760d340928035089215ec180865506260c84031844b09d6037422f84170ab2158460c821313ca06d41f581d109aa01c401e8d450fea22542f88ae8807b28b428486bf0fca1fac3d887c708fa17f401e86f1198501c626a84bb142d018e1c38003068a1b3c72c8825103239f46dd834d024a00d419086550daa2e6c01dc7b51e7e15e47a681fb1bba020201ac6cf0daa00360388e388007000c33786e9070e0cac00680350f6e33bc19585b91c9d00d600186e9006a0fe42cc4035800600341c385b9006a162c0cb40358dd20cac3378e4f050a0dba001c387001a018c67784050432089c0018479007609645ce80350b7235b434d8634806b00341c38405044e086423c81e107fe14741f4400380060964001800d070e39640318cef080a086403a8035068e1b54367833112fe0e1c6b982610f2a01c62308668806b00340318e59000601541c38cef080a086403a8d7304c2094c26686690dca00d2031c295000700341c3803b062e000a01dc847068a1b3c36a834d080a102c0bb803584fe25fa001c847001a0e1c189800307f200d42c5822515ce054c4694035870e00342dc834d068a1b4c3678d0b0c5600341c38d73145d000e1898387069a1c2c73e8345065e284c0068d6f108e0cc436986cf0daa17ac20081771f2208644bf80d508c61f6c7e7845f01ba41a4468828320d637ac26a8685190a00d401d820110d62d1c3e48063097224dc0018bd119fe0bac6de80df09bd000e174800319820b2c3368bee80770e1c0068d73147900361c3803b023a1b6c121800d0cde0cac1fd400d8076198c00685b500e10206185838a80e300ec32f83870076090c03886db089215ec08e800d020e02046f88e1b18fe094c14a82f907160ffc21281ff193a0ed43f386af0dfe171c4d4893b02fa0e7c3c887c70bee28945288a4f0d120e8a0bec2a51411041e12c82e5013e22c2040c387007601c4224811d001a02042898e5107a20f4c083838b084a391466684d51f9e05f2083c8470db60474190829501aa0d341a285e513f63cf48524081908e1b6c121811d01020cb45028e7d1ada393c641825f052a1334664838b07fe188474283c714d9020642386db048604740f28467020e32743f386b307fe0c8414a8d3b13a208ac1a683451a823ae40404107908e) (ReplayFast.packedGroup 6 0x1a6001804b8a9620ca001c0030cc601a201ac6630b35000e001825f01be0adc1a38073027a042c0178e4f04c2094c17c8001009600d432a844901c20eba224c65504be04f4087802f0816111e36d8cb4809704f4087810b0b6a00bc2cd86db02da109c20585791cc235e402584258026279215bc32d10c6314415b40df80d2198c06f43fb89d237d206fc0690892000c13085290002097c057807304a60be406f83fb10c605b421289e4884f1d74068806519d51096130825f015e0a6429480131f9e00f2205c46520d23f3c0698af687f709844f2800104be00bc09e8cfd140a02bc1308299070f14a41168a6f0687205c44a88a117e1037e11689ff1c9e077c2ae85610da60cb41a0886302ba07ec54580bd0956012c0a084e90e3223fc47b8d5680d3000c12f80730b3600d4034857d04a60004116807910c600cc1a3816d0216037c070ccfb10be36da06fc29902e20a5414480e080f300bc310813d068e2814367838b082e370a034ce4f0daa1b3c369832d10c601a46e1403580060984039825f04a619a401a886302d900d629e80350cd101ce001829900f2000c12f8253168a14e403986630b7e16cc5028001065a1884129825f1bf6331c086826101be1554116832582e2236206fc02f05de0ad475c8065021a188411685710a9a10840098a0f01be1a4c46185c91181037e0328ae91946037c0f983b30cf232f4500862f20e5037e1d683af156216a43798cbc80e701e4121800304a6097c5a28621005e0984000822d0b6627e40d880730716220425484a3082e02bc192834702821b3c15a80de864b094c310838b082e128c0008261048627e4017825f0a720d041a180bf064a0aec08086c11bad0d0e1f08343102e0e1a1c5c86f0cf90e1e31084210ede12a429543438c4205c42aa854d0842004c25484a30a5501ce310802f045a057406780bd01a20aec05382670d0601cc295888108d605041a0855681c30fb43c988aa80f30004001825304be2d14310853904c201e41968dfb01c10c1e06780bd06510bbe0d6875c821b27fc79f83ae80f32d14017822d021a0d1c2df80af044a16cc1138a6f00c602fc05e80c1057601e2113c81707c208b40d88719113108965a285bf015e14a41a3802f0a7205744ff8f79017a1e940bb806d0ac215420bbc3e1045a13244fc814113ce157c082414187c2278c2e5876e821b2d143108539068205b4070c6d70db619a2001c34d068a39f408686d50d9e0cbc00181410cc63d9c0248e3901c206245098a3a8283000c70d8bb7069a3d9c024801f000239f41f08345065e1b4c36786d5021a08b40a080bf017a030415d815d02ee16d4294822708ca089440b8300844b14a41f08224844f00045db8e7d07c208b411388170caa0bba113c1710caa166a0bbc6590cfe166c32a86b282832edc1f0822d02ee16d42948141044e205c17786550432034c23283018ede2792177c52913f2166c2be88951c55089e29483e102e2166c32a821901a61194112c01309d22ac210cc329177505060a0815c82ef05040ae86590b3605dc069819586521daa0bbc5e901aa15e4177818908c9050606780d105760ca433f863d0541037e0ae85e91af901e62f48078810f34dc6ac86b91aa501e636986cf1afa105c23086b30d09000e1a68345065e33441a286d30d9e1b5473e800300d3105c6894003868a1b3c1a6854b1b85000603c897900f20e1c42380690b7a089403c8387108e01a46b78acf032a037c130825f00061e542dc8863068e1b84652800119920f441e985d7010e3a8a06fc079070e211c034834d1d1e1b3c65283d10431000e1c38003108e01a4017801f0b7204f4183834680d3000c06f806904362f22034c0df00f2304c1138d83108e3764001806900ce0d0c1c3814104b2029c1c5842707f61b3c36f83470602034c0bb430195860ffc189830087f7329400083d107a613bc24f84d48717019c03c8c1300d2360c6ec8031070e17142a086e1194a00040a2838a828301e400183871d1e1b5436786d3194a00040a28457071605042e2438b8bc21e0a06fc0790dc2037a0bbc0d1093e05da180cac301aa0bcc20081ef0e09037e03c884701be0d0c129825f04c2000c180803310c614fc28886571d450c0606f82610006199c01784590a7a0c043ee4343908e01e41c3838b06850e8e37086a50efd0e2e3708ca507a60f440cf8dfd1ace021e352808686870e1c03c88470006199c06f825304c2097c1428a2e864317745e585411e4a12ac33a830b90c6144215bc6d304ce218a142c581168a35d4692418594be1a2c52d407980f2000c333806702fb19845174177884e05f2065c62104ce1a0c60d84170822368424a4079800619941c380cb000601e457c834d068e211c12f830680f3032c2de80cb0b760e1c0bb82851256009c00180cb00f20d04727818507960f3428b8d6f01aa0984223830b06410a162dc80ca830b0ffc142836882ef01e41c380cb02ee0a547784177819601e442385b904b206146b6825f027a042c1c38d6f06820ebc3f982610b76111c00183b3056e05dc28b8295080a182c190c45b05d1061606585b100060e1c19080cb07fe01e412f8253108e16e409e82591d3e101433386571ade1ce4454802f1caa09842dd84ad0d0206144a24321852a01e2185c0cb0b0e000a03cc0cb0006))) (q (q (ReplayFast.packedGroup 6 0x1b5436783311b7e01d458285d50fba13dc4688e131572062203ac0751e7a3de405e888280f3029c05283470d9e1bbc00080a5069a09841a3825f10c6094c05382bf0006021c2dd807902ca236203cc34706621b3c36a83e113fe01d40f180790fba13c445b8104810f098404340a5814e0afc6df80a504c20d1432e86d50d9e19440bb84671969029615f8dbf0006341c6b98001057e36fc05380a505aa01d40a4832485ab029415f8dbf014e000c16a83070c020c965828e730ae21efc1df8f86860f0afc6df80a50006146c0538e4f02121b5436780e70fb90b5605282bf1b7e029c00181770c02174458285711ce61efc7418808814b00044fc82bf1b7e029c23582d5097e039c05242d5814e27e423582bf1b7e000c30884f701ce05dc19240a5800219243348e650c6e18fc052825f1991029e15f8003014e182c0018d7304b2386c71f82d482831584009407583d601d2053c0030c16000c6b98307068e0cc41a6825f04c20afc001800113f2050453180a6828329bc46c40a793fe15840ae80bd014e18240a04307860e35cc0014307857e00041f0830704c2386c32e8651176e002c1a1c8b70d1e37e2183c2bf17260b5615f89f905aa00041f088b71562233a16ac00107c2000c2b088b70c121dba15fc5b90005089e25d8425121107867158b5908e2389a0cac57f000502964fc82a10cd21904009406988da351a001c001045a000c05c8b0f1926018c0258bfd00bb051c06380c3045a17a402e8ab115d220ec425884910a5017640988211056205440883bd1039012e0a38089011629bc40b87191021000e00080691fae1b3c196804b044e01a412c804b1fae0cb422480df000602942948e3f1c3600041f0822d0b36195402e89e503c2205c44a8a9a80bb1584005852907c2004c02e404b80d23f5c12c86cf01be0cbc4198cd1009611f437780878cd21b3c6f4404b809601a60018069010e0cb46b5408780d2000c0438195068e1b3c00082278dde0afa0cac2270002065433182bf8afa0f846fa880d1139065600083e1045a05dc0b88817032a197c32a82bf04be04f475186db10110afe1a28f670daa1b3c198801f08e906562be8a9c82ef320c0008e4f1e7a1b3c1a08dc3017a0652043c069000605dc1a683470532097c19880350b36197c00083e1045a0afc67a8307014e0b5405e8abb01e605745378817010d0c1e01a822d068629bc0ae88eb060d0d0e1f0822d102e1c6444b4307806a057455b83070685017602e84e91bf10d0e1f0822d0abe021e127808714590afe2cd865f006a00041f0843f015e0afc1c389e4857f14a400083e1045a27fc2b0815d02822adc27486550e32017447b8d5882ef01a40bb822780920a647b3417780d2000c0bb825f0b36197c09e86db199219547514177800200d42cd865f02ee279464186db068a386c7b386d5003e013c11382bf068615e47c384eb03110d0e5ca8e69054202fc81a42bf8caa118a113c03507c208b4294844b068607861f0855f156106560678307031208620bbcc830002393c79e8341019e02f40ca4069800601a4000822680d305dc034834d068e1ca412f86d50d9e0cc43f4886280d301a40bb866300020f84001822d024e04e40f08713014e3ae405f815d057e05c440b88a3113622cc46a88b911ba0a941038d3283c3049c03481770cc6000411681e1135a115c130844688af26b40938663068a11f4223c5bf11b20ad40ae817083c3049c08d800100d205dc331822d088e09842df88d903c20a640b8444780d205dc1a2844700c602f4093815d0d9e1b541cac5b30cb107861f0822d1ef2090c2d981e10bda26c41ca88d4888f049c08d800107c208b41a2847d0cc616fc46c81e102e23de42d985ed13620e56524898d139632ac4894177800201a4116839504a6098412f8b45005e152c2df80af0cc623640bb82b502ba29bc07c806282ef000412f826104a60a641168a6f005e27fc2ae856102ed10964d38987142a32ac4df4069800600040348227865a28141f38127019e08962d982ee80d3109414c842504a6097c5a2802f0a7201a411283470aa21b3c3f4422584a6097c29c8261068200bc6b886690db610642234069884a094c12f8b45005e0984000822d044a01a42df8a6f015e16cc1134069884a098422b86e500d1115e212834104c2094c12f853900d2339c36b42258a960892212c001000608b41a683451b3e04e436a86cf065e37ac1ca847d08f2115c0318abb084a1bbc334445788ae05c223ec6d31b5a18aa23cc6ef102e2374451889b11be238446a88b90d16081c60044579e7a32d406780bd08c208620f0c22d115e20340f04425851e37ca1cac54b069901a62c18668800700040018fd704b220cc36a86cf0da60cc4196844901be01a47b38e1b1c7e007c02782dd05be0ab418c8425072a27941168171102e0f8436786d508ae11d63ee846791a22c1222bc6551a9a15f422b43959e7a32d406888eb08ca19542be839513f1115e5698b58884b0004116859b084a115c32a846708c62792233ce691f0e15e2231c4d51f9e004a22bc59b0a52112c00986550046305a225c3e109d22ac445f44259e7a23ac2b0842481bf09643298ad680d3000c7eb86d5065e20cc09c8b450d9e1b4c03480de8893018c83780f781ee0b7a06fccb5082e117c039c461190d) (ReplayFast.packedGroup 6 0x66612c8b350cca2b5a039c00f000601cc31d800a80e7106c03684f900e506361308bb680db023c20b8db8808f18846288266801f003c2e18002801f011c331800e80cb36e473c80c50d69003e0238667008e197c0018065008e1954007806d0005060e05f80c10d6501b6005806d068a0d1c129825f024a04a45fb82cb1b7104a60058d150cee031413f406d8daa1b4c03640478006011c055cc4b00ed01b62108bf71b7101962e0843e808f011c0328e311fad01960008003008e0f84032806c810318841c540658b821994360865d0afa10fc4fc846b042e018c1a68345017e02f409286d50d9e2cac0ae806480db01b4330800300ef1704517406d8002000c02385c1001e15f4294806d01020a64031834d068a02e405f80771576049436a86d3065e36e415d8b290841020600083e1116e0782023c00317f636e400180470cca0042023c00f0102002c31081ff008d020632b8047800600462e0859a801f000c0078fd90d9e0044377800f0b220046001800f103204a4625808f1b72104427a8011042e011c33280aa808f14ac744807b033100460008003001e3f643678129166a312c0478db90822107400f84f507c2163c4fc855f00221dbc7e582b51d12322c0404011808e06340c181d3002215e20a7c2990025003e0078003011e36e4018864b124620cc12c820d0097074416e400f8f8a000c0478db9001e414c1a2826108221704000814f0dca069402586c1042f0ba44fc829908d5012e27a86b30016033c255804b1dfa15c20d2c6e50b36158c33284f50d6602fc067823107c20a642af8ab111b1053e20882ca801f1b3c0078dc28157368432b86b280cb0194360852880db0f841fd4065800211ac8378abd053a0a3c14c83ed0f2628cc492400f801e000c0478db900da199427a865700c901b63678003011e36e42e0841d005e13d471c80350caa0196359800b019e12ac77e400f8d9e000c0478db90b821074017803109ea1f142bc85b702ba12c4067800f0cae2bba007ce39006a1954175400380da0cb458780031a1a02ac0178d230002019400783e7019e0692032c0ab0b6a0004001806d1a46085c0558b0f1a1a0194207832d140a00bc20c8647029e135427c82ef019e09c20a7ceb9034901960368b0f00063434017832d000201940a741df94860c1451f40658b1616c403282ee829f0004001806d161e3434055802f065a053c0d2806580ca139a0a7c06d161e000c686800102ee02ac0ef86db005e0cb42bd855b029e06962da82ee829f00040368b0f0006343401882171d5a05dc0d28a27029e28842e48a44842f02ac0368b0f000634340178d23065a05dc000844509420f9c06782ee83bf2c3c5028031099a0cb41ba806503921d72055c1df00da0cb458780031a1a00bc73e80010532162c05540b7805e22442b88a8b00ca02dc3ae40ab864a085c055875c842f019410b43258b62183455082ee83bf0c9433181de864b000c03681df0cce39f468c8b0f1a1a0cb414c83250db61062192c5291d5a10fc2c8830788d62792165c6db0f79077e001806d1a323ab4517414f944e24344e18a45029e2622036c00302ee01b47eb88330daa1b3c36981df0cba1944427905d1bb2104420782d51f5e0b2c64342d582ee0964134821d1fae0cbc36786d51c06260a165c4fb06e9077e036825903be32a4001859103bd0afe5ad8e2308ee38ba10ecbd705b1077e001806d04b22c74517406d80da198c32e81de80db000c00083e102ee01b432f8261069a0d1409086d50d9e1b4c19780cb116e194410cc00b0d1e2a7a036c06d1ae6077e03681958b7228ba0c4c98b101e0ee41dd897482ef097c80f41499526295c515406d80da2f84001406d80da08740a4416d8d1e29944e98c6b132505260a4806d02f9052603680ff068a0cbc36986cf0daa000c1a6812d024201b400083e1116e28bc0658a41058227a40a4865113e228f4347800b162e372c41a82a510a1052629480af143236045f88dc9059624f2082c5591a41037e50c88c481972edc4f38d1280db00041f0800302622c741a3825304be1b5436783310b2e22dc0658deb0b661614394806d0aea15bc0a987351dfa34b4214800302620d1c36986cf0daa2c7412f826100020f8445b80cb0b661614394806d0aea15bc0a98efd1789032e63b88fc814f0d1c36986cf0daa1ca44408d1280bb08b402e4087840a080c4e5405d849e2a22001c05d000619840f24079819e02f410c405d8b72000c3328087053201e4043825f04b2094c0018001014e0d1c093805d161e33442df84290b660bbc05e80d10a5e1164174405d80ba334429c84290b6616fc6658459092a32d46d086cb05761084065876c814f0cb41a0805d1b9a1ca2052c8d5040e22e2043c5b91cfa000c1a28079069a04e436786d51aea030c0a3839480bb0f842d9805c80f31604001c00300c601dc15f807585323372025c1df02b9000e0018d7300960cb4502810d1cfa097c5878003000201d415f813d1b7e042c3ae83af00ca07b4192861080eb012c1968a051cfa097c13082531fae2c3c0018001032a04f46df8d07021616c474c875d02da034475c84650b7612b430484bb00262782025c0750002030c05c822907c2012c5fe81470116029c0b88817102a204453f881c80eb000c15f80a700f23f5c12c883301be)) (q (ReplayFast.packedGroup 6 0x141449c407791b6251c03b8918816f000c1c78169016e05d61dd8988816f01741308fc100060e346df8d41000a00041c780e502d20cb405b829b053e05d43158b490da21b2c02789a5084d05d66df868f03fe119451b82a7019a1ffc38d8711126a13f4282846b0b3616ec49c41698002000c1c7805d02d219844dd416980020014001838f13aa03944e989d913021a2c1c688b900ba09847e0811b065a099c1da83ad05462d9c3ea87d30eaa1f2c3f18c75197630ac238846f06a205d2072c65100b9001602e800100060e3c1c68277000a237c4eb899714d626dc07282030601039645a87b30f321a1c3c58c4715e90016000827707c201743308651031a185410b800304c20a7c146829b08460e3c1c688b701ca283c4dc88e113b22664002894d179e0a8c1cf878d0f161e1c3d8879906a60fc40b3820302d211fc48f850510ca287a072c00100060e3c13b88b707c201743308651031a185410b8261053e0a3414d838d030a03942e0854f18ba001417740e5830a22dc1f08615042e0c140728b49185a21947e480a108823ebc643841301a213ec0ae81d10599039649e800586061d041f78d911672377c3cd80e508e21c6c0028710860b061445b83e1060a2d247e48faf0306134a182c2ef06062a5a177c94711c61a3415f4185916e26ec4e9868d054e1ffc38d904d03090b366308fc284ef01740c6861504c20004001838f071a0cb47e08277059a237c4eb899714d60bbc180c91d0b822902177c05704061ebc3438faf13ce049c52042cd80ba06341308fc100ae000430a832d04ee2f6c001838f059a0bbc019843114890bbe0938a44859b0004001838f071a0174328818d04c23f0430a832d04ee02dc14f829b059a0bbc18083030e22066c3f087f918d622b456d854d13110c060008003071e0174328818d04f609847e08615065a09dc33082cd05de24d44a3892718da1ffc38d904d127216fc49e42ef80ae1a1c3468faf13ce049c51b42cd8002000c1c7838d00ba19440c6866104c21854196827717b626ec4e9868d059a17044e142cd9f82015c1968267076a0ebc0858daf1349099e0668505030b26fc2df89c280bb0004001838f04ce0174005868f030a0f8445b8a9e830b000c1c78a5d00060e3c52f800100060e3c02e818505960a8c4e78a5b131e1d7c7638b668597096419680010d5a0c3416c42bf857e22b403b8926857f0eec63685890ffe080c38d8711114501de101819a80bb0004001838f071a01dc1f0828f116e17042dc805c80ef01dc152c5c1051f000c1c78a2e84ff116456e427b865a000412c82b300120c34356427799620ae413b86ac816f27fc3ae81f7075d01de1968b0f00ee000c1c6838f00020a5c1468fc1021a28bc6cf81391a2a32c466882710b02116405b420d8c3e350a0c2c185041a29744a2898f14be273c3bb8c6a829b1eec0a681630a4d0656587819510d109c62148cd0832b186c0ca42678cae01da0a4c54d0291085e7e78f470cf908364e7898f0776297a0ffc0d301061aaa0efcb9102c62aaa0cac27b196106160c28a5c80ef000c03b838f0329074e4648b19059a34fa03bc003071e01dc33440a5814a226a0cccb0f19a236a203bc003071e01dc2df8a2e80ef000c1c78a2f0b8201dc00182971b3e0e3c000838d03322c3c6d5419987c2062e45b805c80ef000c000838f071a170403b89f883131ad436440819f9e102c0188080829336fc683400f8c46003a094c43d1c6d01de50d891714ba25144e788d904060c0c3ad406993660a944a2400f9a2a04a40468dd68007000c2de800e804b2bf40348d44801f003c001832d1fae047c5878db90c4201dc012408381a6142a03bc53d089900960078e7d04c2000c6af8a2e801f000c0128db9000217045b8808d0032009c0078dd710f2197c0a4402580060094039c65d0cc601da036c6530331019651e89ed1355018e0ef83f70811009600185c3004a1164001800f004a01b420785c108c200041f0806300ca01cc0c48b3504b2112432f85c10a5216dc0c5808313de27d44ef89f70e4a27aa0c5c2bf145228c43468a2c80e7000c007802500da1704230800100c6019432f818a80c7106c33e40258002018c00783e1004a199c32b8342804b018c0078003004a019432f88bd00e607847eb81d283c31b5470041d38006003c031802500ca170432f8001031700c4160814880cb00041f088b70cd21a3c2e08c4b0b3615f471940258caa18740328651087e0094144882480e7000c03180731fae2cd4367841d0b6e12ca039c0730cbe018c01882c100061704000814987c2157c0a440738822107c001800f00c601cc330807680e7000445b83e10a5201943478e291c5e388c23488c480c7003c31080630cf9009600f802f00560092031c07308220634333806303160a64654418b8a52000c2e0830680c701cc33385290822063400185c109561074000802f07c21bac031855f0601018e00182991032018c05e8d790e1d01ce0018411031a01da032c5290b8219444fc86e5178a193440c828f0b3611aa007c0030b86000c007806d00020f840398db90052023400c8027028e062c2db8b7103a6019432a888b10fa21b441a885114f6210a0e9c0c30b6e3bf404680c509f23d940a380290d2a0e2c2328e730b1a2fea039c0030b8201cc0d2c66301fd) (ReplayFast.packedGroup 6 0xa9e1bb8005038e038415c838706ee00141c6838f054e19a429d85dd060e042408e417382e624c2163c5dd0239082636786d504110ae614b8fc106ee00141a58ce306621b3c36a80e1071a0e3c1538175860e19a2070c28d052e0ddc00280e1161e0cb47e08175187e049468a8cb100a105d614b80e11f820cb41c6838f1c820ae41c381751b7e0b1c51741759f820cb45878174858f06343308ad481c30e3c1c380e1058e0cfc09b8133072a28ba163c0e1070e0e3c14b834b0daa1b4c19885c1145e08261bb838d071e06343308217058d03861bb8005070e0e3c1c68001054e082408d83e101c228ba1dcc91d136e237c1dc89d684130e3c1bb8005070e08241538669052e0e341a586d506620f9c1f6839f02390fb62e985c487cf0a5c1a586d30daa344c04783e59b9a1492153c18d0cc2185410b82a7067e151a153c615052e19840c68bdb06ee00141c6838f0696209c1978331054d0f86418882910a2210c42c8cab10f905ce47d89bf02e616aa1ddc931125a228c49388e3195625021dcc9971956293215dc01f003a1a9c35282bb095a1a0a1d6c67f0d021884256439f86b21c0a1cac18d0cc23e221c5c1af03e607d4381438786ee1b84002437991660edc4564353823a3cf479f8a34850b04e41428668859712ac16543518cd211640fd8a34868712a4352867c864b038400243078bba0474182c15d06b228d2180c21d0d0619fc00f8da285df3df42c383a312850b367b786fe8597178c38181450b5d0b2612c88bb16910b1e2de8e38857f323405e83df1efa38e215ec43119a10a9e15386e10cfe19f477382bb1c72034c03042a79d3a1d2c37086a70d4a0aec7ae806120c216c471c42a5825217ba065c0570c2a2f6c3a58e9d099a032a12bc61517b6095c1a2841108261b3c689427b970206461298001186e30d40aa827d050e20140c88d8504f50a3e20d837484f71ba4195800106f230dc0aa8c93154e21d42668033083615e2100c28904be094c19580010dd208041b7836b0c420564649879482430cac0008c37186a055413d8c9304fa00bc090853f02323434271427b86f20cac0008c37186a324c13c8d1510e9003e09381390656003c827427782621e72133c419172d092669287a0848f13ec64340159cfa2c3c195801481d3000461b8c350a7609f407483e5154e138c0688d7b0c8618b42da86b31a06041211bc5dd0dc21d1c5a18c7a844b04c42c280a7869a094c0534219935e23cc386899e81c314d419f812701c1071e34b86e117da071a104c697038f148437f418b851a12da070c1391a2a1442043c6210dbe1a8c20c8289096d01466928868800b001432e80870b7a000c1c7898f031603840018051010e0e3c4d9891704061e240ce85b11495062e001838d071e2362070c00100060e3c4e7408780060e3c0008051116e021c001838f000a0e340c580e100060e3c0008051071a294c4e783e114362364104871d145e2a74281858113f1062e2e086650af903862e1808780a200041f08003071a0e3c0c54077810e05cc104891280a3001432e8003071e01dc028827b01c216dc12c80050636219419682df1f82071c1d783b503ff296c50d8a5914be17fc52540e180a209647e0800506360b7c027827b00ee03842dd80a910ae08da070c05104b23f04002831b05be013c000832d01c2367c0ff80a9017a08920ffc5bf01c3014412c8fc1000a0c6c16f804f00ee0cb45878003071a0e3c0008dbf134a0ebc332859b01c10146002865d054a001432e828f0b720004001838d071e07fc12380510431091e7e08ba7043308b41278a1b128a16ac48b41ff8b7e0a3a0e9ce41048e02da0ccc5b1016d06162d98a2e816f1c2405b8c6682eb367c09c85371a2d05ce45c808711f505b6116824f13f205a641f80e5981611dc57840b7819e0af460640778ca6001202ec8b903a624c2002c003071e000402e8261000a01dc53389d7132e29ac05b89b70ca21a3c63587fd10061e2c3cf8b890b9a252a05bc0e500ba09847e0832d00060e3c000800500ee275c5358997071a237c533800b0d1e31ac3fe87d3016e1d4c16540b798d6200c3cf87fd0fa60eec533894b0ce21ebc15183ef04060ecc16382c9123a071c5e640778002000c1c7800500ee22dc1f080e5043101de02e866100ee1704001838f148a0014001838f00ee0394347805d04c23f042e0832d016e0b2c14d82a31692071c1d783b50dee1ff43e98a370e7e28f205bc00100060e3c02e8261000a2c3c0b480770b8230fc7e081251a960394315868f016e05d41308c3f161e3f040928d4b065a1bdc3ff871b0ffa1f4c130838f051a1c440c28949085e1cfc1248868816f264c0b6894707761dda03bc05d0cc205a4001838d071e001403b88e1123e080c534899900ba09847e0811b01ca283c3478a650336253416582a30ce21f543ec87d30eaa1f2c3cf87e30c6618c41f88c2b06a211bc0b9407780ba19840b4805d04c23f041968001000a000c1c6838f01ca1a3c03b8057016e10c421c8d9f033209dc0ff816d2106099a13bc2af0595099e46d89931b1a246205bc9a5075e0ecc1da82a3146e0a9c3fe88030fa61e7c39f899511ba363448d4077800a000c1c780e50d1e05a402e8261071a02dc28685bf00ee07fe0c283bb057e23b20c2c2a7019a1ffc38d8711126a)))) (q (q (q (ReplayFast.packedGroup 6 0x98c03a8667145e01d433380cb04c60cac6928009209e029c311819a80eb032c131800903a60024065832b00a2098c3348199074634942328075087e2f9c294814f1f69066e4438cd0819700240cd80cb03ca00240cd80cb0342074e66286688343066c1d181a100eb36fc23280510012032c21f8be70a5201d400941d19e7e32ba03ac04900e90686000819b0012032c33481a10bba092c7a28145068e07ec7e78f24834301440cd85c481971b841308661031a032c1a6419b8dc200241128535021e06643348581014e049c09c8cb5110e345422c830a814f160405341998b0639aa087c615031a2f6c1524051801200042dc85d3021e014468289fb0335043e2dc80091ae63df477382ff0ba60e8c0cc832b0bb206842c3887901aa088c3ce892b1c9e043c5c541a1801206642dc832b1a4a0e8c2e9846503372ab41ce41999efa3b9c17f85d3001200045fc8ee9017a07dc0cc858704fe0bbc582853f0f7d06667be80011dd216c40048d731dce16e44e68bb30cd230bc13082bb19b905f64c48a3d146e270c4d5806514821a241db878e82eb1a5c1668c3c82e7286c52d89b3122e292c034819d0e9101a60348a5a813b08b404e416b911620c4428883510da213443e416783a617bc64180b6826f14fc71a41058dc2177429d823718f61c0c2bc81f3020904760fc81190aba31ea072cb7716de29d2070d07f2119033e14182fb05f9027604e88b8815b1b2c579409d9146232c44d8a7711a901be7e088f50f2901764e7824f01c10026037800903a2017414b82e080130174037800905360a5c1bb8005071a1b8404e80ad0cba033a056c06f071a002402e809d052e0ddc00286e1053602b4067cd77118d02b6004806f00ba027414d829706ee00141c6838f0cc22d24572804f015218ac0608bc31a0a166a04ec377000a1b8419f85350a22027433286c50a9600ec474409d824e04e419f8377000a14d4288809d0dc20a6c1c6838f015a19a42c0811d007615d431281a1179d02764278d4a80bb01bc19f8297071e017432e809d1f4628ba04ec05d06ee00140f886e10cba19945f3806f0d8a00241c7833f02360a7c14d8297071a00045d380cf087e35046df862508ca144429d80b704620eec4678aab17221b840b3816b1466166c3048553013a0392067c6e10d8a046c29a85b30a22074c11883bb11b205ac2a58a3280bb0e3c09b8377071a0014004806f0dc202b40be805c815b3cf478681091ef2033c068870680bb0e3c334813706ee0014370806f067e0a5c1c6805d02663e242de859b16a9017609b8009071e01bc19f811b053e0a6c14b8377000a0e340008ba71a8205d4294859b0afa08b43a3805d016e05cc056819b077105d60cc8050826f0ddc00286e100de0cfc004838d071e000409b8127027214d436b81df0cc2273c2d981d3041205d20efc11b0cd216cc6a581d307c1066e50c8aa282e7237c45188b91196226c181809314f102b65058905140e280449a82030d12066a037c009052e0ddc0028fc100de02b44918e43069502b603780ad071e03fa056c5b306ee0e34002806f0dc20a5c004834b066205cc7e0829f05360e3c00085c1015905ce7bc839e815b16e429a86e1046207c432e866517ce0a9c2a8857b015a22e41bc81de815b08b432e866517ce05cc05680af02c2007c07342a78a6a152465f41df9172235444d88cb040e140c38e4173845a077c0b942318e763b0c38041df9496245c4d9898f128a077c6554209922e080c070ca4b122e26cc676898e80df0ddc14b806f069600147e0800905360cbc21b8bce80df0a5c7e0800906ee00141c6838f000201bc1a583310b8201441828175053e03840be859b0afa2672070c6cf0daa0a5c785880701c219a408e85e7046202fc1ef81c081c31b4c36786d50cc238e47c0862a813b31ec0f6870280df0a5c7e0800905360ddc002838d071e00041a586d50d9e0cc404e80e100de08dc183859a82eb22cc46f88a3115a22e45bd88dc80df08b43698b99145e19842cd857d00de18aa070c5b300020e3404e822d00120ddc14b834b0daa3f043678d29071e0a6c25980e1104e0ae2070c0c5018e20c44148859106a222c44786af09c1027614b8fc100120ddc002800100a101be439874b00de0b0451988e280a334147be85d301a23d12004c29b06ee0014070885b179e0ac4004809d067e014204ec0e105360a5c16f8009013a0ddc00285bd06961b4c0ba86970cca19f439086c882eb0e3c14d829701c20ddc002834b00122f3c156885b05be027436980a118760d0c06a8351052e0d2c3698009066217041044009871a038414d885b179e0ac400482bd071e28bc1bb829b01c2002442d832480130a6c14b80e105be0ddc002834b0d9e002434b86650d922b6437f4009852e03841a58377000a0a9c2d883310d9e1b5414d8009071a0e3c2d9817500020e341bb8005071e19842cd8236854f0a5c070834b0da60a6c16f8377000a0e3c15382c7057e28ba163c6970d92131c33e42bf81c20e3c153829706960a6c36a885b05730f9433442a7852e03841a583310da61b3c36a829b179e0ab416f800906ee00141c6838f000219840c68c5d042e0afa070c0e10b6e0ddc15c838d067e0a9c0868b0f01c20a5c002838f070e16cc6a082bd17da19a429d82c6857b063433082bd15c9) (ReplayFast.packedGroup 6 0x42c51a81ac801f0014003832d161e000c1308d190cc216fc2dd800f1cfa166c3708bc305360a3431585110876342c266886519621fba003c0030b86001a007c26116fa0d2a003c007000a0ddc007804b00ca19740318191000a0ddc37480c280cb001c002803d86ee01b2007c007000a30cc1958377001e002c34786e9138a012c032400f800e00141bb800302421ba4053803d001e28ba031cb81000900f6002837700e9001e003804b01fd001e01e800300c602740038269145d01c64e789b3122e292c52980dd0e9a2f52003c03d00c6000c04e8fd71066096461980c519ba386c05182dd0cd201c426a8007019502762d9809c818b16fc71f4063800616fc08780030b7e00f451785bf000209843b089f100c626ac05c80c517f2210c41a885906520edc0ed40dd9366263c1d08a4a819b035425e83dd03f9032e64186e10002033c523870119ba0f7c17880490541029e13085bf031a18545ed842f087633241a480638da6218c21d862a807b00f4028ca2f009716fc001403d800616fc330838d000200f42dd822d0afa287201ec5bb0b3500264e3893f06060bb2001c051001200f473e825f04a60cb47eb8b0f1b72012c00188750c421fba025c051001200f450281251cfa097c129832d0ef23f5c5878db9034609240ae86e1099a349420c811f0ba615e201ec0090096000c05383830012012c001832b00a22e0405386dd04c633c42c68d730cc600f4144836b076a28b45118a110eca018c0668a30814f0024025800301d20142025c03d00a2002405382591fae20cc19784370095029e028800901ba197c33186671cd61b645f385bd193622f4053832b17020a2414c814106dd029e06e865f0cce014433188bd001239ac2de8c9b17ce029c14c80cb0682004c1058554819703745f0865f0cce014401e8663117a16dc3a185bd001239ac000834706620f8c06588011b71032e36c81e10ab2117c37f8ae30d5d029e06e8be10cbe199c028803d0cc622f42db8743001239ac000834d068a04cc09286d50da60cbc05380cb01d702e403f40dd80a20374074ccf1021d037606e8261028903760288009104a28bc000800900a21974412817d007b002401e800300db08045c0403d80a2002401e806d038d00f637080eb00a200240748c3304b23f5c4198b35104a1b4c5b88db90686037432f86671cd6326c47c804b0b6e0b445af8a47096a10fc01e40dd80a2002441280eb145e0cc436a8661031a037471c40e982da01440048e6b0272199c5f380eb1936041451680e9153105b60048051027205160828a2e8273098412b818c820b170402840eb8b7a0142036cc3300d903a62828bdc80a300240288b0f065a39f45028fd704a6098412f80e90a82041400186e910ea04e474c8625083203ac4d28b970b2228ba09cc0510012041400182011cf9041600480511cfa097c587825301d215041308a05065a03ac28886e10bba0414463828f0c490416370825f04a60cb458783f503520c82075c5b301d300240288a05065a3f5c73e8253016e03a4100800281d300240288e7d04a62c3c502825f099a0cb47eb80b71c8234942888b4501d63b9c2e240c3851204e2028c0c3001201440018c33028a198c36e810501d204e4144837a828b00240288003020a043e1318a2e820b16cc061c00900a2000c082810f04f6043c0048051000604140618d868273000c1958e4f06dd043e00480510006080402880091702000a082c00900a2098c001406580ca2a52061c00900a2000c374832b0a6a030c2c086670f3a049c09c8661110e04142dc8b810f7e094c22c803b191e1cd4174410580061e7413882531701030e00482430186002402880030002098c08740c380120144001827700020cac13181050b72413c09381390c42188c68a844320d639e405c80c30bd214ac03f84c902d9043e0ff82f514bd041600480758f3a000a028c00900021b840288c331fae20cc36a832f00ea17742d98237021e05cc0a28105086e248c33441738bba1b842c78352828b177436a86e107461c0c63d82cb08ca07ea087cfd70da61b544198e3f20ba10ac087821706e901d600480511fae0cbc03a8145086e248a0a2c075001201447eb832f1066096461986e10002027408781450cce39ac2c880cf118e11241508019061a0c640e084bd07be181406882f2828b014403a8009013a28bc087c2d51c7d0276419811b1fae0964619800103322c7409c83e108fa362c334407580a22dc461980091fae1b4c12c83011c9a0ab400086e102ea20cc03a809d145e35cc2e2409d96e200247eb86d30daa20cc3708661031a38fc1648217063212f41ba4075865e043c0cc8b1d050901463708009000201440f881c700ea177429d8703028a3c942789027083e15e44498d1e80eb01440e386630cba05ca028c00900ea027432f8e6b033216446c3809d0012066403a8051000204142e2414f8092029a082c6e10bba041468f824a81971b84019807f084202f42ac8c7a813b032c04e8a2e8197098c0008075013a05f2053c6e1019e01e41508c7b0bca0bcc8018700813b01d42d9809d0cc205ca04ec0750b6605ac004809d0656413c0b982610c2e18646688fb4813b014429485b300ea00240b9816b0a6a00041308827024e04e46a582a502622e9c08d86e10966089c04e40758196)) (q (ReplayFast.packedGroup 6 0x16dc2e0859b022205246a5836310e9065612e898504fa09e432f895d0a8a097437480a7058616cc24e41918cbe16fc4ae418d96ba11644c841778dd205da0c5c2a30e7d053e19b814e817335cc2dc895c801b032400685b30171011e023803304aa10ec5db4189824e38420c2cf1707fd05f61e6815b06d105de19b8aa8806f00dc22840b185b60b7c11c80b082eb035434d835b15ed037e06f8a551346282a0b9c245043905b61408672820f015413640c998e60f3c0648a35110a041c06a416b866a207a0b3c3331059053e29f88ee82931ba408886590a7a00ca05ccb8f16ba13dc2c280b91b2e07bc40d8287032d05164be823f06d50506144823f16c104f60468b84812b00fc04a406f8c4601ba09cc2470cf904ce6878295189104b61e983d1158624cc3658698800b1a5c3b98a47000a0f7a092c3c901b1048601781ac823f2ea458d407580ea382a01ec3d50dc60ccc01e8fba823b16742bb411b8dc214d40074111805e1a82087c6131b69042e1d28d1a820f08841fe40d985662cf406c4105959a30c474280ef1a7903fe05f8389080503a6009810681bb17945af40cf87b6325c06a400d8cc2003203ac04f00e900362c2800c819714d42c28c62814f2f6c5db8615087a029a062c43d0862327a006cb8f16ba05544688c6f0019030e4ee80330daa11842bc40b98a6a161437481550cb102de64e8e851d120622058c3c312f902b62bd857d04360dfc0cb40ab84262c02053c4311079028e1e786e3194902764448032810f0acc38f40798a7e01e2042cbd900a6312203cc6e10ff6144203ac21d18be02fc1614071964a0eba037c2b10e3d01b620a802080bb1b0c02e402b805200ac312406b9d823bcc0ee40698b0a3eea032ce53093615ca031c043010a064a02ec6c102021a7a028ca1b1496126452d404b856602b4695403d875e07243814021847a3e3200bc6890932115200ac5291c29003e1228cd88013125c7ae4005817e0c4417b8d8f05b6134436440038d1208143b38ba08003000c0008b0f001e000c32a800500020cb458780031bee002401e801504b208344348fc0802b000c000832d000a37dc004803d002a3f040ca87ee802b000458782971b7100260018001065a00146fb85dd00120ecc79280170b6a2c32004c005002a0004196853b0a22177400186df161e27fc0d48009004238443d5403d8006000419680051bee2c3c01e805104b20834668804a80a3000419680031bee005436f8b0f02ce186c35188090dae1efc0c58565188500f600085011409008636f8ee70ba638f200ac0030dbe00041968b0f071a348c686877902ee39f450280310c3a021c2a180b6801300047e0825f04a62c3c00185430c3a01ba000c0030caa000c372800100120ddc195828106d6008400a8cf319250086001800906560ddc32d802117f636e2010c00906ee0cac00182810ce606cc0ad86e506d630d46198001002a023404780b9192620c441a885110b220a443e8d1d0452080c0ce884511150056001800f86560ddc14086730cb605643df4009801e00240c2400f804202ac0008015001e046c0048070802b0084007812d071a001400180011dce083c2dd86a31fae37dc0b58dd8801f00245178021071a20cc0048001000600543298225001d00860028003000200842d882370b660172010c03d00a100564198005000600047738f7d1dd22fe40fb81f3002a000c1a4825304be008201ec009000216e401e405d8cae166a028c00300971944517403d8b820172010c75913b9005631d81fa801f245c52e894500d2294c4e789b3131e081c1f940098ca2000a003c0531c15000e00185c3000e1b6c1c78009161e0cb473e8a0504a6097c266800f002a34342c88266802b001c004800f0b261b6c1c78e7d0096030a007c009000e1b6c1968b0f071e39f41298a0504be133436b804b18e2198c6b9865f0006000400286671cd6349c5f3829918fe15ec2c8820b1e7a15e403285c7076a270400984fd144617d43e7879f049e28b4564893a8013001c5f0800f0012012c00386db071e030a007c0630013001c36d838f0cbe39ac0cc8591001e0024619832b002a097c1448e2d027900565c08009800e0e3c0cc8e6b0b22003c6df8c830cbe199c0a4811b17ce1b6c3318d73000600040e8801504b2097c14a8299118e04f42da840b0a7e15e4735857b00123aa474f8681098a004a004c5c70d0e004c27e8a2d0d761f8c3f587630f8e093c00485f5043206fc4854015800e0e3c73585910332003c6df865f0cce05246b98be7002a23e4065829d0a46008c0094015800e0e3c73585910332003c64186db0cc6197c0008015029e231a00ac007071e39ac2c88199001e320c36d80cf1b7e197c3338149000235cc5f38663081600540248079054231ec5ca8012802b001c1c78cdc801f001c1c7879d000e0e3c0008d731cd6164411681990cbe198c0078299002a353c2ae8a6f11990056007825f04a6001c1c788331cd616440cc86670db6198c32f80030002011c2da82f9071601ac3ca82b70a7e0474288400f9f9a001e0038b0f065a003c6198b8104a6097c43a8015004234543f74015800e003c5c08253065a0ddc3ce8c33000600542da80b6802b001c007803d1702097c1bb8c33065a1b8c1ea8715002a04441b6400f801e0142032c5b50162) (ReplayFast.packedGroup 6 0x19fc66d8682806f005412f80cf0002068c16f8037053a016a01bc0190dd214d421a804d0a92255c6e3857502b60d5c4788040802b170412f8335066e00dc2b3803300d6103c0678b5d0da6279c33e8039014e16e4000808b045a255c03b8014819f1ba429a858318a6090a045c25f066a0cdc01b8567006601ac2078b5d0da6279c341867d007216fc2dc808a802b033c04c888d002a1bb44b440cf8a4636ca04cd06f01ee01fa045c2190ace0b94653837d191a04140c1406b84be0cd419b80370ace00cc01c85bf014e16e400085350b6606842e080690b0601ac2bd8335066e159c01986d30116105c230845f0cfa0264061c6971705026633e8687190e0c6c16f80a901de066403b8a5f14a61684525408b8ace1b4c545880b18d22f042548b5f06ae2722035c33312ae087419b81b1066a159c01986d30dd215642ae8a8b09e612d40458d7900fe01aa045c5670dd2291c5b5870116be08b403b835505be41bc012406b951613cc0c881d31af207bc0b080a901ca226a01bc25f066a1b4c5fb8c81006e00e62148c54806f097c19a808b0b8216e400085bf007216cc03581a100d2160c1548036812b29bc10540378da60cd419b80330ab22a2c2798037023207bc65385e8806f0cd4369833700662a2c2038095017a0ad403f85cf006e239a04ac4f30da61ba416285e916be2f9c04c86b72076033c14b82c701f20a2454884e505da067404a819a81331b4c66f8bc480d7097c19a8337006616e436985b300721ba429a80c513ce103c33e8549070615d40ad8efd0d2e337a01bcac1030a00dc3d140398b82097c01c836306ae2a441218361022e16e40458b8f000219ac0a4822d069e0b1403588e709ca0b4c6228d31036e33fa01cc11701162e3c12f8335066e00cc2df85b90da600043748535171615e40618583081e105c22f80db0cfa1a0c06b82cf05a605346438039051208da01cc6b706660b141af83551f5207f454883eb062a30244ab84bb081a313c01c82e306121e04397809917c60754559414d971e16e4374869720721c0c294822d06aa139425d88e4822f2e3c12f8335066e00cc2df85b9000214d405e815b171a202c03f85cf0b06103c20b82b5041605344ac408b84be0cdc19a83330da61ba429a808b035607d40ad8b8d018616042d985c1022d06ae12f8337066617040d542618c421854311803316d219a212fd04f0002185412ccd5b12d1029624586e902b2095a03bc0770149095e2408afa84ab185c54541fb844e1b845bc81fb0d4e12f20fec3ff03fa10120f0c1ef03c108ee11d82390a3e3a6a127c05f1f7608c61278257122a2ea412a405f80be08c2127c5350fba15d4089824e84ab095443f424f8a7e00bc00d824f1f75095e29a8fbb0aea33942b9405f957e04fc23288d10a6a017a12ac01b003e217c0ae4253880641ec6cb4231846204fa127c6d70c4e02ca125c113077d0926016801b1d460f02123c10911d2202211fc1c3158908de14b8368846314d465a42298b7e010a0a1c1430b7e317a113c0c1018e1a940fd41f180020e62067c1f1019d00fe3fc86f8807300e401f416b870205aa061c6e5018500ee29e803a822f33a408b42258b023782111c00112a9086e4b1865f12c908661be82811309083e3708929041b2fcc6924119802208b2068c5b30b8214d4017810f0246054406886cf08ce2bea068c02f02321b5c60381af0ae203447414129867a04c40948550807f00fc0228ab484170004104c8a50cbe229a102c91b121e126448442038002255a038c33300e1080630b862a81e303c4539408584ba02120f2c15d022604da030c06103c907fe018801f04d907f60f68ba283f737747a041f9875225f20f3c41103ce15da0f9c001027507962bb856e83c313ec06a41df8cba14a20eec001039a2e741168e85027e07b42df86911b3902c605883fe83b700044ae41a584ba382a0ccc37d1fb505f6000896a8193194400540b98b720692043c00112cd011e00e8b32802b00540238b0708de2c22023c47108e635a200acd61160611ec6b1400d802a19745ed80b906fa000400640158cc2197c30a8bdb01720df404380c90dd2208c32e8199008e005412a853d02fa344a0cccbdb0002208c32f801d0062327c4ae40c98c2a2f6c1be80870cba31cc064816b0ca20baa0bec08717b6011c330865f01720df432e801504aa12a41448bdb06fa1974328819902fa22141b4837d0c2a3d7c1ff4015814e166c2be801483330f2c1e7861506fa021c018877105d60d7c0cc40b980020df405c408786fa0f0c1ff828b0e2d021630a853305662edc04384a5010903ae00c80ea83a7180454041d181de173a003c059000d059e5578166839319740df41c78cba198c0dfc00112d106ce7d886d3183d06a61c88fda83470ab416e41a18a7215420b1cc29160e058c64a419d97ca2acc2368be283373164565846d18ad066612e8984802b037c00a41978fbe10120cacfa91e120b6a028c0511911064629e8a8b0af213cc2f440e581ca1e8c2348185975633e45d58bad182905260c2840082230fe405140ab957e41b2051cdb11b1d028611e8172801b194437480a30a8a114c0c88661014205540b58c7319420034161861510460aa410b80530882279c29e81390af1028618b825d0cbe114c0518651130a09e40ca80ab0142))) (q (q (ReplayFast.packedGroup 6 0x16e40108015085214d42ca85c10b0216fc2a7821d014e05440158025045e0932015ce0b058602fc269402582a2159c29a85950b8216fc2c0873702ae018c5af82de8043005421484330a6a16542e085810b7e001c01080250e6e1d14399891109360b3c0958039181e16e40ab8249026e1b6c0158481017500ae2f48efd09da1b240284025800e005401084290a6a16542c08025047a00cc0a88256804b17042c085b3004a054409180ed180e06bc05d81e90906064a012c007002a00842148250804310a421985810a6a00a401385f3028e303c01285350041009636d888680430084000833c802b10cc3338887002a009421985350dc208f403e85b9085217042c0800704a226440a88bdf181e064c1c8824918f1009624085c10b0200542d986e1085210cc29a85950aea054424d80250056199c443402b80661ccc5d74025802a1b8429a85950b8216fc007821c802b17042c085bf000e12046db802500561ce400a402b885216042408db7004a00ac2e085bf000e0114046813d062e00f2022c4290a6a16542e085bf13220abc10e403d8fa21f04480402b8a6a16542e085bf000e159c10e87ad17720bdc1f482af150600ca012c581090236dc21485350b2a1704003848d007a16e42d985e9004a031c39c8bdf005500f62c084810a6a02ec2b786cf02a210a429a85950b82001c2d98039028e094201cca39005708ec01940258bd20e4404140159d6e3f846468d3905ad001e0158015000e01c401c8025007a1ba429a865700d900f662a85c100aa413c05285810a6a022c60740258b82013401c802b00e2356c00380150dd214d401e904f004201b420d85b900d6000464c8299045a0b141448669052a2a4435b8077004a351457e8c211a6a0114287406b852e00aa01ec02b002a16fc01e404d8056096c2df80710072170402681f3024e0962026c535000e3fbc3748281005608f4026808900660a5c0bb404d802a00ac2e0803d0a6a001c7f7807108863eec14086e9047a0134148885b05b6023c019404d8a6a001c7f78071088616e414080390dd205b41b5817702b615842ae8d6502ce065434e80eb0a5203a201ec19906fa0c5c0e880b08073001c01c803d16ba14d43228750807b2e3c5ae84f71d9a119201ccb5d02aa00ac0388007002a1ba429a896d08b20082015c071000e00543748535007a0554035804d12da00e4015816b031901ae2df803d0b0a17040aa80070dd214d47dd812f0ace087401d8245132101362df803d171e2d7427b858502aa01c4003853517522454598840f132200cc468864500a601341b882df0386064a015c02b0dad00f62e08075007216042df8071000e005437485350b7216cc2a78567209e008c01e806b014b000464c406b8b0214d4607845d1922062439a88d7092900e62df8071000e005437485350072315482785c1086a02942b38d6500d5029e62a84350ace00ca03ac00700e2356c03a834b12d1023e3748159029e07e41b9407580ea029c0478007209e005403886250a6a39fa047c08f000e413c03a861f0a9623a2053c08f0dd214d42a5857480eb001c04786e90a9600ea011c02300e9023e2e080711ab6001c045826512d1022e0ac81f280e3001c8278617011609742b380a702b2327c038804f05c101c6003904f0cc2023c12e8567014e05640628617193e09942dc85c101160d641ae815b0c32356c00a86e90b7e3eec2d9856100e2382c4ab906f013608ac0cc80770cba326c0b440a7800e413c330808f0b7e31bc0458d5b0b8215fc1be865d045a01dc64d80df1519023e0aa858518dd022e330865d0b72356c2df852901be2a62035c6250042008e00e8172800f1b4c00382731ab6008a024c1b9040900de25d895880470cac4b440078b6617042dc8007066a0cdc0118089006610a42078b5d20de10b40628535099e02a42a486e90ade15d46bc835700822f9a011c5b90dd2152429a8007066a0cdc0248033081e15d41ab80230b7e10a401b806b01160a6416f408b8a52015a035c6e90a9214d40038335066e0124019840f0aea0d5c01185bf085214a45ae8037063201fc02bc0410445012600a8333066a023416d82951c1500de19a8333002a0692011c01506660cd4135825d066a0054199826b06560cdc2a486e90a6a2da4128831b081e0b6c2b7857516c6056c06983db2121001e19a8333000e0056000825f066a0cdc00a8023006e023c019841716ba3a4a01bc0150a9e097c369867d0b7200dc5c785b3012e01241c082891035012601b825f0da61a0c0468023066a0cdc019877b070a00542e085b3171e2a2c23085b90cfa000406181391af2050c26540378002097c19b80151e92008e2df8d5b002a013c620801504be0ccc09a805700aa1b4c02785b30bf60b7416f81a30092007c00c86e90a6a008c2c089bd0cfa00dc22e845b17ea08fc18c80cc806f1ba42ba849502b62dca011c00104be005402b86d30b6616e4024801f12ae008c2bb806a804714a433e854b004611aa00ac5b3006e097c36985bf0aee19f44bb803704be1b4c00a85bf0aee19f400f8cd31f7500de00a825b04be1b4c00a801f0a6a16fc2d9805b055a033c5ae85c1003216e400080370136010c0298c5512ae0b44035867d10821ba4009835706aa15e40f08169080601da035cb0b09b231a41ab801280b7) (ReplayFast.packedGroup 6 0x14d42df80b301422f6c0144045809201040128007005600ec01e80230b721b8400a86a3176a2c447ce861b1a220b3c019824b101201142c285bf03ce01e2022c1f1045a0112024c041000e00ec0158025000a00f401185b90dc2005461785ef00921a8c5da8b111a220b3c1688033019602641258115101207c41168a6f09ca226a024c007002a16e40158023007600f40128005185e17bc02086e1000214d42d9804303e208b459785bf0142016c19e82cf0226011604c80948087001c00a802b004600ec01e8025000a30bc2f780410dc2000429a85850b7e01a405082470679010600a8007007600ac0128005004614d4000801d00360cf40214025805641040fd831d004a026c1084025800e00ac01d803d044e00542d985bf095a32e401180251b4e3dd4334403d80020832012c041005641040fd85bf0b660094113803b0046005400384ad006632e40248faf007a0112024c5b9000214d404b86fb0226083a022ccb9063a3ebc33e804505be03cc81d8668808b0c7405e82971fb62e7481d8c2e808300ac82082270dc23e5c51a86a7061e32942018ccd1d0d00ee015803b0b82049201dc5bf0b8200ac01180150a6a16cc025803b0082010e6178510808300ac1d380d88077001c015803b0b0a16cc02082b30dc23ec40d983b10aee042c6be40418566126c7d883b106760f640ae403b8b6600ac00382b30dc20e8c06c83ad07b2052c03280610365008e2df85c1000e0054011402981a200a2015c015000e003c2df85c10047197c2c186e100022f8432a824e801f17040008839001e008c2d9802b0632161437085350076054c39584bd16fe035201dc5850dc214d42b9802f8bce0372015c00f0b0a008c01585b3005e1b8429a80490076010c2b985e7008212f2021c6e102a605440198041097a035422f856e80830f5c155804280771b8429a800f0b0a00bc011802b009200ec0a88033008a103c2b78041000e0b7c2a7807b052e078a022c00f0b0a008c2df802f0b660304258803b008a00545f380bd008216e4370806902f605e4080852900ba1bfc2b68a8e808b00ac024815100661b846a5843104aa0b6c2f7856d073500ee007802f004600ac02485850b7e1b8400a85350aea00ec20787330782110c30188e8807714d400785850dc215d4011802b017e00bc63182db007611841d281c9038101060078023008a16142dc8535045e27f402680fb0081013637084bd1e4215ca020c00f005e008c01580490b0a16fc02285b9002a364c37080f504de2f9c01e803305b60b7c0208bb9136a10642354049803e09d406540418dc21c0c07a800f0b0a008c01585bf0b6601142dc822f096200546c9802f000e14d41378be7007a00cc50d8049081e39ec7858040809301a40c384ba808b1b843a783c90bba179c2f285f30e560c3c25e822120f500be044800f0b0a008c01580450dc200540df8049005e043c1e04049811200ac02280331a9610c413940458112007c02980ca807b00bc05a80ca8057161437080150a6a00740188727067202cc2d9812a8047003c3708535004600742df80a08047001c2c2811b208e02243708001002a14d411485bf005601a463185ad0046097465b8e0c805702242c285bf04521b84000890700a61e5c4c8809c8053161429a80330252352c3be400f8a6a1b84015803d0052003c2df8c2301360c5c6c7403d8052006401586e10e9e17742f385e504b61cac06a809b05c900a601585bf0b721b8400080070a6a00a418b803d20f61d3c1e485a3045603bc0c085dd0eea3e5c2298043008a3a5c39b8049081e15246e240498f9a156405540458dc206b41d5802f0c720922021c74502420ec201ec0290b7e1b8429a800f052e0872014c02b0b7e16e43708015000e14d40cf800f0b660e2c2598039007a037c294840517a63424707802900922fa201ecce11e2e028a01cc31f01462b3201bc299013100ae2dc8007005500a629480df1a9100563338015086606fa00ac00118aa00542c0802900aa3a4c08485c1006e001c33381f10b7208b401e8491007100f6014858105d212242c0802918aa005402a8e93021200dc003866703e216e42e0822d007305c410440378002315400a85810052170455f8cd7007216e42d985bf052e10140fe81cb03ba26f401b4039862e170462a8581002a00a41498055000e16e4116866703e20004749810902e2082a014c667000e00542e085b9005200ae11681f100ee2a1a014c3170ace17042df8c55000e005411285350b7216042d982d905be3934021810318be125405e84591e7a0a840158cd7005200945db8cd112d100a616f892f19ae317c05e8c67018200a4396825301e239cc5ff80508057199c0f8402985be008c62f892f0dc203fa00ac0150a6a2c543308be112d100960188020802b14d42ca85c10b0216fc0038429002a00942dc85b30a9e00840158029007208bc2408e7a80731604126402b82a2126c01989e70366051a014c5350b02181c33285b3002a10a42df8e7301762c1402d857708b617bc15686b30cf900863118020804b2c8400a85c10b7e001c82081a90f2e07b41fc81110442343c15681fb07d10086158805a802b10cc2c0801519ae019c4b44015804210a429a8595002a00a40128131187500962e085bf002a008421985350b2a05cc36d8968802b)) (q (ReplayFast.packedGroup 6 0x3c00985b90b7e197406f8529000618a47dd80690532082c14b816f0ac200c2001c0070006002c00780010b8216e42df865d01be14a40048010800700ac2e0800b001e16e42df865d01be02440018909123a244c0068423087a21cc3cb84c117a6001420187b9123e0ed401f400d976e1944043801702f9000e00985bf0016000432e85b9001a3eec0348bb70af6082c328808702fa25bc10d800312b1003600580010b8216fc00c40078016003c00980010b8216e42df865d01be14a4003801500d2239c006801990e600260028008801b003400c80070016004c2dc800f0b7e197406f85290b8200540158be918b606f46a481e9046a2c9c03d8bde8033002c2dc800f0b7e197429480df0b82000414d82df002100360098007001616e400785bf0cba037c29485c1002a01a42c2802b0a6a06141178651003205fc65f800d004100665f48d090376316a00ac1f1045a01dc6a44013801e001c2e0854f0a96004c00a862b04021b4c36586190c2600640a3899119a2017a00cc007021a28e40654015802617047bd8055021200ac2a5854f0b7e16e4007800b0002197446b8e930a52054c0148b27023a15b401140138b7e170432e8013174e00042df800b001e16e429480df0b820042009c00f0a9631bc2a78272801f198400089690017090c1cb800f0cce1954005400f97c2199c00086db0b06001c2e0865500bd00360f780128017160c2df8fbb0cbe1b6c1188007804e197c0068b8f16ba13dc00380270b7200ac00a8013079a002c10a400d800e082c00785b9001a009c33080150b7e0df406486510d1e0092006c007001a009a00ac37d079e002c1ff4007804e0004003802f0b7200540278135005a00642df8032803319742df8529002100560178019003a007c013843d019616e462a85bf0b8208b403b80150066197414f85291a910056013802f087a006400e801f019616e42e08077045a3eec2df8c550416077c0198d5d160e005400d85611ac100ce32e80de806337fc5a5801b1c0d00be2e0802d000e16fc0578001038e16e429480df002100b633080279ab606fa007c37d001d008e29480df1c1e385c2cf8d08803711b401140138b3a17a2007c001001d00264b4895d0b66004c4ae865d12de25c400485b904350026004894f000e2572004c2e711ce00241de8950801300244a98027010e17243ab87fd0fa6006a013c085037d00262e488e7040e25742df89590a0e1c940438969056600240134011802229f2005c6610ca200341be832306261ba40e0868f001600941be828b052a00b460e402581be0092016c43903b500ae2d98012805311ac24a8022804f0e4c2fc4013800225840008012804b14a470c40238446197c101401b8ca215140c5817c8027197c4af401192b2239c0498920801f057c00780b90022197434883c71f56198c332801b0b3617047428ba30a92008c018801280473eac34883c70b8208ac0778ba31d0a16fc3328653002219741918bb10f4e29c405b813303fe004e07380128037194c332815f001e02e4008865d0d220f1c7d587a7064601cc7428ba312b616fc00d8ba9122a29c40ae80590276059200dc6650156039c02b40118d220f1c1e28fab01fa08ac5b685c10a32197401a8cd7145d003e0088023001e057c00d8c7d001a198c329832303fa10141ff8e8503da2e74332895d0b66001c29a85e90102371c2a480138026088a011c15f001e0c8c32e895b080a0ffc0cb80fd20763ada00dc6631f56084c3488cd5043e003c191801b177e04b434d86650e721b2469e87210d01006e332869107963eac109800f0b82335410f81b50ca619ac19183eb02be00d42be81cf1bb62fac0e681c503b237040468d3902ea1a640a781a704c1003e19183eb0d6e057c331866500463eac012800f069e006c10f86910b8202b42cd81651bb62d341b0836506ce2a4415081d71b8208e40a2401b801e057c7d585a50022038c3298665064616fc65380b6802316e42d2400f8cba003c2dc895a801f00445df815f00463eac01286530cca19741918e85193a003c0b281eb03ca3c8405b86b5064d003e0af80111f56198c01186650b3614d4742865d13f2194c19186910b7e1f9c30786e1001e006c0ff811f01ce004a00dc2a1048229c2008c15f0cc6008c7d580250cca087c00d801102c9006e3488213043e194c332865d0646006c0f281410b86261439c89731d1234b2012c6530cba009434881cd0646011c09f8a7112fa16fc01c8106804b1a441e781ed0ca60c8c0e68b9d027e1b2442b8196803707dc0ae81e5005a006c0c7823280473eac14c866502be41bc4d080f500fe007416086630646248443b8860804315c442a8572802b03840b140058b8200ac002887b0082001c01d803d004e216c30d86a31a2200cc12585b3002a3e742df8576802b2ed415686a31f3a1bf463482891616027c25e40058056009c42d8007007600f437085350b660014021802900962642002c03b0b6600ac013885b0082001c0128005007a008c2dc86e1000200540f8822d185e17bc59780210066044c01b80948043001c015803b007a16fc0104027800e00ec0158025000a008c3708001002a14d402480450b66012c61785ef067a009c01580150bde085c089802f18d1012e11e806e805316140208007005600ec01e86e1002a) (ReplayFast.packedGroup 0 0x280030002113a002c00112ba000e00581bf0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28278 : (runProg 6 (evenMask 217) (s28278,get4 s28278 0) p28278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h84 h94 h107 h110 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s28278 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z761,(R Z5700 u60 60),Z761,Z761⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z7043 u28 28),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u110 Z2482 110),(R Z7744 u28 28),(R u110 Z2482 110),(R u110 Z2482 110)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4662,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z952 84),(R u58 Z6141 58),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u116 Z1847 116),Z7166,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z386,Z4995,Z386,Z386⟩,⟨Z1182,Z6785,Z1182,Z1182⟩,⟨Z2036,Z7345,Z2036,Z2036⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z579,(R Z5441 u60 60),Z579,Z579⟩,⟨(R u84 Z1428 84),Z6890,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u107 Z2270 107),Z7534,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4024,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z801,(R (R Z5766 u42 42) u60 60),Z801,Z801⟩,⟨Z1706,(R Z7072 u28 28),Z1706,Z1706⟩,⟨(R u121 Z2550 121),Z7772,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z290,(R Z4778 u50 50),Z290,Z290⟩,⟨(R u84 Z1017 84),(R u58 Z6609 58),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1902,Z7211,Z1902,Z1902⟩,Z2860⟩,⟨⟨Z469,(R (R Z5206 u26 26) u60 60),Z469,Z469⟩,⟨(R u84 Z1225 84),Z6809,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2072,Z7406,Z2072,Z2072⟩,Z3351⟩,⟨⟨Z621,(R Z5519 u60 60),Z621,Z621⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z6920,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),Z7598,(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4362 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),(R (R Z5786 u42 42) u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1760,Z7104,Z1760,Z1760⟩,⟨(R u116 Z2649 116),Z7814,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4841,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1074,Z6732,Z1074,Z1074⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7251 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u116 Z2910 116)⟩,⟨⟨Z490,(R Z5290 u60 60),Z490,Z490⟩,⟨Z1322,Z6835,Z1322,Z1322⟩,⟨(R u121 Z2126 121),Z7443,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3412⟩,⟨⟨Z679,(R (R Z5611 u42 42) u50 50),Z679,Z679⟩,⟨Z1578,Z6941,Z1578,Z1578⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z7648 u28 28),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4476 u42 42),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z905 84),(R Z5864 u60 60),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u107 Z1805 107),Z7140,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u116 (R u84 Z2708 84) 116)⟩,⟨⟨(R u7 Z339 7),(R Z4903 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),Z6757,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),Z7275,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨Z547,(R (R Z5395 u26 26) u60 60),Z547,Z547⟩,⟨Z1379,Z6858,Z1379,Z1379⟩,⟨(R u107 Z2224 107),Z7469,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3451⟩,⟨⟨(R u7 Z720 7),(R Z5661 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1601,(R Z6992 u28 28),Z1601,Z1601⟩,⟨Z2441,Z7705,Z2441,Z2441⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3923,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z777,Z5704,Z777,Z777⟩,⟨(R u1 Z1663 1),Z7049,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u110 Z2491 110),(R Z7750 u28 28),(R u110 Z2491 110),(R u110 Z2491 110)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4702 u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u58 Z6313 58),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 Z1854 116),Z7181,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2826⟩,⟨⟨(R u65 Z415 65),(R Z5010 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1206,Z6789,Z1206,Z1206⟩,⟨Z2047,(R Z7357 u28 28),Z2047,Z2047⟩,Z3317⟩,⟨⟨Z585,(R (R Z5471 u42 42) u60 60),Z585,Z585⟩,⟨Z1432,Z6894,Z1432,Z1432⟩,⟨(R u107 Z2274 107),Z7557,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4044 u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z805,(R (R Z5774 u42 42) u50 50),Z805,Z805⟩,⟨Z1740,Z7077,Z1740,Z1740⟩,⟨(R u116 Z2602 116),Z7781,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z295,Z4799,Z295,Z295⟩,⟨Z1046,Z6716,Z1046,Z1046⟩,⟨Z1909,Z7222,Z1909,Z1909⟩,Z2868⟩,⟨⟨Z478,Z5221,Z478,Z478⟩,⟨Z1232,Z6813,Z1232,Z1232⟩,⟨Z2077,Z7415,Z2077,Z2077⟩,Z3357⟩,⟨⟨Z644,(R (R Z5545 u42 42) u50 50),Z644,Z644⟩,⟨Z1487,Z6925,Z1487,Z1487⟩,⟨(R u110 Z2330 110),Z7612,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4392,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z859,(R Z5821 u60 60),Z859,Z859⟩,⟨Z1764,Z7111,Z1764,Z1764⟩,⟨Z2658,Z7833,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z327 71),Z4856,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1079,Z6737,Z1079,Z1079⟩,⟨(R u110 Z1955 110),(R Z7256 u28 28),(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z514,(R Z5308 u60 60),Z514,Z514⟩,⟨(R Z1338 u122 122),(R Z6842 u28 28),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u110 Z2173 110),(R Z7448 u28 28),(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3422⟩,⟨⟨(R u110 Z685 110),(R Z5632 u50 50),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1583,Z6950,Z1583,Z1583⟩,⟨Z2404,Z7655,Z2404,Z2404⟩,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4506 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,(R Z5871 u60 60),Z909,Z909⟩,⟨Z1819,Z7148,Z1819,Z1819⟩,(R u116 Z2713 116)⟩,⟨⟨(R u7 Z343 7),Z4952,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),Z6766,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),Z7287,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z553,(R (R (R Z5406 u26 26) u50 50) u60 60),Z553,Z553⟩,⟨Z1388,Z6863,Z1388,Z1388⟩,⟨(R u107 Z2230 107),Z7479,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3489⟩,⟨⟨(R u71 Z733 71),(R (R Z5670 u42 42) u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1605,(R Z6996 u28 28),Z1605,Z1605⟩,⟨Z2451,Z7713,Z2451,Z2451⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3976,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z784,(R (R Z5711 u42 42) u50 50),Z784,Z784⟩,⟨(R u65 Z1692 65),Z7060,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2505 u128 128),(R Z7755 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z247,(R Z4730 u60 60),Z247,Z247⟩,⟨(R u84 Z1007 84),(R u58 (R Z6409 u28 28) 58),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u116 Z1863 116),Z7194,(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2848⟩,⟨⟨(R u65 Z424 65),(R Z5036 u50 50),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1212,Z6795,Z1212,Z1212⟩,⟨Z2054,Z7378,Z2054,Z2054⟩,Z3322⟩,⟨⟨Z593,(R Z5498 u50 50),Z593,Z593⟩,⟨(R u84 Z1437 84),Z6903,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u107 Z2278 107),Z7579,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4116 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z809,(R (R Z5778 u42 42) u50 50),Z809,Z809⟩,⟨Z1746,Z7084,Z1746,Z1746⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z7791,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u7 Z304 7),Z4813,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1056,Z6720,Z1056,Z1056⟩,⟨Z1921,Z7232,Z1921,Z1921⟩,Z2875⟩,⟨⟨Z482,(R Z5245 u60 60),Z482,Z482⟩,⟨(R u121 Z1271 121),Z6821,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2081,(R Z7424 u28 28),Z2081,Z2081⟩,Z3375⟩,⟨⟨Z650,(R Z5570 u60 60),Z650,Z650⟩,⟨(R (R Z1497 u94 94) u125 125),Z6932,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z7633 u28 28),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4416 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z891 84),(R Z5840 u50 50),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1787 u43 43),Z7122,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u116 (R u84 Z2696 84) 116)⟩,⟨⟨(R u71 Z331 71),(R Z4883 u50 50),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1105,Z6742,Z1105,Z1105⟩,⟨(R u110 Z1965 110),Z7266,(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u107 Z523 107),(R (R Z5338 u26 26) u60 60),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1358,(R Z6847 u28 28),Z1358,Z1358⟩,⟨(R Z2186 u122 122),Z7454,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3428⟩,⟨⟨(R u110 Z696 110),(R Z5642 u50 50),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1588,(R Z6972 u28 28),Z1588,Z1588⟩,⟨(R u107 Z2432 107),Z7672,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3787⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4562 u42 42),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z935,(R u58 Z6001 58),Z935,Z935⟩,⟨Z1825,Z7153,Z1825,Z1825⟩,(R (R (R Z2741 u49 49) u54 54) u61 61)⟩,⟨⟨(R u71 Z363 71),Z4966,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),Z6774,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),(R Z7297 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3211⟩,⟨⟨Z564,(R (R Z5417 u26 26) u60 60),Z564,Z564⟩,⟨Z1392,Z6869,Z1392,Z1392⟩,⟨(R u107 Z2237 107),Z7508,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3500⟩,⟨⟨(R u71 Z742 71),Z5690,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7004,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2463,(R Z7734 u28 28),Z2463,Z2463⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4006,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z794,(R Z5736 u60 60),Z794,Z794⟩,⟨(R u65 Z1700 65),Z7065,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),(R Z7762 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z270,(R Z4745 u50 50),Z270,Z270⟩,⟨(R u116 (R u84 Z1012 84) 116),(R u58 (R Z6549 u28 28) 58),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1879,Z7203,Z1879,Z1879⟩,Z2854⟩,⟨⟨Z436,(R Z5049 u60 60),Z436,Z436⟩,⟨(R u84 Z1220 84),Z6802,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2062,Z7400,Z2062,Z2062⟩,Z3333⟩,⟨⟨Z598,(R Z5508 u60 60),Z598,Z598⟩,⟨Z1443,Z6910,Z1443,Z1443⟩,⟨Z2286,(R Z7591 u28 28),Z2286,Z2286⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4308 u26 26) u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),(R Z5782 u42 42),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,Z7096,Z1755,Z1755⟩,⟨(R u116 Z2644 116),Z7800,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4836 u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1067,Z6725,Z1067,Z1067⟩,⟨Z1925,Z7244,Z1925,Z1925⟩,Z2888⟩,⟨⟨Z486,(R Z5266 u60 60),Z486,Z486⟩,⟨(R u121 Z1279 121),Z6830,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),Z7436,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3385⟩,⟨⟨Z654,(R Z5586 u60 60),Z654,Z654⟩,⟨Z1557,Z6937,Z1557,Z1557⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z7644 u28 28),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4464 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z901 84),(R (R Z5855 u50 50) u60 60),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u107 Z1793 107),(R Z7130 u28 28),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u116 Z2703 116)⟩,⟨⟨(R u7 Z335 7),(R (R Z4892 u50 50) u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6749,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1984 7),Z7271,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u107 Z535 107),(R (R Z5371 u26 26) u60 60),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1373,Z6852,Z1373,Z1373⟩,⟨(R u107 Z2220 107),Z7460,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3443⟩,⟨⟨(R u7 Z713 7),(R Z5652 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1595,(R Z6982 u28 28),Z1595,Z1595⟩,⟨Z2437,(R Z7692 u28 28),Z2437,Z2437⟩,Z3809⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4584 u42 42) u60 60),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z945 84),(R u58 Z6057 58),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1833,Z7158,Z1833,Z1833⟩,Z2761⟩,⟨⟨(R u71 Z367 71),(R Z4985 u50 50),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),Z6781,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),Z7302,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z574,(R Z5429 u60 60),Z574,Z574⟩,⟨Z1423,Z6878,Z1423,Z1423⟩,⟨(R u107 Z2241 107),(R Z7524 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3519⟩,⟨⟨(R u71 Z749 71),(R (R Z5696 u50 50) u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1640,Z7038,Z1640,Z1640⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7740 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z770,Z5701,Z770,Z770⟩,⟨(R (R Z1656 u94 94) u128 128),Z7045,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2485,(R Z7747 u28 28),Z2485,Z2485⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4666 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z969,(R u58 Z6149 58),Z969,Z969⟩,⟨Z1848,Z7167,Z1848,Z1848⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u1 Z389 1),Z4999,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1197,Z6786,Z1197,Z1197⟩,⟨Z2041,Z7346,Z2041,Z2041⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z581,Z5451,Z581,Z581⟩,⟨(R u84 Z1429 84),(R Z6891 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u107 Z2271 107),Z7547,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4030,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z802,(R (R Z5768 u42 42) u50 50),Z802,Z802⟩,⟨Z1712,Z7073,Z1712,Z1712⟩,⟨(R u121 Z2551 121),Z7775,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z292,(R Z4782 u60 60),Z292,Z292⟩,⟨Z1023,(R u58 Z6673 58),Z1023,Z1023⟩,⟨Z1903,(R Z7217 u28 28),Z1903,Z1903⟩,Z2862⟩,⟨⟨Z470,Z5208,Z470,Z470⟩,⟨(R u84 Z1226 84),Z6810,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2074,Z7407,Z2074,Z2074⟩,Z3352⟩,⟨⟨Z628,Z5529,Z628,Z628⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R Z6922 u28 28),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),Z7605,(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4364 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z853 65),(R Z5787 u42 42),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1761,Z7106,Z1761,Z1761⟩,⟨Z2651,Z7823,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z324 71),Z4842,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1075,Z6733,Z1075,Z1075⟩,⟨Z1951,(R Z7252 u28 28),Z1951,Z1951⟩,(R u116 Z2911 116)⟩,⟨⟨Z491,(R Z5292 u50 50),Z491,Z491⟩,⟨Z1328,(R Z6839 u28 28),Z1328,Z1328⟩,⟨(R u121 Z2128 121),(R Z7444 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3413⟩,⟨⟨Z680,(R (R Z5615 u42 42) u60 60),Z680,Z680⟩,⟨Z1580,Z6942,Z1580,Z1580⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z7649 u28 28),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4486,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z906 84),(R Z5866 u60 60),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u107 Z1808 107),Z7145,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u116 (R u84 Z2710 84) 116)⟩,⟨⟨(R u7 Z340 7),(R Z4935 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),Z6759,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z7278,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3057 121)⟩,⟨⟨Z548,(R (R Z5397 u26 26) u50 50),Z548,Z548⟩,⟨Z1381,Z6859,Z1381,Z1381⟩,⟨(R u107 Z2225 107),Z7470,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3452⟩,⟨⟨(R u7 Z722 7),Z5662,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1602,(R Z6993 u28 28),Z1602,Z1602⟩,⟨Z2443,Z7707,Z2443,Z2443⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3931,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z779,(R Z5705 u60 60),Z779,Z779⟩,⟨(R u1 Z1666 1),Z7050,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u110 Z2493 110),(R Z7751 u28 28),(R u110 Z2493 110),(R u110 Z2493 110)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4716 u60 60),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R u58 Z6321 58),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 Z1858 116),Z7183,(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2827⟩,⟨⟨(R u65 Z418 65),(R Z5014 u42 42),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1207 u20 20),Z6790,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2048,Z7367,Z2048,Z2048⟩,Z3318⟩,⟨⟨Z588,(R Z5472 u42 42),Z588,Z588⟩,⟨Z1433,Z6895,Z1433,Z1433⟩,⟨(R u107 Z2275 107),Z7558,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4048,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z806,(R (R Z5775 u42 42) u50 50),Z806,Z806⟩,⟨Z1741,Z7078,Z1741,Z1741⟩,⟨(R (R Z2611 u118 118) u122 122),Z7787,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z296,Z4800,Z296,Z296⟩,⟨Z1051,Z6717,Z1051,Z1051⟩,⟨Z1914,Z7223,Z1914,Z1914⟩,Z2872⟩,⟨⟨Z479,Z5222,Z479,Z479⟩,⟨(R u121 Z1265 121),Z6814,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2078,Z7416,Z2078,Z2078⟩,Z3359⟩,⟨⟨Z646,(R (R Z5549 u42 42) u60 60),Z646,Z646⟩,⟨Z1490,Z6926,Z1490,Z1490⟩,⟨Z2332,Z7613,Z2332,Z2332⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4396,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z5826 u50 50) u60 60),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1765,Z7113,Z1765,Z1765⟩,⟨Z2659,Z7845,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z328 71),(R Z4857 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1082,(R Z6738 u28 28),Z1082,Z1082⟩,⟨Z1957,Z7258,Z1957,Z1957⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z515 u43 43),(R Z5310 u60 60),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z6843 u28 28),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u110 Z2175 110),(R Z7449 u28 28),(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3424⟩,⟨⟨Z689,(R Z5636 u60 60),Z689,Z689⟩,⟨Z1584,Z6955,Z1584,Z1584⟩,⟨(R Z2423 u43 43),Z7659,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4516 u42 42),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z910,(R Z5872 u60 60),Z910,Z910⟩,⟨Z1820,Z7149,Z1820,Z1820⟩,Z2719⟩,⟨⟨(R u7 Z344 7),Z4953,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),(R Z6769 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2010 71),Z7289,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u116 Z3105 116)⟩,⟨⟨Z555,(R (R Z5410 u26 26) u60 60),Z555,Z555⟩,⟨Z1389,Z6864,Z1389,Z1389⟩,⟨(R u107 Z2232 107),Z7494,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3491⟩,⟨⟨(R u71 Z736 71),(R Z5681 u50 50),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1606,(R Z6997 u28 28),Z1606,Z1606⟩,⟨Z2454,Z7714,Z2454,Z2454⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3992,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z787,(R (R Z5715 u42 42) u60 60),Z787,Z787⟩,⟨(R u65 Z1694 65),Z7061,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),(R Z7756 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z267,(R Z4732 u60 60),Z267,Z267⟩,⟨(R u84 Z1008 84),(R u58 Z6457 58),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 Z1864 116),Z7195,(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z2850⟩,⟨⟨(R u65 Z427 65),(R Z5040 u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1213 84),(R Z6796 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2057,Z7379,Z2057,Z2057⟩,Z3326⟩,⟨⟨Z594,(R Z5501 u60 60),Z594,Z594⟩,⟨(R u84 Z1438 84),Z6905,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2281,Z7581,Z2281,Z2281⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4200,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z810,(R Z5779 u42 42),Z810,Z810⟩,⟨Z1752,Z7088,Z1752,Z1752⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),Z7793,(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4824 u60 60),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1058,(R Z6721 u28 28),Z1058,Z1058⟩,⟨Z1922,Z7240,Z1922,Z1922⟩,Z2876⟩,⟨⟨Z483,Z5246,Z483,Z483⟩,⟨(R u121 Z1274 121),Z6822,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2082,Z7425,Z2082,Z2082⟩,Z3378⟩,⟨⟨Z651,(R (R Z5575 u50 50) u60 60),Z651,Z651⟩,⟨(R (R Z1498 u94 94) u125 125),Z6933,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7634,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4420,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z892 84),(R (R Z5841 u50 50) u60 60),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1788,Z7123,Z1788,Z1788⟩,(R u116 (R u84 Z2699 84) 116)⟩,⟨⟨(R u71 Z332 71),Z4886,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1108,Z6743,Z1108,Z1108⟩,⟨(R u110 Z1968 110),Z7267,(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u107 Z526 107),(R (R Z5350 u26 26) u60 60),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z6848,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u107 Z2216 107),Z7456,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3430⟩,⟨⟨(R Z699 u94 94),(R Z5645 u60 60),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1589,Z6973,Z1589,Z1589⟩,⟨(R u107 Z2433 107),Z7678,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3803⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4564 u42 42),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z938 u20 20),(R u58 Z6009 58),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1827,Z7154,Z1827,Z1827⟩,(R (R (R Z2744 u49 49) u54 54) u61 61)⟩,⟨⟨(R u71 Z364 71),(R Z4973 u50 50),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),Z6775,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),Z7298,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3231⟩,⟨⟨(R Z569 u28 28),Z5419,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1393,Z6874,Z1393,Z1393⟩,⟨(R u107 Z2238 107),Z7513,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3501⟩,⟨⟨(R u71 Z745 71),(R Z5691 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z7017,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2472,(R Z7735 u28 28),Z2472,Z2472⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4010 u42 42),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z796,(R (R Z5741 u50 50) u60 60),Z796,Z796⟩,⟨(R u65 Z1701 65),Z7068,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2544 121),(R Z7767 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z285,(R Z4749 u60 60),Z285,Z285⟩,⟨(R u116 (R u84 Z1014 84) 116),(R u58 Z6581 58),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1893,Z7204,Z1893,Z1893⟩,Z2855⟩,⟨⟨Z440,(R Z5052 u60 60),Z440,Z440⟩,⟨(R u84 Z1221 84),Z6806,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2064,Z7402,Z2064,Z2064⟩,Z3335⟩,⟨⟨Z599,Z5509,Z599,Z599⟩,⟨Z1447,Z6911,Z1447,Z1447⟩,⟨Z2294,(R Z7592 u28 28),Z2294,Z2294⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4320,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),(R Z5783 u42 42),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,Z7099,Z1757,Z1757⟩,⟨(R u116 Z2645 116),Z7808,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4837,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1070,Z6726,Z1070,Z1070⟩,⟨Z1928,(R Z7248 u28 28),Z1928,Z1928⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨Z487,(R (R Z5271 u42 42) u50 50),Z487,Z487⟩,⟨(R u121 Z1280 121),Z6831,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7438,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3386⟩,⟨⟨Z657,(R Z5596 u60 60),Z657,Z657⟩,⟨Z1560,Z6938,Z1560,Z1560⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z7645 u28 28),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3691⟩⟩,⟨⟨⟨Z87,Z4468,Z87,Z87⟩,⟨(R u84 Z902 84),(R (R Z5858 u50 50) u60 60),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u107 Z1796 107),(R Z7132 u28 28),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u116 Z2704 116)⟩,⟨⟨(R u7 Z336 7),(R Z4896 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6753,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1986 7),Z7272,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u107 Z538 107),(R (R (R Z5376 u26 26) u42 42) u50 50),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1374,Z6855,Z1374,Z1374⟩,⟨(R u107 Z2221 107),Z7461,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3445⟩,⟨⟨(R u7 Z714 7),Z5655,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1597,Z6983,Z1597,Z1597⟩,⟨(R u107 Z2438 107),(R Z7693 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3818⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4622,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z947 84),(R u58 Z6065 58),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1836,Z7160,Z1836,Z1836⟩,Z2764⟩,⟨⟨(R u71 Z368 71),(R Z4989 u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),Z6782,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),Z7303,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3255⟩,⟨⟨Z575,Z5431,Z575,Z575⟩,⟨Z1424,Z6884,Z1424,Z1424⟩,⟨Z2242,(R Z7525 u28 28),Z2242,Z2242⟩,Z3521⟩,⟨⟨(R u71 Z751 71),(R Z5697 u50 50),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1649,Z7039,Z1649,Z1649⟩,⟨(R Z2479 u64 64),(R Z7741 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3895,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z771,Z5702,Z771,Z771⟩,⟨(R (R Z1658 u94 94) u128 128),Z7046,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2487,(R Z7748 u28 28),Z2487,Z2487⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4686 u50 50) u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z997 84),(R u58 Z6257 58),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u116 Z1850 116),Z7179,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u1 Z392 1),(R Z5000 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1203 u20 20),Z6787,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2042,(R Z7353 u28 28),Z2042,Z2042⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z583,Z5453,Z583,Z583⟩,⟨Z1430,Z6892,Z1430,Z1430⟩,⟨(R u107 Z2272 107),Z7548,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4038,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z803,(R Z5769 u42 42),Z803,Z803⟩,⟨(R Z1734 u42 42),Z7074,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2556,Z7777,Z2556,Z2556⟩⟩,⟨⟨Z293,(R (R Z4793 u26 26) u50 50),Z293,Z293⟩,⟨Z1032,Z6713,Z1032,Z1032⟩,⟨Z1905,Z7219,Z1905,Z1905⟩,Z2865⟩,⟨⟨Z472,Z5209,Z472,Z472⟩,⟨(R u84 Z1227 84),Z6811,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2075,Z7412,Z2075,Z2075⟩,Z3353⟩,⟨⟨Z637,Z5531,Z637,Z637⟩,⟨Z1484,Z6923,Z1484,Z1484⟩,⟨(R u110 Z2323 110),Z7607,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4368,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),(R (R Z5788 u42 42) u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1762,(R Z7108 u28 28),Z1762,Z1762⟩,⟨Z2655,Z7824,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z325 71),Z4852,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1076,Z6734,Z1076,Z1076⟩,⟨(R u110 Z1952 110),(R Z7253 u28 28),(R u110 Z1952 110),(R u110 Z1952 110)⟩,Z2914⟩,⟨⟨Z492,(R (R Z5301 u50 50) u60 60),Z492,Z492⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z6840 u28 28),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2166,(R Z7445 u28 28),Z2166,Z2166⟩,Z3415⟩,⟨⟨(R u110 Z682 110),(R Z5616 u42 42),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1581,Z6943,Z1581,Z1581⟩,⟨(R u110 Z2396 110),(R Z7651 u28 28),(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4490 u50 50),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,(R Z5868 u60 60),Z907,Z907⟩,⟨Z1814,Z7146,Z1814,Z1814⟩,(R u116 (R u84 Z2711 84) 116)⟩,⟨⟨(R u7 Z341 7),(R Z4941 u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),Z6760,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),Z7283,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z550,(R (R Z5401 u26 26) u60 60),Z550,Z550⟩,⟨Z1384,Z6860,Z1384,Z1384⟩,⟨(R u107 Z2226 107),Z7471,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3471⟩,⟨⟨(R u7 Z723 7),(R (R Z5666 u42 42) u50 50),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1603,(R Z6994 u28 28),Z1603,Z1603⟩,⟨(R u107 Z2444 107),Z7708,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3947,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z780,Z5706,Z780,Z780⟩,⟨(R u1 Z1672 1),(R Z7058 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u110 Z2495 110),(R Z7753 u28 28),(R u110 Z2495 110),(R u110 Z2495 110)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4722 u60 60),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R u58 Z6329 58),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u116 Z1860 116),Z7185,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2830⟩,⟨⟨(R u65 Z421 65),(R (R Z5019 u42 42) u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1209 84),Z6792,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2049,Z7370,Z2049,Z2049⟩,Z3319⟩,⟨⟨Z590,(R Z5492 u60 60),Z590,Z590⟩,⟨(R u84 Z1434 84),Z6896,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u107 Z2276 107),(R Z7568 u28 28),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4082 u42 42),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z807,(R (R Z5776 u42 42) u50 50),Z807,Z807⟩,⟨Z1743,Z7079,Z1743,Z1743⟩,⟨Z2613,Z7788,Z2613,Z2613⟩⟩,⟨⟨Z297,(R Z4811 u60 60),Z297,Z297⟩,⟨Z1053,Z6718,Z1053,Z1053⟩,⟨Z1919,Z7227,Z1919,Z1919⟩,Z2873⟩,⟨⟨Z480,(R Z5233 u60 60),Z480,Z480⟩,⟨(R u121 Z1268 121),Z6818,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2079,Z7418,Z2079,Z2079⟩,Z3372⟩,⟨⟨Z647,(R Z5550 u42 42),Z647,Z647⟩,⟨(R (R Z1495 u94 94) u125 125),Z6927,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2336,Z7614,Z2336,Z2336⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4408,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z5835 u60 60),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1768,Z7120,Z1768,Z1768⟩,Z2665⟩,⟨⟨(R u71 Z329 71),(R (R Z4862 u42 42) u50 50),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,Z6740,Z1088,Z1088⟩,⟨(R u110 Z1961 110),Z7262,(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z518 u43 43),(R Z5312 u60 60),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z6844 u28 28),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2177,(R Z7450 u28 28),Z2177,Z2177⟩,Z3425⟩,⟨⟨(R u110 Z691 110),Z5637,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1585,Z6958,Z1585,Z1585⟩,⟨(R Z2426 u43 43),Z7668,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4548 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z915,(R u58 Z5957 58),Z915,Z915⟩,⟨Z1822,Z7151,Z1822,Z1822⟩,Z2735⟩,⟨⟨(R u71 Z361 71),(R Z4964 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),Z6771,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2012 71),Z7293,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u116 Z3117 116)⟩,⟨⟨Z557,(R (R Z5413 u26 26) u60 60),Z557,Z557⟩,⟨Z1390,Z6865,Z1390,Z1390⟩,⟨(R u107 Z2233 107),(R Z7502 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3495⟩,⟨⟨(R u71 Z739 71),Z5684,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1614,(R Z6998 u28 28),Z1614,Z1614⟩,⟨Z2459,Z7719,Z2459,Z2459⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3996,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z790,(R Z5730 u60 60),Z790,Z790⟩,⟨(R u65 Z1695 65),Z7063,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2538 121),(R Z7759 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z268,Z4739,Z268,Z268⟩,⟨(R u116 (R u84 Z1009 84) 116),(R u58 Z6489 58),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1866,Z7197,Z1866,Z1866⟩,Z2852⟩,⟨⟨(R u65 Z430 65),Z5041,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1217,Z6799,Z1217,Z1217⟩,⟨Z2059,Z7398,Z2059,Z2059⟩,Z3327⟩,⟨⟨Z596,(R Z5504 u60 60),Z596,Z596⟩,⟨Z1439,Z6906,Z1439,Z1439⟩,⟨Z2283,(R Z7589 u28 28),Z2283,Z2283⟩,Z3613⟩⟩,⟨⟨⟨Z35,(R Z4248 u60 60),Z35,Z35⟩,⟨(R u1 Z814 1),(R Z5780 u42 42),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1753,Z7090,Z1753,Z1753⟩,⟨(R u116 Z2640 116),Z7798,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4825,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1060,Z6723,Z1060,Z1060⟩,⟨Z1923,Z7241,Z1923,Z1923⟩,Z2877⟩,⟨⟨Z484,(R Z5256 u60 60),Z484,Z484⟩,⟨(R u121 Z1276 121),Z6824,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7434 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3382⟩,⟨⟨Z652,(R Z5576 u50 50),Z652,Z652⟩,⟨Z1553,Z6935,Z1553,Z1553⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7636,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4422,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z894 84),(R Z5850 u60 60),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1791 u43 43),(R Z7128 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u116 (R u84 Z2701 84) 116)⟩,⟨⟨(R u71 Z333 71),(R Z4887 u60 60),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1114,Z6744,Z1114,Z1114⟩,⟨(R Z1973 u118 118),Z7268,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u107 Z529 107),(R (R Z5357 u26 26) u50 50),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1368,Z6849,Z1368,Z1368⟩,⟨(R u107 Z2217 107),Z7457,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3434⟩,⟨⟨(R u7 Z707 7),(R Z5648 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1592,Z6976,Z1592,Z1592⟩,⟨(R u107 Z2434 107),(R Z7689 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3805⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4578 u42 42),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z940 u20 20),(R u58 Z6029 58),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1829,Z7155,Z1829,Z1829⟩,Z2757⟩,⟨⟨(R u71 Z365 71),Z4978,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),Z6779,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),Z7299,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z570 u28 28),(R Z5421 u42 42),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1421,Z6875,Z1421,Z1421⟩,⟨(R u107 Z2239 107),Z7515,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3505⟩,⟨⟨(R u71 Z746 71),(R Z5694 u50 50),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7018,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7737 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4020,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z798,(R Z5750 u60 60),Z798,Z798⟩,⟨(R u65 Z1703 65),Z7069,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z7769,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z287,Z4750,Z287,Z287⟩,⟨(R u116 (R u84 Z1015 84) 116),(R u58 Z6585 58),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1894,Z7208,Z1894,Z1894⟩,Z2856⟩,⟨⟨(R Z461 u26 26),(R Z5054 u60 60),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1222,Z6807,Z1222,Z1222⟩,⟨Z2069,Z7403,Z2069,Z2069⟩,Z3337⟩,⟨⟨Z609,(R Z5511 u42 42),Z609,Z609⟩,⟨Z1461,Z6912,Z1461,Z1461⟩,⟨Z2295,(R Z7593 u28 28),Z2295,Z2295⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4330 u42 42),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),(R (R Z5784 u42 42) u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,Z7100,Z1758,Z1758⟩,⟨(R u116 Z2646 116),Z7809,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4838,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1072,Z6727,Z1072,Z1072⟩,⟨Z1931,(R Z7249 u28 28),Z1931,Z1931⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨Z488,(R (R Z5275 u42 42) u60 60),Z488,Z488⟩,⟨Z1282,Z6832,Z1282,Z1282⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7439,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3388⟩,⟨⟨Z663,Z5597,Z663,Z663⟩,⟨Z1566,Z6939,Z1566,Z1566⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z7646 u28 28),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3696⟩⟩,⟨⟨⟨Z88,Z4472,Z88,Z88⟩,⟨(R u84 Z903 84),(R (R Z5860 u50 50) u60 60),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u107 Z1799 107),(R Z7133 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u116 (R u84 Z2705 84) 116)⟩,⟨⟨(R u7 Z337 7),(R Z4899 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z6754 u28 28),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1990 7),Z7273,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3048 121)⟩,⟨⟨Z540,(R (R (R Z5380 u26 26) u42 42) u60 60),Z540,Z540⟩,⟨Z1375,Z6856,Z1375,Z1375⟩,⟨(R u107 Z2222 107),Z7463,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3446⟩,⟨⟨(R u7 Z716 7),Z5656,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1598,Z6985,Z1598,Z1598⟩,⟨(R u107 Z2439 107),(R Z7696 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3823⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4644 u60 60),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z948 84),(R u58 Z6081 58),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1843 u52 52),Z7163,(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u71 Z369 71),Z4990,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R Z6783 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,Z7325,Z2030,Z2030⟩,Z3257⟩,⟨⟨Z576,(R Z5433 u42 42),Z576,Z576⟩,⟨(R u84 Z1425 84),Z6886,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2260,(R Z7526 u28 28),Z2260,Z2260⟩,Z3524⟩,⟨⟨Z754,Z5698,Z754,Z754⟩,⟨(R Z1653 u94 94),Z7040,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7742 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3915,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z774,(R Z5703 u60 60),Z774,Z774⟩,⟨Z1659,Z7048,Z1659,Z1659⟩,⟨Z2489,(R Z7749 u28 28),Z2489,Z2489⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4688 u50 50) u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z999 84),(R u58 (R Z6309 u28 28) 58),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u116 Z1852 116),Z7180,(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2825⟩,⟨⟨(R u1 Z398 1),Z5001,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1205 u20 20),Z6788,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2044,(R Z7355 u28 28),Z2044,Z2044⟩,(R Z3263 u125 125)⟩,⟨⟨Z584,(R Z5462 u60 60),Z584,Z584⟩,⟨(R u84 Z1431 84),Z6893,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u107 Z2273 107),Z7549,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4042 u60 60),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z804,(R (R Z5772 u42 42) u60 60),Z804,Z804⟩,⟨Z1739,Z7075,Z1739,Z1739⟩,⟨(R u116 Z2589 116),Z7778,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z294,(R (R Z4797 u26 26) u60 60),Z294,Z294⟩,⟨Z1044,Z6715,Z1044,Z1044⟩,⟨Z1908,Z7220,Z1908,Z1908⟩,Z2866⟩,⟨⟨Z476,(R Z5220 u60 60),Z476,Z476⟩,⟨Z1228,Z6812,Z1228,Z1228⟩,⟨Z2076,(R Z7413 u28 28),Z2076,Z2076⟩,Z3355⟩,⟨⟨Z641,(R Z5540 u60 60),Z641,Z641⟩,⟨Z1485,Z6924,Z1485,Z1485⟩,⟨(R u110 Z2325 110),Z7608,(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4376,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),(R Z5817 u50 50),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1763,Z7110,Z1763,Z1763⟩,⟨Z2656,Z7827,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z326 71),(R Z4853 u50 50),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1077,Z6735,Z1077,Z1077⟩,⟨Z1954,(R Z7254 u28 28),Z1954,Z1954⟩,(R u116 Z2923 116)⟩,⟨⟨Z493,(R Z5305 u60 60),Z493,Z493⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z6841 u28 28),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2171,(R Z7446 u28 28),Z2171,Z2171⟩,Z3418⟩,⟨⟨Z683,(R Z5626 u50 50),Z683,Z683⟩,⟨Z1582,(R Z6949 u28 28),Z1582,Z1582⟩,⟨Z2401,Z7654,Z2401,Z2401⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4492 u50 50),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z908,(R Z5869 u60 60),Z908,Z908⟩,⟨Z1818,Z7147,Z1818,Z1818⟩,(R u116 (R u84 Z2712 84) 116)⟩,⟨⟨(R u7 Z342 7),(R (R Z4950 u26 26) u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),Z6764,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z7284,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3059 121)⟩,⟨⟨Z551,(R (R Z5404 u26 26) u50 50),Z551,Z551⟩,⟨Z1386,Z6862,Z1386,Z1386⟩,⟨(R u107 Z2228 107),Z7474,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3472⟩,⟨⟨(R u7 Z725 7),(R Z5669 u42 42),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1604,(R Z6995 u28 28),Z1604,Z1604⟩,⟨(R u107 Z2446 107),Z7709,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3974,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z783,(R Z5707 u60 60),Z783,Z783⟩,⟨(R u65 Z1689 65),Z7059,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2498,(R Z7754 u28 28),Z2498,Z2498⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4724 u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R u58 Z6333 58),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 Z1861 116),(R Z7192 u28 28),(R u116 Z1861 116),(R u116 Z1861 116)⟩,Z2836⟩,⟨⟨(R u65 Z422 65),(R Z5034 u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1210,Z6794,Z1210,Z1210⟩,⟨Z2053,Z7377,Z2053,Z2053⟩,Z3321⟩,⟨⟨Z591,(R (R Z5497 u50 50) u60 60),Z591,Z591⟩,⟨(R u84 Z1435 84),Z6897,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2277 107),Z7572,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4084 u42 42),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z808,(R (R (R Z5777 u42 42) u50 50) u60 60),Z808,Z808⟩,⟨Z1744,Z7082,Z1744,Z1744⟩,⟨Z2632,Z7790,Z2632,Z2632⟩⟩,⟨⟨Z298,Z4812,Z298,Z298⟩,⟨Z1054,Z6719,Z1054,Z1054⟩,⟨Z1920,Z7231,Z1920,Z1920⟩,Z2874⟩,⟨⟨Z481,Z5234,Z481,Z481⟩,⟨(R u121 Z1270 121),(R Z6819 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2080,Z7423,Z2080,Z2080⟩,Z3373⟩,⟨⟨Z649,(R Z5566 u50 50),Z649,Z649⟩,⟨(R (R Z1496 u94 94) u125 125),Z6928,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),Z7623,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4412,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z888 u20 20) u26 26) u50 50),(R Z5839 u50 50),(R (R (R Z888 u20 20) u26 26) u50 50),(R (R (R Z888 u20 20) u26 26) u50 50)⟩,⟨Z1771,Z7121,Z1771,Z1771⟩,(R u116 Z2694 116)⟩,⟨⟨(R u71 Z330 71),(R (R Z4866 u42 42) u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1103,Z6741,Z1103,Z1103⟩,⟨Z1963,Z7265,Z1963,Z1963⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z519 u43 43),(R (R Z5325 u26 26) u60 60),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1341,(R Z6845 u28 28),Z1341,Z1341⟩,⟨(R u110 Z2180 110),(R Z7452 u28 28),(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3427⟩,⟨⟨(R u110 Z693 110),(R (R Z5641 u50 50) u60 60),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1586,Z6964,Z1586,Z1586⟩,⟨(R u107 Z2428 107),Z7669,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3764⟩⟩,⟨⟨⟨Z159,(R Z4560 u42 42),Z159,Z159⟩,⟨Z928,(R u58 Z5961 58),Z928,Z928⟩,⟨Z1823,Z7152,Z1823,Z1823⟩,(R (R (R Z2740 u49 49) u54 54) u61 61)⟩,⟨⟨(R u71 Z362 71),Z4965,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),Z6772,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),Z7295,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨Z561,(R (R Z5415 u26 26) u60 60),Z561,Z561⟩,⟨Z1391,Z6866,Z1391,Z1391⟩,⟨(R u107 Z2236 107),Z7503,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3498⟩,⟨⟨(R u71 Z740 71),(R Z5687 u50 50),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7000 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2461,Z7723,Z2461,Z2461⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4002,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z791,(R Z5732 u50 50),Z791,Z791⟩,⟨(R u65 Z1698 65),Z7064,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),(R Z7760 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z269,(R Z4741 u42 42),Z269,Z269⟩,⟨(R u116 (R u84 Z1011 84) 116),(R u58 Z6497 58),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1871,Z7198,Z1871,Z1871⟩,Z2853⟩,⟨⟨(R u65 Z431 65),(R (R Z5045 u50 50) u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1219 84),Z6801,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2061,Z7399,Z2061,Z2061⟩,Z3328⟩,⟨⟨Z597,(R Z5506 u60 60),Z597,Z597⟩,⟨(R u84 Z1440 84),Z6909,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2284,(R Z7590 u28 28),Z2284,Z2284⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4306 u26 26) u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R (R Z5781 u42 42) u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1754,Z7092,Z1754,Z1754⟩,⟨(R u116 Z2642 116),Z7799,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4832 u50 50),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1064,Z6724,Z1064,Z1064⟩,⟨Z1924,Z7243,Z1924,Z1924⟩,Z2878⟩,⟨⟨Z485,(R Z5258 u42 42),Z485,Z485⟩,⟨(R u121 Z1277 121),(R Z6829 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),Z7435,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3384⟩,⟨⟨Z653,(R Z5584 u60 60),Z653,Z653⟩,⟨Z1554,(R Z6936 u28 28),Z1554,Z1554⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7639,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4462 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z899,(R Z5852 u60 60),Z899,Z899⟩,⟨Z1792,(R Z7129 u28 28),Z1792,Z1792⟩,(R u116 (R u84 Z2702 84) 116)⟩,⟨⟨Z334,Z4888,Z334,Z334⟩,⟨(R Z1123 u94 94),Z6747,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1981 7),Z7269,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u107 Z532 107),(R (R Z5361 u26 26) u60 60),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1370,Z6851,Z1370,Z1370⟩,⟨(R u107 Z2219 107),Z7458,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3441⟩,⟨⟨(R u7 Z710 7),(R Z5650 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1594,Z6978,Z1594,Z1594⟩,⟨Z2435,(R Z7690 u28 28),Z2435,Z2435⟩,Z3806⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4582 u42 42) u60 60),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z944 84),(R u58 Z6041 58),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1831,Z7157,Z1831,Z1831⟩,Z2758⟩,⟨⟨(R u71 Z366 71),Z4979,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),Z6780,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),Z7300,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z573,(R Z5425 u50 50),Z573,Z573⟩,⟨(R u84 Z1422 84),Z6877,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u107 Z2240 107),Z7518,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3517⟩,⟨⟨(R u71 Z748 71),(R Z5695 u50 50),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1638,Z7027,Z1638,Z1638⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7738 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4022,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z800,(R Z5752 u60 60),Z800,Z800⟩,⟨(R u65 Z1704 65),Z7071,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z7771,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z289,Z4772,Z289,Z289⟩,⟨(R u116 (R u84 Z1016 84) 116),(R u58 Z6597 58),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1898,Z7210,Z1898,Z1898⟩,Z2859⟩,⟨⟨(R Z462 u42 42),(R Z5056 u60 60),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1223,(R Z6808 u28 28),Z1223,Z1223⟩,⟨Z2070,Z7404,Z2070,Z2070⟩,Z3341⟩,⟨⟨Z620,(R Z5515 u50 50),Z620,Z620⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z6913,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨Z2310,(R Z7596 u28 28),Z2310,Z2310⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4342,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R Z5785 u42 42),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1759,Z7102,Z1759,Z1759⟩,⟨(R u116 Z2647 116),Z7812,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4839 u42 42),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1073,Z6731,Z1073,Z1073⟩,⟨Z1937,(R Z7250 u28 28),Z1937,Z1937⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨Z489,(R Z5286 u50 50),Z489,Z489⟩,⟨Z1317,Z6834,Z1317,Z1317⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7440,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3390⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5606 u60 60),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1574,Z6940,Z1574,Z1574⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z7647 u28 28),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4474 u42 42),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z904 84),(R (R Z5862 u50 50) u60 60),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u107 Z1802 107),Z7138,(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u116 (R u84 Z2707 84) 116)⟩,⟨⟨(R u7 Z338 7),(R Z4901 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6756,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1992 7),Z7274,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3055 121)⟩,⟨⟨Z546,(R (R Z5391 u26 26) u50 50),Z546,Z546⟩,⟨Z1378,Z6857,Z1378,Z1378⟩,⟨(R u107 Z2223 107),Z7465,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3447⟩,⟨⟨(R u7 Z719 7),(R Z5657 u50 50),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1600,Z6988,Z1600,Z1600⟩,⟨(R u107 Z2440 107),Z7698,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3824⟩⟩,⟨⟨⟨Z189,(R Z4650 u50 50),Z189,Z189⟩,⟨(R u84 Z950 84),(R u58 Z6133 58),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1844 u52 52),Z7164,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u71 Z370 71),Z4994,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),Z6784,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2035,(R Z7333 u28 28),Z2035,Z2035⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z578,(R Z5437 u50 50),Z578,Z578⟩,⟨Z1426,Z6888,Z1426,Z1426⟩,⟨(R u107 Z2269 107),(R Z7530 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3545⟩,⟨⟨Z758,Z5699,Z758,Z758⟩,⟨(R (R Z1654 u94 94) u128 128),Z7042,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u110 Z2481 110),(R Z7743 u28 28),(R u110 Z2481 110),(R u110 Z2481 110)⟩,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28278 ok28278)
