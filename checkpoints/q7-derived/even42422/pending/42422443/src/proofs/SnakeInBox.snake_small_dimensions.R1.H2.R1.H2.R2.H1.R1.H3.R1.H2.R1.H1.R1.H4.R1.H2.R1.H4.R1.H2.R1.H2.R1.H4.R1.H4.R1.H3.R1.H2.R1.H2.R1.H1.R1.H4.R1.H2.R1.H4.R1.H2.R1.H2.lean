import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s13399 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 118758262407256) (lf 155659) (lf 155659)) (lf 9076653869361651826838) (lf 1974385) (lf 1008885487811231760)) (node (lf 10537246853) (lf 1035941177349128326) (lf 1056879) (lf 136353267253326)) (node (lf 14563844233) (lf 8929206034056095482002) (lf 3375433) (lf 1004410478975811604)) (node (lf 319523) (lf 106390194929471084095537184) (lf 12886237248) (lf 108864268763206))) (node (node (lf 9463472261) (lf 138001394393259) (lf 16309182643) (lf 783712101901647900)) (node (lf 114908697059469) (lf 14698537163) (lf 8658067577) (lf 1135012667535720512)) (node (lf 14698127515) (lf 1761367) (lf 3490135) (lf 14966620252)) (node (lf 12416508041) (lf 1990887) (lf 1008911880586788928) (lf 9002902902068126203924))) (node (node (lf 11208302727) (lf 516155) (lf 16577650871) (lf 9298239962830412316700)) (node (lf 12013707411) (lf 114912858300615) (lf 3285391) (lf 1008926169741606984)) (node (lf 846764701413179532) (lf 12691900407449987498056) (lf 3260781) (lf 1099000917913403462)) (node (lf 96218744414351) (lf 1958119) (lf 1080983768276009050) (lf 945857087824085048))) (node (node (lf 1122437) (lf 581699) (lf 16711884985) (lf 1080959575597318190)) (node (lf 5838921751) (lf 62128917192721) (lf 3506491) (lf 9298276023513268551766)) (node (lf 8191210140627507527822) (lf 1126021967331868826) (lf 3359103) (lf 101166076756024)) (node (lf 925713) (lf 16846250155) (lf 117657408552976) (lf 936857585150722118)))) (node (node (node (node (lf 1597573) (lf 7674674288259443916838) (lf 1597573) (lf 1597573)) (lf 12953526455) (lf 140753663541456) (lf 8855364976076177129488)) (node (lf 5301985295) (lf 48933166964805) (lf 2105583) (lf 136355548954736)) (node (lf 972865490509791368) (lf 16443400389) (lf 3162443) (lf 12819185828)) (node (lf 1400995) (lf 1153045214564909264) (lf 14362894422) (lf 103365100077076))) (node (node (lf 10000375941) (lf 9224227824150619963546) (lf 1675407238955417700) (lf 864776895194464284)) (node (lf 114909770817673) (lf 14027415749) (lf 8657838145) (lf 9150548936441364922432)) (node (lf 14698111115) (lf 135804250415303) (lf 3375457) (lf 1004410480183771174)) (node (lf 1351817) (lf 1925315) (lf 123158389325896) (lf 91270471712806))) (node (node (lf 11208417415) (lf 1564855) (lf 113643749955258445950812216) (lf 131953073193006)) (node (lf 12013756563) (lf 8781650092566125265038) (lf 3440913) (lf 1135030259721961544)) (node (lf 1319067) (lf 15101272279) (lf 3195253) (lf 828739306377379848)) (node (lf 1071961176664260774) (lf 16040911047) (lf 1117024659922944112) (lf 107764757332036))) (node (node (lf 11476770955) (lf 1630403) (lf 16980599027) (lf 9298086850338686091310)) (node (lf 1761431) (lf 16175079633) (lf 3440961) (lf 1004384089891045384)) (node (lf 6509830161) (lf 53332555816989) (lf 13087408144) (lf 111061681406026)) (node (lf 11289920815357025861650) (lf 1639378441600843876) (lf 138548129792016) (lf 1098987171736354886)))) (node (node (node (node (lf 1204363) (lf 7748542339243313807416) (lf 1204363) (lf 1204363)) (lf 1581241) (lf 7718199347) (lf 9150566924451595370512)) (node (lf 13892722831) (lf 48933166964745) (lf 2056431) (lf 927841584031531062)) (node (lf 972878685320413320) (lf 14564237461) (lf 3457359) (lf 12819333284)) (node (lf 10847144907794593103878) (lf 9445746397715736690848) (lf 16913031292) (lf 945846091634065428))) (node (node (lf 13221798021) (lf 139100906021021) (lf 1135043461982863588) (lf 981870486714122268)) (node (lf 936836693155233928) (lf 13960298692) (lf 17249050817) (lf 9298167925027583557696)) (node (lf 103914386186381) (lf 9076798002144061571222) (lf 3490145) (lf 1004410480989077554)) (node (lf 129205167055019) (lf 827461) (lf 1008919577168183374) (lf 108863061000262))) (node (node (lf 9740205138888510980100) (lf 11806492703664705568800) (lf 16712130805) (lf 7896044228741662457902)) (node (lf 151734014066692) (lf 62127843434569) (lf 3391773) (lf 8265105228598277226574)) (node (lf 1826977) (lf 2040025) (lf 3375481) (lf 882795696045457416)) (node (lf 532527) (lf 1974503) (lf 783705504831881232) (lf 115461338726482))) (node (node (lf 13624369291) (lf 11953940559313576148996) (lf 16846315707) (lf 9298239972726016966702)) (node (lf 10134659209) (lf 12470512453668972421186) (lf 3178821) (lf 1004410478170505224)) (node (lf 12953329821) (lf 778331) (lf 1008895936393117712) (lf 11007000668)) (node (lf 1089971177395601554) (lf 16175194347) (lf 864770298124697616) (lf 111061681012810)))) (node (node (node (node (lf 7158066364012550996100) (lf 7748569360841078079544) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1531963) (lf 16577880275) (lf 9150666003643397701648)) (node (lf 7600842263877932630150) (lf 12101460473106039095304) (lf 1958111) (lf 8265006138411358617658)) (node (lf 6107389979) (lf 118761350267028) (lf 3293523) (lf 122608835395654)) (node (lf 15503581351) (lf 1990885) (lf 107215269199936) (lf 7674674278363839266836))) (node (node (lf 4764803079) (lf 1135012671898730652) (lf 7986667575) (lf 8855364982673246896156)) (node (lf 5570207763) (lf 1695823) (lf 17248952545) (lf 1008919572671742024)) (node (lf 720662262378037388) (lf 53332287348809) (lf 3228003) (lf 1004418178778546244)) (node (lf 1053937981793255562) (lf 1876133) (lf 1080981569252753494) (lf 103366442385464))) (node (node (lf 9731907719) (lf 9445602264933595545760) (lf 16712114393) (lf 8265006131814288850990)) (node (lf 10537312389) (lf 62127843434513) (lf 3309863) (lf 9150666037728258162766)) (node (lf 1564823) (lf 51133398212635) (lf 3539321) (lf 90169886736404)) (node (lf 7583834159) (lf 136355549855972) (lf 100065222246416) (lf 891820489365307460))) (node (node (lf 10537246859) (lf 47834058006599) (lf 140754468946164) (lf 131954281152576)) (node (lf 14564139159) (lf 16309215443) (lf 3342661) (lf 12819136652)) (node (lf 1843361) (lf 1827035) (lf 1008913529384468508) (lf 882806691430170680)) (node (lf 135802102669491) (lf 16040943791) (lf 8855301925681393827856) (lf 1098992669294493776))))) (node (node (node (node (node (lf 1106053) (lf 1098997067341004888) (lf 1106053) (lf 1106053)) (lf 9076653868811560468630) (lf 925777) (lf 1080943082922901520)) (node (lf 702640716170477700) (lf 1035945575395639430) (lf 115457138689183988937637950) (lf 131956025983066)) (node (lf 14563942537) (lf 14564352197) (lf 3424585) (lf 1004411578487455764)) (node (lf 417827) (lf 106390194929471084095471648) (lf 13087801408) (lf 114361826902096))) (node (node (lf 10000343173) (lf 7010609527555859234970) (lf 9224480056519836713138) (lf 8855220867485170778140)) (node (lf 88520417976457) (lf 14698504331) (lf 8658067553) (lf 8265069192104676802624)) (node (lf 12550627475) (lf 48934106587207) (lf 3211609) (lf 134153237725300)) (node (lf 1515687) (lf 1892547) (lf 1080969474624847936) (lf 828753601907589158))) (node (node (lf 13355786375) (lf 516151) (lf 9150697582724241866934) (lf 100067235512366)) (node (lf 14161191059) (lf 114912858267791) (lf 3211529) (lf 1135026961187029064)) (node (lf 270359) (lf 1549291054346977352) (lf 3285391) (lf 122609103241290)) (node (lf 131403384971431) (lf 2023655) (lf 1080987066810892384) (lf 972878685588357176))) (node (node (lf 1187977) (lf 614467) (lf 9445854497302812229816) (lf 1116988373153153070)) (node (lf 1237139) (lf 16174948559) (lf 3522875) (lf 9298239996915272777818)) (node (lf 1318945) (lf 1126021967331803290) (lf 3383707) (lf 12617810060)) (node (lf 7583834129) (lf 15772246187) (lf 123154966773776) (lf 945864784405479494)))) (node (node (node (node (lf 1138823) (lf 7969822200036403380274) (lf 1138823) (lf 1138823)) (lf 12953526455) (lf 1990771) (lf 9150512881256066826256)) (node (lf 9731956875) (lf 40136939708425) (lf 2105567) (lf 138555109113976)) (node (lf 972878685320429716) (lf 14161584277) (lf 3244363) (lf 14966669476)) (node (lf 1466531) (lf 1013431976446263456) (lf 15033983072) (lf 891802896105521172))) (node (node (lf 11074117765) (lf 9224227823600260169882) (lf 16712114419) (lf 7600923335263932383260)) (node (lf 720655664502898824) (lf 14027415693) (lf 17249050873) (lf 9298122889031309770816)) (node (lf 14698373275) (lf 119311441649815) (lf 3408225) (lf 1004418176765280294)) (node (lf 1515657) (lf 1990851) (lf 131952334995528) (lf 101166479605816))) (node (node (lf 13355901063) (lf 1564847) (lf 13872496543863466033208) (lf 136351119769646)) (node (lf 14161436819) (lf 8781650092016033906830) (lf 3457297) (lf 1117024657037197384)) (node (lf 1319063) (lf 16711885015) (lf 3277173) (lf 103363489366024)) (node (lf 1071961176664260750) (lf 16040911015) (lf 7084252365015470014480) (lf 108864268959814))) (node (node (lf 11476787339) (lf 1663171) (lf 16980599019) (lf 9298140893534214635566)) (node (lf 12282159251) (lf 15101206673) (lf 3506497) (lf 105014367420424)) (node (lf 6510092321) (lf 68725718605853) (lf 878307490117713936) (lf 114360216289360)) (node (lf 102816619585683) (lf 1957999) (lf 7084369458605781860368) (lf 936859784173977674)))) (node (node (node (node (lf 1597579) (lf 7969903268128231079992) (lf 1597579) (lf 1597579)) (lf 16711688377) (lf 16577896691) (lf 8855446040869469945872)) (node (lf 11745222795) (lf 44535120437257) (lf 2056415) (lf 1008906378532159542)) (node (lf 1269787) (lf 16443449493) (lf 3490127) (lf 107764958658628)) (node (lf 10847144912192639614982) (lf 106994141370981130044981282) (lf 1080963977066709046) (lf 972867689398337556))) (node (node (lf 7231862348606289805445) (lf 139101174472861) (lf 2023543) (lf 1008892084880998428)) (node (lf 936836693155217544) (lf 114362766885004) (lf 17249018097) (lf 9150666030031676768320)) (node (lf 88521223348365) (lf 9076798002144061472918) (lf 3514795) (lf 1004411580500721714)) (node (lf 129205167022219) (lf 7852564549) (lf 1080977171206242382) (lf 114360619139152))) (node (node (lf 9740205138888510980100) (lf 141300197728417) (lf 16712130777) (lf 864786790799114286)) (node (lf 10537312403) (lf 44535523123217) (lf 3490077) (lf 9298140911126400680014)) (node (lf 1269911) (lf 16711950553) (lf 3424633) (lf 891802895300214792)) (node (lf 385041) (lf 1974501) (lf 8264925050528321617936) (lf 118759873609816))) (node (node (lf 13624500363) (lf 11953940559313576148996) (lf 16846250171) (lf 117659958689846)) (node (lf 12416376981) (lf 12470404365078690807826) (lf 3195205) (lf 1004411577682149384)) (node (lf 15100813469) (lf 778327) (lf 1080953530431176720) (lf 134151425589364)) (node (lf 1089973376418857106) (lf 16175194343) (lf 7600923328666862616592) (lf 1098989370759610442)))) (node (node (node (node (lf 1409359877) (lf 936849883737489464) (lf 1409359877) (lf 1409359877)) (lf 1414197357364863002) (lf 16577880243) (lf 9298239956233342550032)) (node (lf 1187857) (lf 1663051) (lf 1958079) (lf 927847081589669952)) (node (lf 10537361555) (lf 134154915823764) (lf 3359063) (lf 122609103831114)) (node (lf 12282290311) (lf 1876163) (lf 927847087293972544) (lf 7674737328758622568468))) (node (node (lf 4765048839) (lf 138551150198940) (lf 16712130775) (lf 8855401011470265925660)) (node (lf 5570453523) (lf 44535523139655) (lf 17248952513) (lf 1080977167783411784)) (node (lf 846764701413228692) (lf 66526963769431) (lf 3260771) (lf 122608700588100)) (node (lf 1053944578863022218) (lf 15369543845) (lf 1080981571400237142) (lf 891813892295540792))) (node (node (lf 1122439) (lf 1153027620231151776) (lf 16712114361) (lf 9150449847353957941294)) (node (lf 1286293) (lf 62128917192777) (lf 3162419) (lf 9298140915524447191126)) (node (lf 1826967) (lf 120410684874907) (lf 3187075) (lf 103364026269716)) (node (lf 7583686673) (lf 1925227) (lf 105562780467216) (lf 936856485639094340))) (node (node (lf 86321394720901) (lf 98531217785703672605851654) (lf 1153060609606975676) (lf 136352327729216)) (node (lf 10805747849) (lf 16309248211) (lf 3162439) (lf 14966620300)) (node (lf 12953329809) (lf 1827031) (lf 11678277678) (lf 891813890684928056)) (node (lf 7010591510958326464662) (lf 16040911023) (lf 9150449830861283524624) (lf 972892979239518290))))) (node (node (node (node (node (lf 1138821) (lf 134151425392732) (lf 1138821) (lf 1138821)) (lf 1515577) (lf 16175194321) (lf 1116971880478736400)) (node (lf 1171471) (lf 8486466157489704943750) (lf 2105595) (lf 131956428636256)) (node (lf 14564139169) (lf 16443449555) (lf 3457353) (lf 105014501867558)) (node (lf 1351843) (lf 106390194929471083827036192) (lf 1597512) (lf 747687708029403156))) (node (node (lf 11074084997) (lf 9224227824150620029098) (lf 2007157) (lf 131951865233436)) (node (lf 114908697043081) (lf 15772246155) (lf 8658034785) (lf 9150512907644345892928)) (node (lf 14698111123) (lf 103367511432038939215052822) (lf 3277145) (lf 134155385208948)) (node (lf 1368201) (lf 1892515) (lf 1080971125838446656) (lf 103365234425894))) (node (node (lf 11208351879) (lf 1581247) (lf 66528305946681) (lf 105564793733166)) (node (lf 12013723795) (lf 8781650092566125297862) (lf 3293449) (lf 1080987063388209224)) (node (lf 188431) (lf 1777879) (lf 3482023) (lf 122609505894480)) (node (lf 131403384971407) (lf 1892551) (lf 1080987068958376032) (lf 101166076362808))) (node (node (lf 9597722763) (lf 680003) (lf 8389615675) (lf 1135002771931070510)) (node (lf 1237127) (lf 14027448465) (lf 3350935) (lf 9298240000213807661152)) (node (lf 4362346525) (lf 9224371956382669815962) (lf 3506559) (lf 107763146522692)) (node (lf 1466419) (lf 1126030764498567338) (lf 131951059927056) (lf 972886382169751622)))) (node (node (node (node (lf 1204359) (lf 7453376419664914595896) (lf 1204359) (lf 1204359)) (lf 1515703) (lf 7852679251) (lf 9298086833846011674640)) (node (lf 9731956871) (lf 48933703852103) (lf 2105535) (lf 7084387493895012302902)) (node (lf 972878684649324680) (lf 16443400341) (lf 3359055) (lf 122607493218354)) (node (lf 125355399856260) (lf 1153045214564909216) (lf 16107462768) (lf 909817294615035924))) (node (node (lf 13221601413) (lf 106115557187741) (lf 16980549875) (lf 8265006121918684200988)) (node (lf 936828446616682632) (lf 13624713357) (lf 17249050865) (lf 8265123235300205346880)) (node (lf 1279072873855819802) (lf 9076798002144061571270) (lf 3440993) (lf 122606687322150)) (node (lf 101166211170440) (lf 8929278100447367282850) (lf 131954482479176) (lf 12617859236))) (node (node (lf 13356032135) (lf 4362543137) (lf 13872528070710259286072) (lf 6863008546213539004462)) (node (lf 7748434236364146507923) (lf 1712209) (lf 3277077) (lf 1135039055815114824)) (node (lf 1319055) (lf 16711950553) (lf 3309941) (lf 93469495328776)) (node (lf 1071961176664227982) (lf 16577781927) (lf 95667175669776) (lf 111063292215370))) (node (node (lf 13624270987) (lf 1728707) (lf 16980598971) (lf 8855446057362144362542)) (node (lf 12282159239) (lf 16174948497) (lf 3522881) (lf 122606553464840)) (node (lf 1319069) (lf 68725987057693) (lf 107212047974416) (lf 115459727917138)) (node (lf 133603213598867) (lf 7584211023) (lf 819734301850910736) (lf 945866983428735050)))) (node (node (node (node (lf 1335443) (lf 909828285973217336) (lf 1335443) (lf 1335443)) (lf 16711688377) (lf 16846332147) (lf 9150593946049359642640)) (node (lf 11745222791) (lf 48933166948361) (lf 2023663) (lf 8265069186607118663734)) (node (lf 3959660571) (lf 16443285653) (lf 3162451) (lf 122608701177924)) (node (lf 12282355879) (lf 1892581) (lf 1080971125167358006) (lf 90169886343188))) (node (node (lf 1105927) (lf 105565801365660) (lf 8121147479) (lf 1080949679992668188)) (node (lf 1204243) (lf 13960298636) (lf 17249018081) (lf 9298239982621621616704)) (node (lf 103914654638221) (lf 9076798001593970114710) (lf 3539297) (lf 134155385405556)) (node (lf 837765199679471754) (lf 2007269) (lf 1080977173353726030) (lf 118758665650264))) (node (node (lf 1188989884648439812) (lf 869299194305118368) (lf 16712130745) (lf 7600923345159537033262)) (node (lf 1220755) (lf 62128917192783) (lf 3490079) (lf 8855446074954330406990)) (node (lf 1269903) (lf 51133398278219) (lf 3449251) (lf 936838891574001672)) (node (lf 925743) (lf 2040037) (lf 8855220860888101011472) (lf 12617810012))) (node (node (lf 86321394720907) (lf 1459221259480481796) (lf 16846119099) (lf 12885491776)) (node (lf 14563860629) (lf 12470512453668770955282) (lf 3260741) (lf 122604674056200)) (node (lf 1319057) (lf 778319) (lf 1080971122617221136) (lf 103365234229286)) (node (lf 31339772796967) (lf 16175194319) (lf 7896071233846752313360) (lf 945870281963618384)))) (node (node (node (lf 4630585349) (lf 103916399648939) (lf 16846315731) (lf 95667980976156)) (node (lf 5435957257) (lf 12175328519692063694914) (lf 9445859000902036996286) (lf 1008911876090298432)) (node (lf 10537361547) (lf 134154513055892) (lf 3424599) (lf 122609640702034)) (node (lf 8486322024707295297670) (lf 1876131) (lf 927848738507571264) (lf 7969885233938512265236))) (node (node (lf 9597689991) (lf 138551351550108) (lf 16712130743) (lf 8855419025868775440412)) (node (lf 10134659219) (lf 100949364644900102929465358) (lf 17248821441) (lf 1117005965339246664)) (node (lf 846764701413228684) (lf 66526426882121) (lf 3309923) (lf 1004418178912763974)) (node (lf 8633913991695749628042) (lf 1892455) (lf 1117010368419266646) (lf 909828290805055544))) (node (node (lf 9731907717) (lf 1153027620231119008) (lf 17249018073) (lf 927837185985019950)) (node (lf 1220741) (lf 53331750363153) (lf 3195187) (lf 8855446079352376918102)) (node (lf 1564815) (lf 1126021967331868874) (lf 3219847) (lf 91270472106022)) (node (lf 532497) (lf 876619) (lf 9664266256) (lf 972885282658123844))) (node (node (lf 9731940485) (lf 98531217821732469624815622) (lf 140754468946108) (lf 16107044936)) (node (lf 14563942549) (lf 14698569875) (lf 3260743) (lf 14966423644)) (node (lf 15100813457) (lf 1827023) (lf 13087653934) (lf 936849886958714936)) (node (lf 9076653869361651925158) (lf 16040714415) (lf 9298023783451228373008) (lf 115459727523922))))) (node (node (node (node (node (lf 1204357) (lf 7453313359374526644262) (lf 1204357) (lf 1204357)) (lf 66524816023607) (lf 17248952529) (lf 8265069165716397735952)) (node (lf 5301739535) (lf 44535120453701) (lf 2105591) (lf 136354475212896)) (node (lf 828750302433935496) (lf 14564352149) (lf 3490121) (lf 122606687911974)) (node (lf 1368227) (lf 123709622460577) (lf 13826023502) (lf 828752501322219540))) (node (node (lf 13221568645) (lf 9224227824150620029082) (lf 13724936103172250681444) (lf 8855256896282189807644)) (node (lf 114909770817677) (lf 8634058124478159274122) (lf 8658034753) (lf 8265105220901695832128)) (node (lf 12550627467) (lf 119311441748167) (lf 3318163) (lf 105014770319398)) (node (lf 1515685) (lf 1990891) (lf 117660831105096) (lf 972868789983707174))) (node (node (lf 13355835527) (lf 1564859) (lf 13872528070710259515480) (lf 123156980039726)) (node (lf 14161207443) (lf 8781650092566125297806) (lf 3326217) (lf 1117015860944044104)) (node (lf 86441664369572614215221262) (lf 136904298930391) (lf 3178869) (lf 90169349832712)) (node (lf 855780147877691534) (lf 1892519) (lf 1117015865977405536) (lf 1098979475154960440))) (node (node (lf 10403029131) (lf 1614019) (lf 8255135803) (lf 9150512897748741242926)) (node (lf 1499287) (lf 132505178595473) (lf 3375425) (lf 9298276029010826690656)) (node (lf 6509830173) (lf 68725987057755) (lf 10939924496) (lf 108862658150470)) (node (lf 11289920813158002606098) (lf 1024113) (lf 136349106503696) (lf 108862657757254)))) (node (node (node (node (lf 1335431) (lf 7674737348549831868472) (lf 1335431) (lf 1335431)) (lf 16711622839) (lf 7852679219) (lf 8265105194513416765456)) (node (lf 11745239183) (lf 44535120453641) (lf 2056439) (lf 9298023804341949300790)) (node (lf 972878685320429704) (lf 16443449541) (lf 3440975) (lf 122607895871544)) (node (lf 1368103) (lf 1153045214564843680) (lf 16107724912) (lf 936838892379308052))) (node (node (lf 11074183301) (lf 139101174472891) (lf 16712114405) (lf 9298023790048298139676)) (node (lf 936836693155233932) (lf 14027366541) (lf 17249050849) (lf 9298140903429819285568)) (node (lf 86322065875085) (lf 8191327264458147414166) (lf 3473761) (lf 1099000915765919782)) (node (lf 102816082649227) (lf 958565) (lf 136352529055816) (lf 107763549372484))) (node (node (lf 1122313) (lf 8657575993) (lf 13872528070710125068344) (lf 7084369475098456277038)) (node (lf 1220629) (lf 53331750412361) (lf 3326229) (lf 1135043453861691464)) (node (lf 1564833) (lf 1843417) (lf 3252619) (lf 103365099978760)) (node (lf 8781505959233624260750) (lf 15503777959) (lf 7084333429808762830864) (lf 114361827098704))) (node (node (lf 11476885643) (lf 1459205866317692932) (lf 16846315739) (lf 9298167915131978907694)) (node (lf 14429905047) (lf 1080987069898670224) (lf 3547567) (lf 1004393985495842824)) (node (lf 10805813393) (lf 794719) (lf 927831143100301328) (lf 118758262800472)) (node (lf 1089973376620322978) (lf 7449731119) (lf 9150422809263519252496) (lf 972888581193007178)))) (node (node (node (node (lf 1597587) (lf 9002920936257845018680) (lf 1597587) (lf 1597587)) (lf 2039993) (lf 16443662515) (lf 9298167898639304491024)) (node (lf 13892968591) (lf 48933703852041) (lf 2023647) (lf 8855446061760190873654)) (node (lf 6107144219) (lf 134154915823812) (lf 3277139) (lf 108864470286406)) (node (lf 11745419399) (lf 1925349) (lf 105564055601216) (lf 1098968478964940820))) (node (node (lf 2617319431) (lf 138551351550138) (lf 8121147447) (lf 1134992876326420508)) (node (lf 3422724115) (lf 13557596300) (lf 17249018049) (lf 963883575726948424)) (node (lf 103914386137229) (lf 1777753) (lf 3162467) (lf 1004411581708681284)) (node (lf 1053944579064422562) (lf 1876165) (lf 1008923977362178134) (lf 972875387053473842))) (node (node (lf 1188989885118226436) (lf 1153027620231151800) (lf 17249018101) (lf 7896071250339426730030)) (node (lf 10537312403) (lf 53331750412305) (lf 3211559) (lf 9150593980134220103758)) (node (lf 1237135) (lf 67626206978123) (lf 3506553) (lf 972867688593031176)) (node (lf 4362461201) (lf 2040049) (lf 9150368766067990708240) (lf 134153036398708))) (node (node (lf 9731940491) (lf 1630279) (lf 8389566557) (lf 123158187999296)) (node (lf 14563860617) (lf 14698602707) (lf 3293509) (lf 1099000913752653832)) (node (lf 1581217) (lf 1843423) (lf 981891931620196380) (lf 12617859212)) (node (lf 93696104730989123407855638) (lf 16175194287) (lf 8265006115321614434320) (lf 114360215896144)))) (node (node (node (lf 4630683653) (lf 103916399583387) (lf 16846315699) (lf 6715398554930970476572)) (node (lf 10035389081661512728584) (lf 12175328519691862294538) (lf 2105473) (lf 1080969471201968192)) (node (lf 12550643867) (lf 134154915709076) (lf 3473751) (lf 122610043355224)) (node (lf 1368229) (lf 1925351) (lf 963875884313002048) (lf 891794096254402580))) (node (node (lf 10134560903) (lf 532543) (lf 16577880247) (lf 8855446047466539712540)) (node (lf 10403094675) (lf 100949364644900102929432590) (lf 3187075) (lf 1135024762163740744)) (node (lf 846763051944411276) (lf 66526963769417) (lf 3178861) (lf 122608834805830)) (node (lf 1433647) (lf 6912794663) (lf 1008926176385433690) (lf 936849888569327672))) (node (node (lf 9731907717) (lf 565315) (lf 17249018041) (lf 1008901980485648430)) (node (lf 10537312389) (lf 62127843385361) (lf 3359031) (lf 9298167937122211463254)) (node (lf 1826959) (lf 999919527894007962) (lf 3416479) (lf 11409850508)) (node (lf 925761) (lf 16040943787) (lf 113259361976336) (lf 909835987386449990))) (node (node (lf 10537279629) (lf 1035945575865442498) (lf 1056887) (lf 16643981384)) (node (lf 12416360585) (lf 16309182611) (lf 3293511) (lf 122606553563156)) (node (lf 15101075617) (lf 53332555800657) (lf 13087719478) (lf 107764757135428)) (node (lf 9076653869361651925142) (lf 8855513644349823500462) (lf 927820693310603280) (lf 1098993768806121554))))))
set_option maxRecDepth 524288 in
private def p13399 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15162a282ed0d0d20be1bd882e871f12e41c745058a0a14ba343c5e70d0e216e0ee867a8d17036406980188d0f21f42a2455d8a3a0c922a2c6890a8a08bc03f81d510b5151634481e10bcd120e43781ca81bf020406f8138845f1a2c444822f0d0e12bc2a2422f8d1608bc2ae8689095a120a2aec55d045f1a2c117867b111a1a24256888905da21240e8864a845f1a2c4468689095a2224117817b10a212b417684091092069c1f881b70f6522360ef867b111a119a1fcc1c7039a0fe40dd488d8d1612c4445c1df0cf522262f3868b03c21a2425681dd08ce19ea443c06302ea20dc442c157020d220e1748848910305e41c6487f81120afa345c68b047a0f9c344887d8976119a43dc47506c9119e0bb846690f3018c0564877867209e421c80e10649216e325883d811e20de03181750155208607381fe903b12e42a24681897a05fc233467f800e07c22b2c471024607b4115456382560d8a233c21110a1046608c84670435120e241867e83f707ac0fd438f82e60e3a2b0c12106c5157616d867e8ab705b406d81388aab023c0e5454f88d604b20f4c84f03d1152e08a812c8a8b05f4175838e8a8709e414c453d87ee072a29ac3fd0395120e16684828a670d3c1c6448385b60b3c34488370d010976122825c807f0354085403d807a00fc0b04147828e120a295c3f50591149e03c80188a270fdc0e444e389c614d2097c029025d097e124885a80a3097c0284429875e10a2279c18b104113be12f84f28707097c295437589761022178c021107907a61b78382832706040c94191830206420c1c18303d109ee11f881c84a308fc128427584be09d2130c26104f5099613282f085e7099417942bd86ea0af2276c4ef09d9138e27784e2828f14cc0a344d38a66134a283c5330a2513962998506898f139426345198a4e1462288c5450a2114162a285048a3b155428e45038aaa140a29cc5630a71146e2b1851a8a1b158c28644df8ac6137a29dc5430a9514962a185248a17153c28545238aba148a26ac55b09a914562ad85148907159424145398ac2120a1c9c53b072514de29c839289ab14dc1c943738a7a0e4a0a3c4d5028d086e120821a864b0dcc19242bf86ea0afa14fc263053d0a76131829c85eb099417a438186de0e02436c16b10d90966122825884bb05fc12e485386f6214a430c18910c1090e2108242899b097c266487582e60e3213ec26104f920d612588348393092c0e441cf8496073a165c37d059506d60c481b4837306240dc41b7831206da1aec37906b90a9e13582a6858b0df416242c986fa0b220fec24903f90806124820084070924101422b848e08aa112c2470449088e1238222833b061c0ce41bb831206ea0f8c18b03e10c061368300850709a4141433586f60cd2199c37b06650cc61bd833083f709240fd41ff849207fa0f7c18b03dd07ce0c581f2850309a4140427f84d209fa196c37b06590cbe1bd832e84af091412b4255848a09521b2c37906c90d861bc836086bf0de41af436386f20d8a1c5c37707150e261bb8388871f0ddc1c7428584d20a1242bc18910ad09c60b882709097062c425483b849220ea290c5330a4121ce0ba80b090e305c412d4285809a0f3c142486f812a024c00c427384be09ca436c36f09520e02435c175020d0e161b7838490d30fcc1f883ac90cf092407381fa90cb14b42a9c5550aa5218e243848f08f1218613583e30759089e1238226879b05240a9810687970f341e5849c83cf060c0f3485f82da041a12cc4b104b1131629384c490bb05d4087485b81ce080242cc269078a0a02114c2470451215e1f180730375073612581cc90ab09140b8825487f70fec1fc83ac84bb12f412e485381d20cc22afc247082a105c11544f78292054c084402b830a00aa279c3b104e9133e29384f6831b05240a9810e805700ac0c6445f89ca133a22ac4bd02fe096a138c2330962096a088c17b04b502ce22a845f093902b6059814d01590436086814b0221090e065830083ef090c0fb4051803a09c402884c3898613ca295c01d04e1134600c811b02c111ae295855f09a111a6235846907592146122825c858f0df404b82c6909f13ac298c5330a61213601480bd003111ce123847307e212721c6c3770719212e21080cb03e10506047817b015504fe09f8149028109f61df803b04f906f603783a507460e7c0de81230031130e2ae84c290930fdc204484780720152422c46d0939210e2568478885311dc214484182da042a097c083025e04cc0b0483f843e058241ec1350146020a260c4c10a9610a241dc44101de07fa07dc0fb01e20582266c3b3003e09d222bc543099911462288457093920e6171883787ea102241ac3f7039920ce034808287230ddc1c8445d87b202fe229845d093902f605f80bd02c1136e26d855b0a8d0b1e1fe82c68397092c0e5483186fa0ff416548238316208a284c37d058d13fe29384fe89f7156c28444bf897e13ea417c0e902c1145e260851687770eec41544d78aba135a0e3c24b038d20b61dc83b70ec920ae0c2818c899714bc2a284ca905305bc03d813881d703b40758018904f0394071801884b7091412d482580b2017c00c48238182105c0f8413d8296054c09e4821818200641d581f2903f12342458045808a01240b0426f84be09ba40ec16b04a1) (ReplayFast.packedGroup 6 0x1d4a148c291052a1f62011c0bd0045186e0b5861a8fbb05e429947578eae1f7414587e490b70a2c3f0451b80720a2c028450184f2150c192851b0a01213e0268858907b150c282c50507091c4e10f806f07f11b8e0b583648d9b059c1b246b582ae209c358c069038d1abe0a681351066071a03ac07510791a5613c832480eb0e6c24884990912023c23c80748157055c055467f811e21ca317c86d109e09ea30dc4a910b609ea23dc17b10a101d611b823d026e04d403a868884130e5c248848904120ee43b187ad076a01a423d81b90386186c31781dd0d2918be24482570cf1186e12b840303be07841f387cf0bfa02944554365867e1c4c1c24357832a0e1a104c3b504110bae21b844c84130ee4248848908f60e641cb8395093612643eb83b70f921d8c3d6887500d206e41fe81c5035608243a783650cfe1ad436681dd05260a2c30d87cf0f96029c42c804b02c21a2409586e305d60d5c3ea43658806077c0f083e70f9e1a842fe82eb05560a54145807f0faa1ac43e987cb0c5e0da413f86af064e04ac1b240438086216233fc4770fa9096e432838484131244244825b10e208240a4817b010619fc113489b811e071a34ac8a31155015e00e84f9098e015a1a6c34d1135199e2488666884f0ebc213448185a61202096c1670259143e0a5850e8c87091c321451f89762142076c0ed0d290e1e073838686930d2428f427b895209ea232c09108c922ce0c58189046e22c611e811f045522be1fc81b4915b0f041e1849c91570ee40d6461380d201940e5460182360afa168c2d10c011826090836081bf05b406f42df87460e6c1ec42db82a6052c09c42d185b60b4416982df0da90b4616d860705a2184a16dc2dd05b60b3c30448a987920a02414c04702c11a560cd8200897b1a8c169869c88931a54169869280eb054c03a416f8676112203ac16f027220a403a882682ff05fc25e838c90eb01a40dd48478912124423c4215896e085203dc16d110e018c03d8075104e041a422c49909160bb4204416582ca152a224c4a508911cb61bb83790d8218c41b686c2879f02e41e74417882e10c2379c01b108d0a161bd837d0509190603481b886af0d5c320435986b21902213c477084d1b9608086f286b31b8c1abc3690dc90a1638382850e31051e1ac8357028d030e1bd837901851c5e39682850e7d1c4e432844c853b0f741aa829c8983130427a445f88be13e2384c37906fa1c1603983e3054d090e1bd83790485030e0618300848709b412146f9895e21d2375c2e9071d08560bb821510a1190e2568844870f083410040a9870e02a4177419180760642082c10501f205822acc1090356042a2a0c46107b113b627685588a7714ec2a044ff8df2229438442758766007c27f84f904e913fe05b845f88be03421e7c35505e9053e32181d70bb100d60ed81e30ca500be01781a502b2053c0d18035020d014e0d2810e806b13fc017824904960f1c0ce800b006a068c0d2819f079e05640a787170e22014c382871280a71bac1d988a9051609cc27c84c700a6026c37c8723826e0a8227fc02f033e1c8c01781a3034a13fa454c01d0dd513fe0ac814f0626043a1b9c4ff06e5229e01c88a704e5133e2678382914f13e42638054879f092412583cf009a0672452c247049614e2382c311021d00be0178704914319e40eb86488e0b1c140d488a09147018c2f248a191421c9e0ac814f020d00be1238705005e092c4158397036e1c9a450c1a70e0914e603481b48a57111410d446585ce14aa120c24108ca14e2300c8a111461ae416c860091470b8416a85fe9143180c35d82d70d89223e0c4818703911b4630782d30da1107e20f888e8a3f05e4074838d0a23121c1994481810e147c28d85110a520afc2408898913f05dc12a44c3806e007402a84c304dd11d6095847506c12276045808d0031226e25a838c913305a416e8384909b05ec109c2130db104b61b6812c8db312dc42846cb80d20624426411782ce045c1b4854f8a9e0e02224c43508911a26123811f02c1182e30586890d960b6435e468985a60b7c36c460b8c32182c16886048ccf121420440df81b6042206bc0df01ae0062164c3fd012e0b220fbc0e103ed198e33182cf0ccd1a1e343860b059e1812343c2dd05ae1af206ac0d501ba006233dc0210105149e1fe85268407071c0ab82028a5f0f840dd411b8a2214ba06bc11b01ae04e2325c0e90665179e1a788748abb21bc0e6435f84da09ac1af454581b604fa293c0970399143e0a980e501c6156c06f852683ef10e40fb403f807e043c08680dd104d00fe02d8061104e00fc00c42f78aba143a150c029010506661778489090a025c15081cd05960d740cc819705ed14d61e7804d05050bde17b8282845f025c29a421b843615140ba85e6843715142f3822f04361a24088867b0d0e0b343254023804600f400c478382aa02c2325c1d10c96023c03180b08ac706e40da83e30ac51a1e343822f0f061f3c44bc3b90055224628d852907091a1e34382ed1121044625d8110912b046c08e8018912703a419b83329123086c344488b8342073210dc21b1115223e20d849c911b05c4444c4bb04b521e6017882a90b713ac29883848d0f179c2a2c85b043705dc2a24115822a119410d4545845e084412a422f8a8a08bc343807f10f1)) (q (ReplayFast.packedGroup 6 0xdc628f814d10690bee23782fa850f1104143414786e2051a1c0c82710d50dbe1d8851a80bf070c02f418b904e043a02bc057070503160c580c486cb1d94145876684b71394270416f894a0cec12d816e864b0c942ef432d85ae1a6a192c2cf0bb9064e01d819285d705ac1c240c5818a0062169c5db0436081c2ec42b3884a111a14cc2d30dad08a60b482288503129c3714229894a0b741b24035806a08a2128c5f10c0607642e84241859e1832115c4bd0bed08a633081d70d3d032617682b2818b126c24c80c50191049e093875483fb141414c41f7894e09420f9c3b70781079600881f282cb0f2413f40ab829602aa0a2c165028a079419d85a682cb05942e341e5867e05120b2c5bd067216ba0a2c5b7067a16a208ac06700ca0582077c49b0932070c0e286ae81db126c24c832d0cde20fa04cc003000a0262058c047050102b621a8279028a0c9202fc3df037100560378160801f21b4244846707ee003c00a81dd03a2173200ac3f702ca1912007c81d07ee12242338015066a003c10681650b4a07941fb85cf07ea195416b8087094a0fc41f9802307d603bc3d88657067e226413c8600801f1224233802300be0fdc2d287b103ca0cfc1fb83f507d6003c08a405f87ee1224233802303a607443ab85eb07ea17cc1f585f1067e022400785f4802b12540ba8063002a22dc10680ed01ce1014058808b03f90056176848907ee05d403183f1105a017c23380b1015a0554011849100fe01f40fb8015045607c40c583ab113907de2488489046a11f202fc05f07ee122423381650c8a07960ee85cc82cb074c0e885da822b173c32a864f03ee11fa02fc3f307ee008c24a817500c6017c44d81ad080a21cc0ab808d011621740fe819c80bf122401183f7041a081408a806307e220b41fa846709220bb40f2805f10e602b411b808d00fe1f3c42c866903ee08a40b2866284530fdc323416589420fac24a827b09d213ac273855309a6059442988930451059630f864d06da0592114c36f094210dc4298241067619420fbc8470cb1045603183f707e220b40ba83f30912119c0118491092a045444d81ad080a1d7c4398157011a022c083819d03ca01f42798820822b086c24483f700c60fc44168467092204540f2c2ed10e602b40aa807f047a08a208ac48908ce08dc0118175041a08140e8806307ea0bb402f8873015a1f3c0aa8157011a022c03f807d0a9619dc01181d107ea0454175816707e20fcc1fa83eb001e07dc0f242eb8b3a0b3c2cc41f7894a165c2cf856b0b3507961d6801901aa0bfc08480cd066e07940fb411583a21a3c08a868c83ef059c25282eb0aae154429884df070207dc1b686aa88ff11fc32b45a58ba6077442d456b867e046a2b2c1490f05005600b80150aca21a22a5c62b0c520b3c316405f905600ac02f80ac88d71094225411586da045427084d30a950cd619a85d703ba196a19ac1d303a217ea096c36d08d604b2196c3df036d0be617c85a503ba15d217cc1df03c215aa101c189030e062c10140ef892a03b441d80ef1152108419a411b859e09e408d838483fb08340fe81070622035417bc26b0561046e08d887e801f0fcc1fa849505f203a41a2832d066621a400782808113022416782f6916f018c073820d10b922d617483909147061c0c281ac91430bb4056489b805621e44434871833a06b2436c023078107f60c3818b03f918261ef864087830f041ec42f9868a0be217dc2fb0c11134641384d0865b09b4134832c8843062c13684210759214e10382ea88ff021c17b444f8312061c44d42f985f2214a225c44f08fe112a011c3d30045219643281d10f61219632981d30be1216e3ab81d30cb1211e32a82cf0ca520b632081b900d620da412c09902c11ec632981dd0ba11b3625286cc8cdf01ac0dc46698cd21994167866e8f5f022417bc0e104f210e417b47578bee1d4e0e885d28ea311341fc46b583aa07842e6446b88d60e0217bc2f7057d152e0b3854a83d312a40f4827a828b051415f46af8e260582265c33f059e186a011c39d004503260648160850f03bc100419185ba12940c842098eae077c0f085da832305a419f83850996027a054c3bf032101d60f8822680471224233807500c61abc104807507721d7c1cd85d507fa070c38981c5076a010c35887670ea620b4143876b0152126c24c8847047a08dc09c81af00451abe03a806304121d4403a83b900420e6c24d84990baa0ff41db81a500861ac438986af0d6a05840e2809310de1ebc3d8867b01a60a1c08587b3069e0bba3edc1df03c217ea3aac123104917562ea81df03c207542e747538ede0a244164751835601d23a6c1af046d1ac63a981df03c217c22fec0670ea10ffe43a822d106501d61cb8395077217f403a83ff01220b941db8397015a02c4320817b0e9a1ecc33c82930f5d19e633c81df03aa194a03ac48908ce082403a85fc8cf319840e8869e8bfb17f42f285fd0912119c0ee86788bfb0ed40ef81e10912211c23383e70bf9113604986b084a3113412844ed8eaa216c3ed444d89da11323ecc48908cd1c4e0aa8713038d04860958121047519262f281d30c910cae025832b05051d5e33c81dd0bc91d4e30181dd0d3d17e633c81d10c91175645085f903a217523a8c131010501d61da807485231d5c14887510512) (q (ReplayFast.packedGroup 6 0x624289411b81ca15ec057812b023615c2095c0e50af602bc17082d90b61046e16a856e815f025c1fe80ae81ff11840d640e58af6223c0c48187038e0534244853281770c9c29a40ad844e088c1f08640802f1b24319836b0d81002607f80e50756005c0f88009028a02ec0568217101502261f7808881cb046c0728008823700241a882de815b0024056841681ff0d4400440ad815a00241eb81dd03be15d2056c24f049a02b4004826d0662018c16f835307ae114c18c83570596023c43982cd03be16d40a285950b8a0e0c2dd40ad801203fc426858303be02b207fc0090ada064c056c3d70b59004e21e82008013086c00480ff0b110026095811b06be02b40098267001209ac0b58083056d05ae095816b02d2082c212816f040a08cc0ee858282d715a4056c35f015a04ac08dc46f0b1502b62c28171028a129417585290a1a14b428e811b0afa0b2c2c380ad07da163c17682f6823705ac252814504d2046c2c3846503b10d36258847a825704ac2c8420b81b6099c136831c8257082c095831983a215f2095c00f07560e6c2188319025607741a6412b80260ea4133826b04da0c7406d8481025606ec1ae434d828a086c2c585690c5e023c20982070afd0c66133826d069e0c5a167c06310d5046e1f7811a84e30b3c2a140ff868a03fa0a2c33701fe0c6419b814504e2162a0a2c14504da0cdc133831707560e6c0bc834d071a10c218cc585067216220c9c1e302e103960d280e481ff09a4136832e81770c6405d80ff0f8502ee0c982df0176069420c40bb863209a413687fb01761f9220cc3190f4d064e0fa831905be06943d340bb8176137426b8192863306a416f40ff85be099c13680ff0631105e10a858287f3116c20b43a388d60bba096c4a302590b7e2c282df0736002441542df84d2099c14841d983b2163a138c4b511010966247848508c5064e1df81928427081c10d420b87360e8c1ec887d0b0505c60b8858302f6084c43e82de83ff05dc10580e7083207fa0b8c58307f209c4108817104aa0eac1cd826704d609b412c843108760c7212cc1710db108ce0b8823304b110ee09b82b687f30fe4009800901050d7e133826b08750d76135826d06be0d740aa84910395126e22a82ee890712c4233448189020dac1b685be890315e41b38576865f03a4197447f8972220a237c4af0fb90bde13382f688d705e41a642cb87fa0b2a234c27910ee0ce424042cb84d209ac04b82ca88770b34158443782da1a22217c2e5109d10ae13d84e90aa611ac18e441d822a209220cc48710a11056309867a873b05b408e810a834306843ed839c8307103c0c143f5811e0732173c09107ea0b9c284433181d210ec1a5833082ff0d3c0bf438d895e0e32160c2c1109d094612884fc882706540e640e5887a0392208c211113d0eee00f845e8707224443b41e789720ba420441cf8976095a00ac1b500d6005205dc0bb03cd02be0c481ce80ab0fbc3d7403980720154166849902be122c1bb815106fa0eec15680af07050eee3a181290e7e015415d83bb059a1264245837d0812100c35d43bb80aa1c84094873f051e10421c1c40905a101563a2841300731cec39081a90dea00741dd83b1070613e4263803900a9104e15786fc882306a437a412986f60df409443c185760a3419186b680730dec1be803700721c5a1ddc37b06fa0a2c094873e85eb103417a4395885e10ac1d6434382ce153a094c3c504fd0496094812485f305ec12a417d82fa0e2a092c125003104ae095887a853f148c2a4425f8a321532128c5250685079e20881e6841f0f7414f403180620eea06cc34b01b107a60b581e882ff05e41c54045808a06720b9c2210a5d04fe20e8419093904f642c83c50162013441a40fb882a104c24e40f389662122072c20f04bd037e255847881b310ec1994025804a0d3c37c4025869e037c0bf83f901b200940b9847d04a100960c2802501f6016c44a40d98d021bac06f83f902fe05cc1a680e501f6047c11b813f01b2016c17c889481cb037c0bf813d02e60d343758377086e047c344813901ce039407983c1072a21c221bc68101be08dc2a240fb82e60ddc09c80fb020212341c6425189ee04e201ac03504a10b6e1cf839707b105fe06f81550ab504f61a7813c82cb14d40e683fd02c904f60b9834d08d2062416d80d901a610dc06f86eb06ee05fc1c686f9091211bc23f810f027a0fe40c4874d031511fe0e680f305be065c08e446f83120fe4437411d81b2034c125886f023911a6234835308dd11f61dc8878823b058408e868a88df0b6c06c80d30dd6003c44781cb05be21ba234c2db01b2034c06f8173071a12241fc888f09050b6e16d817301be04e421b84f706a6003a16dc17301be04e421b8155039a0b6c0d18106886f037c0b985e7069e036c2ad848905b60554445810a886b223c00c886f008207320e7c187039d0fe61358267056d0fce0738106878306b41e383d881bf0d3c06f439d83ba186206fc6eb02e60ddc0bf838d0df212d406f41a18fb61aca06fc1a105be037c17cc3a5073a0f6206fc0790102209c06f41a1891a121403f8079010210d40d0815307e622cc17c8826834301fc03c83c10d12042c0d083f90ba910d60ab81ab01b6042a1f9c0fb02750f261e883d308d10e460bc8353096a0e421e0c07f025d) (ReplayFast.packedGroup 6 0x88c3ca878b0f0a1e5c3c6825183020efc0854223855a1d62107c1a904461e3a000c4fb0a2a083c00082f284470694111826f03521e543c287930f220906146837f0646094413b414b87820a341bf814b0d71088e1378063076e010c3cd879d0f3e0dfc13681a50356088c1208275006b09741c58389029a122425c81cd006909d611181d7034a0b441e8800f06ea09a434e82070d25090619e817f065e1b42111c60b0446003c20484b9048109be0318043061209bc3ce879b0f4209b4295426f83521e4c1848063035209d4156826e8447182c343822284df1e3c3cb878d051a09b4222826e84eb06a43ac426f85761af2111c2230d8d09b61eb839105a109ae17e8474837b0a7c1a040f188620e840eb80c701e209ac00e81bd0ebd09ae035875e8023075c0d281ab004e0d3c3ee8179091200fc0088202845705fc168421384560b4c109844884d30e1c243843f028e099e1f8840884c30c942f1425f88ea1c12121c10903e1090614c8614846717b416b8690844b0cb42f8415385ba0902085c3af07ba098c1aa840d0a6e0e4c285851704d5031e18d810b018e0c040a9816705460d8a0fac36d06ce18c20a5c38b0712052c2884171829a22120b0c24901ce00720afc8b10449056e10b810c8097101c01c401b8036012a096c01b0259051600d814482a3006c20e413f803610da004c01b001102fe00d80be820b006c08240158036005208ec01b0239045600d8114825f006c09f40fb803603ea022c01b008904a600d88ac821f006c32141098036107a068c01b02e100f600d803c8187006c09740bd80360f2a059c01b016502e600d8472816b006c22e4053803602f201cc01b093900760b0801b807204240ad815100a6006c188810700a6006c181801d03521c7200ec01d016a014c00d830f0916124c23c831102520dec1bc837d06aa1b4c36186db04f21d04381840d079e097c21440b58352006c38d82ad0df5007623b805300360c3c0af401b8036034438a401b8036014c080805300360c4c06180b501860ecc00e818f033e1bb413380b8803b014c00d8307021e1bbc395801d081a08ca087c0c301a209f437640d1877221e400d40b9803a229a05ac7250dee0a2c0cf84c30e5d006e00d831d01a202e408780b502bf06a439240b5803e0dec1bc8261016a0c0420582328173056c0848151020d006e05c801b01a2007c087c1a90dfd006e00d801f003a1ba200dc70100361bc205cc0b901a3043c38a40b9821e014c182871d0dfe02e4068845709ea13ba087c10902b605440d481068187014c094873701860c4c18287030e7a007c05c845f02521c0c00f84ee818704a439b874101860c74381824304ea1cca061c05302520c1c39e840d046604a400e86e480a7043c0d4871f021e06a4094871902be21140eb848b093209ec084815102b6042c42880530186124c0fa8479085a0c541e8803f028e0a9415b806907c907d6084815102b6042c06d84970402122c13681f508c609a411e826e83eb0c3418a882303e909ee087810903521c3a0afc10f00a6057c24c81cd09160544084885100c617520fac37b05121ca4398873903ea0c8c33940538212056c0a88052821f042408740c3876a0e641db80c284df11dc39a410983460422133c2850dda0a2c38a41098356069c133815b02a20a6c084827b0e2904260d3829b0e3e1bb4383826702b6054400e829504de13c425f81290e32042413b830d0e390a6e0d38267061e1c5438386ed02521c6413ec28b098509ee18a810884ef0c8c13e426d86ee0de400b872d06d20d9c31b426b841e000417a426984d20ddc1bd86cf0dc20ce4373426986f609a419f833b0d7d09a61bb837b0dbe0cf43644267834e1c1c134872504ce0604136826a84cf103420782670e3909b61bd837d077a0efc13f871884d7098c1358725075e13542a3842884d70f74134c71b0e121c2a133c2430e1909861dd84cc821f056c0a8810e81870c7c0618316847f04d44194233876611dc26084ee83b70ed41fc41d7810e159c0eb81db0b1a21f42c0422389721f72025c04b105101ce03983e30371086e163884e84170dcc1304187891612240c7802f02c2207c07381670c260672096c3c7030e04b2004c0090739080e004855c824b002409241e9801210d20f1c0091129076600483c8823b002408e418b8012062a0e3c0090701031600480c4824f0024093407b801201ea0c9c00911390616004868a81ab002406a40d78012035a0b8c0090d9505be00483fa82d70024287403f801200fa075c00901d5059e00488268033002400c414780120eb20a2c0090496184c268867a825b002422883e1072903be0b3812c81b303bc06c408986720222095c4a905d5046e1fb841281db12ec42440e580d205ca070c009037e021c43740d987be03b2048c0910a1102be0c281890f59021e2bd80e5010e113c08d814505ae04ac2b940878af6021c2278566810f15ec04385810fb2223a043c0e50af6078c0a2812b010e05a40578185030e062444781c7092a0fac248815502ae080c2c980e1040a081c0d685c9008603642d584690b710386254823f04f607a430d84eb066e141c15f82bd04ee0a6c19983630b72170421c80e1028d051605781870312144c2d940e581ca15ec09585c3089e223c2b8848903c6119c2d0412b830e)))) (q (q (ReplayFast.packedGroup 6 0x44444484bb111a05243b187ad0c12190403481b5106602e4056800703f2090a000c7630166100402687ad00e6190403481b50f9a0f6c1cf83e1034606ac3d2874f006e024404d82e700a21f24157807f04ce20742b187d50f9e12b400b828f052e1f2c3e9827f061e0c0c19087d70fa20ebc23b835507d2000429f4051873e0ec4028828b05260a543e587cf0fa609fc20383290171024602687630f5a190430481ab0e9e01a40da80730166219404887c9005a0abc41982670faa0e3c3e7811f095a027414b87d306220c3c09d87d7029a11dc28481530c2d02461cf828b05260a543e587cf0fa6101c04880b881671d8c02687110f5a1824320839f072e0f8405983d8816b0f142a0406d8f9a0aec3e5401780da005a048c32905c609fa036c1f50cca0744350404d8f5a01cc036809b017a1d3c3b181ad009a0abc3e4809105ce213c1b787ca81231d8c02682af0f921eb432083e1072e0e7c30480bd0e9e1c4403682f90cf202d4067404d817a06b43d687630c121d3c03987cd00da0be43e78091009a213c06387ca819f0a543e940c7857619740e8869a817b018c036c7ad017a06b41e387630c820e5c06387ad017a06b43b18069036a19043a785d510ca01343e782af080e1f2405c829505161f4c03687ca809b0a4c14787c9009a1f2a063c1cf04ae12dc1ec406d865214d2026c02d009a01b205ec7ad0ec601a40da867b023e02f4080816d027502f63d6876300d219ec057816d007d01b63208069073e01b40da4081817a0672038c10301ee0072036c0af0032067409181eb0159010e0e98644807700640c28081027100d60318010804f0b34136401180220f5c0d48035034a00ec01380eb00860e8c3b5404386a2085410280cf007a11342ea403d83ae01ac041401180c6010c157817f03ae004402182af007a0f4401a81a5076e042a035c167108100f602181a9055e1ecc0348035040a069401d80cf076e009c0318013004e20cc0c4803d00b605b40f1813a807b01a44528189040a009c17885fd007a006401f8167060603640718071043a0e9c0f74043802221f401d80cf034a00d4008806303ae0f440d48205076e009c021824b0a260fdc41a820302aa05340ab806b007e0c0c066806d018e0e9c0f681ba818f051c43083e100960ad2036c30f03ae106c4318147036208dc3b140438022010c20284070552069401a806303ae0f4410283b7004e016c036824910ce0e1c084848f028e0f9406381e50369031e0f581b3003101b6008804305d2018c19a81a9006a01b4103814e80db031c2fb85f30b9e17c42f58089067e01b42fa40c783a6196432786550ca611a419f865700db0d143b7404383521d7c03982b48023031c03683b707b20e941d081f3035200d410281a50086009c031805b01d20aa417780e706921f740bc846f002200fc242848d01e103a615a85d50406072442b826b0e09031e03683b707b20e941cf81f3006a08140d2803b019e018c02d814b00e3009c419864110ea05b40b581e30012080c09d8303043a038a036c41100c609141db83d902fa04a41298483006a08141d283a1073e07cc0d2803b019e009c03683ff0bfa072401e815101d203dc038406d806a081412283b707b205f4094825309060f0c1d2839f0076010c013805b024a01b432583a50742033c038c431018d01b607380f700da01c400e4125807e0c0c07382a7024a0d820bec48508cd052e0e485d4821721f4134821305a60b743438233040e0892075c2cd0215004e0eb80eb0402004c24384950811038e07180cc81cf0d3c17782b48027039c009410b80c608aa009c01304020f0c1ec4035835600d415681a90ec100d60d4817d0296069402187bb0f7a1e8c15d8181077e1f1408583370069042e3e287c302160c0c3e0414b835206940a582ad0f8e0c240de414b829605f610587be8297010c0a58817101a201c40a830f0612204c12088108297010c3dd87c502960c3c3e3414b85761f0c01ac2cd006900ee0d481ab0076052c3c383150f8d052e01d81a5035606a4021814b02fa1ef410587991012203c1858181077e206c085881884170abc3b0417d855a0aa43be414b807606ac0d4814b0f0e0c2c3de82ad0379052e01d81ab0352010c3dd878706220c2c3e187c502961f0201ac28d06fe1ae40be803482970aec166814a837b1d7c12f88568077083c1858315062206a4021803b04161dcc02181a9041e0c4418a830b0076082c3b880430352083c1888315061600ec1058767008606a41078311062a0c2c01d820b0eda010c0d4820f06220c54185803b04161dbc02181a9041e0c4418a830b0076082c22281bd0ed20aa43b5420b855e0ab43f987ef0fd61fb43f887df088a06f6191828d06fe10340de84268077083c1858315062206940d4804304ba0abc01d87e9100a1ffc111880280770abc13182510fee20043f387fd0f520aec146840d030200ec1df83dd075e082a128c2af04a21f943f087e3088a100c1ee83af08ee1034213853b07d1094615782510fea1fec20182bb051a111435d83d70d79094613282510f4d09962068355088a0c8c13285150a8e109a12ec20f061606940d4804304ba1dc43ae876d04a21d9a12ec31503521dca111c7f90576052a107c1a9041e0abc3ac420f8352083c1818791008606a40d2820f061e) (ReplayFast.packedGroup 6 0xacc18e4029908608e200ec00d07ae0cd4432800f07a60f4400086670812123425c84ad01760cfc01580290f661ed416e801d047a04dc098802302e2083411b815f03b6212c017831d055a0b14130402f868a006a014c3d707a20f4c0078409097212b4015800d066a219405d833f091a000403486410a7201cc0488723074e086410e801d047a10c405b802302e208141068029058a0d1406285df0996176a014c1570002003439181d70036011c19380cd0075008e0b08105008a06b200ec16d047900660b5885e801b0034426800f00f6006403e887d106e0b6c23e8022803301ec0068001005204dc00c8211011e026c052401980f600a4006821100c6228c0bd807703160cdc0b38001112e06b4233849f069a1a0443e8137048a01fc16680a1003a0b9402981130032066c0908345005e075430e8647022e03bc335402f810e00bc02c86dd014e1a5c02a86d480b302e41a1402f8c7e016431c802f011218ea043c66d0ce203bc311407f82f6091443985650326011406081fe80f7003403d8211110d01f60a081a507e901ee00680630422228c03e8077038d019e1da80fb086100be30f81d50c4d003603f8087001a20dc046808b01aa00ba02ec3650e8d00be0068837011e01fc44381a7042e0b6c011c66f0ebd003603f80230346085c00783f50019008e03f808702ea018c000805d005204dc44b81ad031e00bc03d8197011e03440298555003212542448023001e05bc11a80670abe007c231407b80fe003202ec07f010e018c000810d00f603ac11e823508da017422c80de80bb000411a800f00ba1552075c2cf02b2018c0ba83f3079a0114455802b035901161e3804480ff018c03f88a081d30f4c01540e7815e08da071c6ad0d461a9c34c854304b6046202fc0e500d2017c05f40d9849608bc1fe80e5017d034e06f823c81730d641b683670c7902be1238039017202ba03fc07f05da0f5c067c00f000202d420440b78f261edc4018801016e103c21484db030500f6391803c818f008407b810305c6031a064c865066a0cfc05d4087810e075406440bd87c202f2064c08703a2168a063c5fd02a103160ee81d30caa193c2348656817b08840db40bb90b607743a940b5895a08f2055c6b50c91006e00d8282814f197c0ea86c480b318840ea8634803b029c050801c801b17e40ef80588017002c006405d82ea023c125821f0106007403e805d015502ce18180cd040502be2388146801b000c00640ad8c2a18442fd85ef0232138c095404980921772054c12f063902962aa848908f5028e31281170d05026e2338177010612c411d4091843e04c411c4083837e021c12581af043e059c00e407585de0b443b5406d812e070417782d10f65015e417853480a306bc11a40418bc607843424017843e08d2002c67d03c21772000c00100620104028877700e60ee40d4819f034e20ac43c8003000a001c0dc839f07c21dfc3a5805705160ad43c0885905060b0c14383cd002d015e02880410eee01cc0008031034e015c0e780c910c901660ea864480af0144208867880a301040008031037e1dfc1dc81a9033e20ac43c874b0a4e1dd400188590f020a2c05484d9098a1bcc3ad404d85a601260ee86748083225c00040378e921de4145877a803f03d407e801c802f22bc0dc8227074e07c2000c0af00021d8c3d6806900ae007c00b80370e9d005e000876300a2015c00f8049055e1f24293829505161f4c3e5813d078a09fc17780b1068e005a01bc041006e1d42024c001003e149c3b180510f5a015c1578069037e02f441a8041027a1e943e4874f0f960ec405484cf09b101060aa804d0cf5007e3b180510f5a015c15780690002092c05781c1038601243c480590f92007c020874f052a0a2c3e987cb01760b0442787d10f9a0ae427784f109f60a743ea4059815e00043b187ad00d2070402b81c300821d3c02c8051055e1f241d8824b00921e2400f82e304e6213c27c87cb098e1bca02cc09100af01443b18001011e029402c81cd001e0abc02b874f0f920a5407f87d280b31d8c02880a500ae1d3c15787c90516016202bc76300a2029404d82af0e9e1f241d8805680b310bc3e540518ec61eb403480010f9e0144036852700b219ec01282d1106a0554026400d801a07a202cc00100da01443b187ad00d2023c3a88059039901b60d280518f9e1d8c3d68069000201d429380a300a2199c041813d07a60f44062874f00da02742ff40518002149c02881ad0e9e0a4c14782970f921f2c3e983b70169028e33f800080eb000403a80f301da020c056874f0f9e027430285f1032a068c2f682070f71020e3b180010e9e1f3c149828f0f921f2c15680a280eb1d8c00080ad01660f1c00087630f5a01a435881950346095412b88550292121425b808307b2001c1cb839900ea21d2056c7ad015a0002059c74f0f9e0a4c14787c901661f2a062c3e3054e030c1ad83e310ae030c2108226809301a402482a0818701a41f1885708ea0a9a008c011034a149a051c2c70279016624880af0042028c02c8127018a089a05ec49b0d6102ce156821a815b070443940418042010433d816d0289012603480c302660124068409188221ac2028c6b108aa0b42026c021029a0384069813a806f008433d8167027d005e00781cc800301340598001048a)) (q (ReplayFast.packedGroup 6 0x1c005876f0ec211143b983b5001e075c1ec83c7039a024c01f400b877206a443c810c801300140bc800f000e00340eb80010c261c8c1a7855902ae059c0e6806103460432002c0070006003400281a70346149c03a8007001e00140d181cd0126055c0a681c900021c4c00681d70e4608342ac800b001200b40594009800e003c00281a3039a02542938859000608440d581a70011002e10e81ef074e21d2004c00d05de0b4427686b0800b001c001800d00120014008800b02ee0024002875f000e06b40e083c70006003400082db00ea0f641db80130106037401940138382092c42b81bb106201bc02b40058016003c0038003001a000400281a50042072416d83fe800b00240d683c70002003400780070c261c8c1e6800b08ce05dc0b881d7030e00b4083810d066e12c40018013065608b40028041001a127c0038003002a078416e80a3033213b200ac00d0bca0f9c2f44013801e001c001800d05b601b443a81ca8023069429380748017003400182088013003c00383b90352067c43c81710399001e001800d0155000e001847f0006003400383d707a20f4c0d281ab06e2002441a8093029a0004389800f0016075c00880d70006003400383d107a606940d58371106a055c28980010e26075c030810101c2004c0d8821d028e0bfc0664013846a0002008c003000e069441a8093029a06ac00681d7007d00260008513106a024c0b9852702ae0214007800d0022092c20a87230042038400a82b10ac2101c01c804908660034008800f0a4e002c0eb84150012005415882cd066e013c0098867088207ec065831d084a006c05680190896005c2ab842b03ee1484303860f02861a5200dc1dd01c605a40c8809f0d4a1aa4264850304e100660568017049e09342f185e1107a177a00bc5f70be617d4252850104f2050c0fe4013801a0044007824b0025005606182ff10c1001e43e800307a200340008015000e005c0d381a30ebe20d42938713012602c40b9801900ba012200cc30f0ab600c200bc007002a000c00b81710236006200bc00304960f4c00681d7000203d407e88790ebe06b40cb81c1023a005c00f4019802a000c1eb800f001a05c40e6819f0ec2013400a800307ae003c0b881cd033e1d1c1e68007001a075c00080190036101c187855b005e00c200dc761001a1dac04e82d28033000c1eb800f02e207340cf874704960f4400681d700021d9402e8293065614d43b5885f0052101c0174007800600340eb80070032068c41a8093012a035200cc01500020f4c001800710f21d7c00681d7035a065c06d805101a90056001824b07ae003c1e983d1001a00043098723000e00640d1820d0a26039400d82af0029006e000851301ca149c007800d03ae102424384ad047a08dc0d8821d028e0bec38282b1061e0c0c21140198006000400683d7001e184c391800701d20f440eb81ad02e20f340ca853d00320abc0168409047e061a00cc001001a003c309872303ae006400080e5001a003c30987230496033c00ac4070072004e1a2844301f602a2003c10d034620d40a681570ab1000e1eb800f10fa079c0038003035606941eb81a900261dbc3af8761020603dc00084ff002a08744338022800700d4012803502da000400380030ebe02f43a3800d10fa21941eb800f07a2004c3b7801d01f2006c187855b1086047c11b401b80021d7c05e836509fe0054014811f00350076003803501b6007201ac3d7001e079c00683d710fa0cd4432800f000202ec01a8205047a08d4256810f081210cc166822905021b342e54035800e000c1eb887d00261dbc000875f017a003443281ad068a14d402e830f0063210c11e40298eca0d94149832900961daa001c00707a6069c43c8003003b0f342ad400387ae003c0f380310002069c1e988790e4e0f5c007800d03ae21f4003810d003a00bc01c843308120b3419a80bb094a0cdc43283d1005220ac11e8003050600dc01183f302c60e142968553088e109442140298002069c1e988790e4e0f5c007800d03ae21f4003810d003a00bc01c819f10ca0ca414380370047003416981dd0085007605a800080270034064400787ae003c1e983d1001a000400381a9034a06ac010887d0bfa0cd4011813500b600a40098035055e0ab400e8345058a057400d40138002003407b8335004604d443280210bfa06a402784ff018e01c408a8013071e021405d8191056201cc16987aa805300040068137004206ac0eb807900d5008e0068865000200842fe81a90cf620cc032801d0f6a0cfc05d84b902f222d200ec4ff00e1001e43e801d05d2001c074801d001a0f5c19a8865001e000405d833f0f6a13fc19f8407059a0f4c1e881d7005204d409b8131004605c4102861b0076123c0ec80e6807700e421982290bb500a620383d307a2075c155802f07ca051c07d81091086057c014402f87a60f4424781d9015e08e2003c01d05d2007420383d7001e229400080e5007210cc29c821d043e086400680690e4603a4166833510ca02ec19f8007026a08c403380b7004605c410282290c36176a003c00d07ae0cd405d84a510ca0cfc00e8407001e229400080e5007210cc29c821f0c820e9c034872301d20abc16688331072000c00380990ac621641488105004606b40b18081070a110429683010aa6) (q (ReplayFast.packedGroup 3 0xb2441882a900b90006004800b0ebe001410a8217000e092c000800f07fa149c0d2812d031a09642ad80d2801f00240058005042a000c006800100ea05e41c680250479002e002821706a2002a004c005042e0f54003824b00060034000802b001203641a982ef05a21ecc072805f017e06b438981c500e10026000800d000e00141ea82170056000c10a86b1001e06940cb815b0e4604dc0348613001208bc4548290801f06b42268021007900260068005000e0abc01682ad10660b1c01387b2800b00141a7800d000a05e4007800703ae00240d181cd02ae024c04a80d50ab100260048003001a001434081a102f2) (ReplayFast.packedGroup 0 0x340018007000a08543588009001600041a5835300ea025c2938165034a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13399 : (runProg 6 (evenMask 217) (s13399,get4 s13399 0) p13399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  intro h22 h24 h26 h54 h76 h84 h88 h90 h100 h102 h106 h110 h116 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u86 := (R u22 Z1076 22)
  have u21 := (R u54 (R u24 (R u22 Z1080 22) 24) 54)
  have u18 := (R u54 (R u24 (R u22 Z1089 22) 24) 54)
  have u30 := (R u54 (R u24 (R u22 Z1091 22) 24) 54)
  have u6 := (R u54 (R u24 (R u22 Z1092 22) 24) 54)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s13399 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z7283 u18 18) u110 110),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1392,Z2859,(R Z4864 u100 100)⟩,⟨(R u102 Z291 102),(R Z1814 u100 100),(R u63 Z3234 63),(R (R Z5564 u26 26) u90 90)⟩,⟨(R u76 Z606 76),Z2135,Z3652,Z6132⟩,⟨(R u49 (R u1 Z827 1) 49),Z2477,(R (R Z4378 u26 26) u90 90),(R (R Z6983 u6 6) u30 30)⟩⟩,⟨⟨(R u65 Z62 65),Z1482,(R u113 Z2958 113),(R Z5092 u100 100)⟩,⟨Z383,(R u102 Z1899 102),(R u63 Z3265 63),(R Z5716 u100 100)⟩,⟨(R u79 Z648 79),Z2189,Z3722,(R (R Z6220 u18 18) u110 110)⟩,⟨(R u84 Z1004 84),(R u113 Z2531 113),Z4538,Z7144⟩⟩,⟨⟨(R u65 Z117 65),(R u63 (R u15 Z1569 15) 63),(R u127 Z3063 127),Z5191⟩,⟨(R u65 Z440 65),Z2004,Z3324,(R Z5779 u100 100)⟩,⟨(R Z723 u110 110),(R Z2263 u42 42),Z3814,Z6600⟩,⟨Z1167,(R u116 (R u113 Z2621 113) 116),Z4698,(R Z7232 u18 18)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R u49 (R u1 Z1675 1) 49),(R u116 Z3117 116),(R Z5470 u100 100)⟩,⟨(R u15 Z531 15),Z2050,Z3595,Z5862⟩,⟨(R u79 Z757 79),(R Z2344 u110 110),Z3880,(R (R Z6905 u6 6) u18 18)⟩,⟨(R u24 (R u22 Z1198 22) 24),(R u113 Z2744 113),(R (R Z4820 u26 26) u90 90),(R Z7258 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7336,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z1425 84),(R (R Z2909 u88 88) u118 118),Z4880⟩,⟨(R u15 Z320 15),Z1820,(R u127 Z3250 127),(R (R Z5584 u26 26) u90 90)⟩,⟨(R u76 Z613 76),(R u106 Z2170 106),Z3661,(R (R Z6174 u18 18) u21 21)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z2501 u110 110),(R (R Z4400 u26 26) u90 90),(R (R Z7042 u18 18) u30 30)⟩⟩,⟨⟨(R u65 Z66 65),Z1497,(R (R Z2990 u26 26) u42 42),(R Z5138 u100 100)⟩,⟨Z397,(R u102 Z1951 102),(R u63 Z3274 63),Z5741⟩,⟨(R u79 Z659 79),Z2223,Z3758,Z6256⟩,⟨(R u116 (R u84 Z1012 84) 116),(R u113 Z2535 113),(R Z4576 u100 100),(R (R Z7184 u18 18) u110 110)⟩⟩,⟨⟨(R u65 Z128 65),(R u127 (R u79 Z1598 79) 127),Z3094,(R (R Z5428 u26 26) u90 90)⟩,⟨(R u65 Z449 65),Z2028,Z3394,(R Z5785 u100 100)⟩,⟨(R u79 Z742 79),(R u76 Z2275 76),Z3843,(R Z6719 u6 6)⟩,⟨(R Z1177 u88 88),(R u113 Z2632 113),Z4722,(R (R Z7238 u18 18) u30 30)⟩⟩,⟨⟨(R u65 Z226 65),(R u113 (R u65 Z1701 65) 113),(R u127 Z3151 127),Z5487⟩,⟨(R u79 (R u76 Z545 76) 79),(R u102 Z2070 102),Z3616,Z5960⟩,⟨(R u15 Z767 15),Z2352,(R (R Z3996 u26 26) u90 90),(R (R Z6909 u6 6) u18 18)⟩,⟨(R Z1260 u26 26),(R u54 (R Z2774 u38 38) 54),(R (R Z4825 u26 26) u90 90),(R Z7264 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7661,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u84 (R u76 Z1437 76) 84),(R u49 Z2932 49),Z4896⟩,⟨(R u79 Z335 79),Z1827,(R u127 Z3254 127),(R Z5609 u100 100)⟩,⟨(R u76 Z617 76),(R u106 Z2177 106),Z3684,(R (R Z6190 u18 18) u30 30)⟩,⟨(R Z940 u20 20),Z2505,(R (R Z4420 u26 26) u90 90),(R Z7047 u18 18)⟩⟩,⟨⟨(R u65 Z71 65),Z1536,(R Z3013 u90 90),(R Z5152 u100 100)⟩,⟨(R Z404 u88 88),(R (R (R u102 Z1971 102) u110 110) u118 118),(R u127 Z3294 127),Z5749⟩,⟨Z705,Z2238,Z3762,Z6412⟩,⟨Z1064,(R u54 (R u49 Z2547 49) 54),Z4634,(R (R Z7193 u18 18) u21 21)⟩⟩,⟨⟨(R Z163 u12 12),(R Z1629 u30 30),(R u116 Z3099 116),Z5448⟩,⟨(R (R (R Z483 u12 12) u26 26) u42 42),Z2036,Z3452,Z5824⟩,⟨(R u79 Z746 79),(R u106 (R u76 Z2284 76) 106),Z3858,(R Z6754 u18 18)⟩,⟨(R u24 (R u22 Z1184 22) 24),(R u116 (R u84 Z2680 84) 116),(R Z4803 u100 100),(R (R Z7242 u18 18) u30 30)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1735 u38 38),(R u127 Z3163 127),Z5507⟩,⟨(R u76 Z593 76),(R Z2104 u42 42),Z3632,Z5992⟩,⟨(R u79 Z787 79),(R u63 (R u15 Z2417 15) 63),Z4034,(R (R (R Z6913 u6 6) u18 18) u110 110)⟩,⟨(R Z1285 u90 90),(R u127 Z2834 127),(R Z4849 u100 100),(R (R Z7268 u18 18) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7667,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1447,(R u113 Z2952 113),Z4901⟩,⟨Z349,(R Z1843 u52 52),(R u127 Z3260 127),Z5659⟩,⟨(R u15 Z634 15),(R (R u106 Z2184 106) u110 110),Z3704,(R Z6200 u18 18)⟩,⟨(R u84 Z950 84),(R u113 Z2527 113),(R Z4516 u100 100),Z7111⟩⟩,⟨⟨(R u1 Z92 1),(R Z1550 u86 86),(R u63 Z3037 63),Z5169⟩,⟨(R u1 Z415 1),Z1977,(R u127 Z3298 127),(R Z5764 u100 100)⟩,⟨(R Z719 u110 110),Z2247,Z3769,Z6548⟩,⟨(R Z1072 u86 86),(R u116 (R u113 Z2571 113) 116),Z4682,(R (R Z7227 u18 18) u30 30)⟩⟩,⟨⟨(R u84 Z173 84),Z1655,(R u116 Z3111 116),Z5460⟩,⟨(R u76 Z496 76),Z2040,Z3505,Z5835⟩,⟨(R u79 Z752 79),Z2304,Z3864,(R (R Z6884 u6 6) u18 18)⟩,⟨(R u24 Z1191 24),(R u116 (R Z2694 u100 100) 116),(R (R Z4813 u26 26) u90 90),(R Z7248 u18 18)⟩⟩,⟨⟨(R u102 Z282 102),Z1770,(R (R Z3224 u110 110) u118 118),(R (R Z5539 u26 26) u90 90)⟩,⟨(R u76 Z601 76),(R u106 Z2112 106),Z3641,(R (R Z6034 u6 6) u18 18)⟩,⟨(R u79 (R u76 Z791 76) 79),(R u127 (R u79 Z2443 79) 127),Z4176,(R Z6972 u6 6)⟩,⟨Z1371,(R u127 Z2847 127),Z4856,(R Z7277 u18 18)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7286 u18 18),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1393,(R u54 (R u24 Z2875 24) 54),(R Z4865 u100 100)⟩,⟨(R Z294 u86 86),(R Z1815 u100 100),(R u63 Z3247 63),(R (R Z5578 u26 26) u90 90)⟩,⟨(R u76 Z609 76),(R u106 Z2164 106),Z3654,Z6136⟩,⟨(R u49 (R u1 Z831 1) 49),Z2478,(R (R Z4380 u26 26) u90 90),(R (R Z6985 u6 6) u30 30)⟩⟩,⟨⟨(R u65 Z63 65),Z1494,Z2961,Z5099⟩,⟨Z390,(R u102 Z1906 102),(R u63 Z3267 63),Z5728⟩,⟨(R u79 Z656 79),Z2191,Z3726,(R Z6230 u18 18)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R u113 Z2532 113),Z4542,(R Z7176 u18 18)⟩⟩,⟨⟨(R u65 Z118 65),(R u63 (R u15 Z1572 15) 63),Z3068,(R (R Z5418 u26 26) u90 90)⟩,⟨(R u65 Z441 65),Z2010,Z3352,(R Z5782 u100 100)⟩,⟨(R u15 Z727 15),(R (R Z2264 u12 12) u42 42),Z3823,(R Z6616 u110 110)⟩,⟨Z1168,(R u116 (R u113 Z2622 113) 116),Z4710,(R Z7233 u18 18)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),(R u49 (R u1 Z1678 1) 49),Z3120,(R Z5471 u100 100)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u102 Z2059 102),Z3596,Z5867⟩,⟨Z758,(R Z2345 u110 110),Z3881,(R (R (R Z6906 u6 6) u18 18) u30 30)⟩,⟨(R u24 Z1202 24),(R u113 Z2745 113),(R (R Z4822 u26 26) u90 90),(R Z7259 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7573,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u76 Z1426 76),Z2912,Z4881⟩,⟨(R u79 Z328 79),Z1822,(R u127 Z3251 127),(R (R Z5586 u26 26) u90 90)⟩,⟨(R u76 Z614 76),(R u106 Z2171 106),Z3665,(R (R Z6176 u18 18) u21 21)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z2502 u110 110),(R (R Z4408 u26 26) u90 90),(R Z7044 u18 18)⟩⟩,⟨⟨(R u65 Z67 65),Z1499,(R u106 Z2994 106),Z5140⟩,⟨(R Z400 u88 88),(R u102 Z1954 102),(R u127 Z3291 127),Z5742⟩,⟨(R u79 Z660 79),Z2224,Z3759,Z6272⟩,⟨(R u116 (R u84 Z1016 84) 116),(R u113 Z2537 113),(R Z4578 u100 100),(R (R Z7190 u18 18) u21 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u127 (R u79 Z1599 79) 127),(R Z3095 u52 52),(R (R Z5429 u26 26) u90 90)⟩,⟨(R u65 Z452 65),Z2029,Z3395,(R Z5786 u100 100)⟩,⟨(R u79 Z743 79),(R u76 Z2278 76),Z3847,(R (R Z6720 u6 6) u30 30)⟩,⟨(R Z1179 u88 88),(R u113 Z2633 113),Z4757,(R (R Z7239 u18 18) u30 30)⟩⟩,⟨⟨(R u65 Z232 65),(R u113 (R u65 Z1704 65) 113),(R u127 Z3152 127),Z5502⟩,⟨(R u79 Z550 79),(R u102 Z2071 102),Z3618,(R Z5962 u18 18)⟩,⟨(R u15 Z768 15),Z2358,Z4008,(R (R Z6910 u6 6) u18 18)⟩,⟨Z1273,Z2806,Z4827,(R Z7265 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7662,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u84 Z1438 84),(R u113 Z2940 113),Z4898⟩,⟨(R u79 Z340 79),Z1831,(R u127 Z3255 127),(R Z5613 u100 100)⟩,⟨Z618,(R u106 Z2178 106),Z3686,(R Z6194 u18 18)⟩,⟨(R Z941 u20 20),(R u49 Z2524 49),Z4458,(R Z7048 u18 18)⟩⟩,⟨⟨Z87,Z1542,Z3018,(R Z5153 u100 100)⟩,⟨(R Z405 u88 88),(R (R u102 Z1973 102) u118 118),(R u127 Z3295 127),Z5750⟩,⟨Z708,Z2240,Z3763,Z6416⟩,⟨Z1069,(R u49 Z2549 49),Z4638,(R (R Z7195 u18 18) u21 21)⟩⟩,⟨⟨(R Z164 u20 20),Z1648,(R u116 Z3105 116),(R Z5454 u100 100)⟩,⟨(R u76 Z486 76),Z2037,Z3456,Z5831⟩,⟨(R u79 Z747 79),(R u76 Z2287 76),Z3860,(R Z6755 u18 18)⟩,⟨(R u24 (R u22 Z1185 22) 24),(R u116 (R u84 Z2686 84) 116),Z4809,(R (R Z7243 u18 18) u30 30)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1736 u42 42),(R u127 Z3165 127),(R (R Z5515 u26 26) u90 90)⟩,⟨(R u76 Z594 76),(R Z2105 u42 42),Z3633,Z5996⟩,⟨(R u79 Z788 79),(R u63 (R u15 Z2420 15) 63),Z4038,(R (R Z6916 u6 6) u18 18)⟩,⟨(R Z1286 u90 90),(R u127 Z2837 127),Z4851,(R Z7271 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7669 u110 110),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1471 u21 21) u30 30),(R u113 Z2953 113),Z4902⟩,⟨Z353,Z1871,(R u127 Z3261 127),(R Z5709 u100 100)⟩,⟨(R u79 Z645 79),(R (R u106 Z2185 106) u110 110),Z3716,(R Z6204 u18 18)⟩,⟨(R u84 Z951 84),(R u113 Z2528 113),Z4522,Z7138⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1551 u86 86) u90 90),(R u127 Z3050 127),Z5180⟩,⟨(R u1 Z426 1),Z1978,(R u127 Z3299 127),(R Z5765 u100 100)⟩,⟨(R Z720 u110 110),Z2248,Z3771,(R Z6556 u110 110)⟩,⟨(R Z1074 u86 86),(R u113 Z2577 113),Z4684,(R Z7229 u18 18)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),(R Z1656 u88 88),(R u116 Z3112 116),Z5462⟩,⟨(R u106 (R u76 Z498 76) 106),Z2047,Z3553,Z5856⟩,⟨(R u79 Z753 79),Z2339,Z3866,(R (R Z6890 u6 6) u30 30)⟩,⟨(R u24 Z1192 24),Z2700,(R (R Z4815 u26 26) u90 90),(R Z7250 u18 18)⟩⟩,⟨⟨Z284,Z1788,(R Z3225 u118 118),(R (R Z5540 u26 26) u90 90)⟩,⟨(R u76 Z602 76),(R u106 Z2115 106),Z3642,(R (R Z6036 u6 6) u18 18)⟩,⟨(R u79 Z792 79),(R u127 (R u79 Z2446 79) 127),(R (R Z4314 u26 26) u90 90),(R Z6973 u6 6)⟩,⟨Z1388,(R u127 Z2850 127),Z4857,(R Z7278 u18 18)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7289 u18 18) u110 110),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1394,(R u116 Z2891 116),(R Z4866 u100 100)⟩,⟨Z300,Z1817,(R u127 Z3248 127),(R (R Z5581 u26 26) u90 90)⟩,⟨(R u76 Z610 76),(R u106 Z2165 106),Z3656,(R Z6170 u18 18)⟩,⟨(R u113 (R u65 Z847 65) 113),Z2479,(R (R (R Z4384 u26 26) u90 90) u100 100),(R Z7037 u18 18)⟩⟩,⟨⟨(R u65 Z64 65),Z1495,Z2965,(R (R Z5112 u26 26) u90 90)⟩,⟨Z392,(R u102 Z1907 102),(R u63 Z3270 63),Z5730⟩,⟨(R u79 Z657 79),Z2214,Z3729,(R Z6232 u18 18)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R u113 Z2533 113),Z4544,(R (R Z7177 u18 18) u30 30)⟩⟩,⟨⟨(R u65 Z126 65),(R u127 (R u79 Z1589 79) 127),Z3087,(R (R Z5420 u26 26) u90 90)⟩,⟨(R u65 Z446 65),Z2024,Z3357,(R Z5783 u100 100)⟩,⟨(R u15 Z735 15),(R u106 (R u76 Z2272 76) 106),Z3830,(R Z6640 u110 110)⟩,⟨Z1171,(R u116 (R u113 Z2623 113) 116),Z4712,(R (R Z7234 u18 18) u110 110)⟩⟩,⟨⟨(R u65 Z221 65),(R u49 (R u1 Z1679 1) 49),(R u63 Z3128 63),(R Z5472 u100 100)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u102 Z2060 102),Z3613,Z5870⟩,⟨(R u15 Z761 15),Z2347,Z3885,(R (R Z6907 u6 6) u18 18)⟩,⟨Z1235,(R Z2750 u118 118),(R (R Z4823 u26 26) u90 90),(R Z7260 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7652,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 (R u76 Z1428 76) 84),(R u49 Z2920 49),Z4882⟩,⟨(R u79 Z331 79),Z1823,(R u127 Z3252 127),Z5587⟩,⟨(R u76 Z615 76),(R u106 Z2172 106),Z3680,(R Z6184 u18 18)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z2503 u110 110),(R (R Z4410 u26 26) u90 90),(R Z7045 u18 18)⟩⟩,⟨⟨(R u65 Z68 65),Z1529,(R u106 Z2997 106),Z5144⟩,⟨(R Z402 u88 88),(R u102 Z1957 102),(R u127 Z3292 127),Z5743⟩,⟨(R (R Z695 u6 6) u30 30),Z2236,Z3760,(R Z6280 u110 110)⟩,⟨(R (R u84 Z1017 84) u88 88),(R u113 Z2540 113),(R Z4580 u100 100),(R (R (R Z7191 u18 18) u21 21) u30 30)⟩⟩,⟨⟨(R u65 Z130 65),(R u24 Z1623 24),(R Z3096 u52 52),Z5431⟩,⟨Z455,Z2030,Z3417,(R Z5787 u100 100)⟩,⟨(R u79 Z744 79),(R u106 Z2280 106),Z3848,(R (R Z6749 u18 18) u21 21)⟩,⟨(R Z1180 u88 88),(R u113 Z2635 113),(R (R Z4799 u26 26) u90 90),(R (R Z7240 u18 18) u30 30)⟩⟩,⟨⟨(R u65 Z233 65),(R u113 (R u65 Z1705 65) 113),(R u127 Z3154 127),Z5503⟩,⟨(R u79 Z555 79),(R u102 Z2072 102),Z3619,(R Z5964 u18 18)⟩,⟨(R u79 (R u76 Z785 76) 79),Z2364,(R Z4012 u100 100),(R (R Z6911 u6 6) u18 18)⟩,⟨Z1280,(R u63 Z2814 63),(R Z4828 u100 100),(R Z7266 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7663 u110 110),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u76 Z1439 76),(R u113 Z2943 113),Z4899⟩,⟨(R u79 Z343 79),Z1833,(R u127 Z3257 127),Z5628⟩,⟨(R u15 Z621 15),(R u106 Z2182 106),Z3697,(R Z6196 u18 18)⟩,⟨(R u84 Z948 84),(R u113 Z2525 113),Z4460,(R (R Z7049 u18 18) u110 110)⟩⟩,⟨⟨Z88,(R (R Z1547 u86 86) u90 90),(R u63 Z3024 63),(R Z5154 u100 100)⟩,⟨Z406,(R (R (R u102 Z1974 102) u110 110) u118 118),(R u127 Z3296 127),Z5751⟩,⟨Z711,Z2241,Z3764,(R Z6532 u30 30)⟩,⟨(R Z1070 u86 86),(R u116 (R u113 Z2569 113) 116),Z4640,(R (R Z7197 u18 18) u21 21)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R Z1653 u88 88),(R u116 Z3106 116),Z5456⟩,⟨(R u106 (R u76 Z489 76) 106),Z2038,Z3465,Z5832⟩,⟨(R u79 Z748 79),Z2300,Z3861,(R Z6757 u18 18)⟩,⟨(R u24 (R u22 Z1186 22) 24),(R u116 (R u84 Z2688 84) 116),Z4810,(R (R (R Z7244 u18 18) u30 30) u110 110)⟩⟩,⟨⟨Z275,(R (R Z1737 u38 38) u42 42),(R u127 Z3166 127),(R (R (R Z5532 u26 26) u90 90) u100 100)⟩,⟨(R u76 Z595 76),(R Z2108 u42 42),Z3637,(R Z6016 u110 110)⟩,⟨(R u79 (R u76 Z789 76) 79),(R u63 (R u15 Z2421 15) 63),Z4040,(R (R Z6921 u6 6) u30 30)⟩,⟨Z1343,(R u127 Z2840 127),Z4853,(R Z7272 u18 18)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1478,(R u113 Z2955 113),(R (R Z5088 u26 26) u90 90)⟩,⟨(R u24 Z372 24),(R Z1892 u38 38),(R u127 Z3263 127),(R Z5713 u100 100)⟩,⟨(R u79 Z646 79),(R (R u106 Z2187 106) u110 110),Z3719,(R Z6212 u18 18)⟩,⟨Z969,(R u113 Z2529 113),Z4524,Z7140⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1552 u86 86) u90 90),(R u127 Z3051 127),Z5184⟩,⟨(R u65 Z434 65),Z2001,(R u127 Z3300 127),(R Z5766 u100 100)⟩,⟨(R Z721 u110 110),Z2250,Z3773,Z6580⟩,⟨Z1075,Z2594,Z4688,(R Z7230 u18 18)⟩⟩,⟨⟨(R u76 Z178 76),(R Z1657 u88 88),(R u116 Z3114 116),(R Z5465 u100 100)⟩,⟨(R u106 (R u76 Z500 76) 106),Z2048,Z3555,Z5857⟩,⟨(R u79 Z754 79),(R Z2342 u110 110),Z3868,(R (R Z6901 u6 6) u18 18)⟩,⟨(R u24 (R u22 Z1196 22) 24),(R u54 (R u49 Z2706 49) 54),(R (R (R Z4816 u26 26) u90 90) u100 100),(R Z7252 u18 18)⟩⟩,⟨⟨(R u102 Z286 102),Z1789,(R (R Z3227 u110 110) u118 118),(R (R (R Z5548 u26 26) u90 90) u100 100)⟩,⟨(R u76 Z604 76),(R u106 Z2116 106),Z3647,(R (R Z6088 u6 6) u110 110)⟩,⟨(R u79 Z793 79),(R u127 (R u79 Z2447 79) 127),(R (R Z4316 u26 26) u90 90),(R Z6975 u6 6)⟩,⟨Z1389,(R u127 Z2852 127),Z4858,(R (R Z7279 u18 18) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7335,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1401,(R u116 Z2902 116),Z4879⟩,⟨(R u15 Z309 15),Z1819,(R u127 Z3249 127),(R (R Z5582 u26 26) u90 90)⟩,⟨(R u76 Z612 76),(R u106 Z2166 106),Z3658,(R Z6172 u18 18)⟩,⟨(R u113 (R u65 Z853 65) 113),Z2498,(R (R Z4392 u26 26) u90 90),(R Z7041 u18 18)⟩⟩,⟨⟨(R u65 Z65 65),Z1496,(R Z2986 u42 42),Z5124⟩,⟨Z394,Z1923,(R u63 Z3271 63),Z5739⟩,⟨(R u79 Z658 79),Z2217,Z3756,(R Z6234 u21 21)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R u113 Z2534 113),(R Z4568 u100 100),(R Z7183 u18 18)⟩⟩,⟨⟨(R u65 Z127 65),(R u127 (R u79 Z1595 79) 127),(R Z3092 u52 52),(R (R Z5427 u26 26) u90 90)⟩,⟨(R u65 Z447 65),Z2027,Z3359,(R Z5784 u100 100)⟩,⟨(R u15 Z741 15),Z2274,Z3842,(R (R Z6714 u6 6) u18 18)⟩,⟨(R Z1176 u88 88),(R u116 (R u113 Z2624 113) 116),Z4716,(R Z7237 u18 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u113 (R u65 Z1695 65) 113),(R u63 Z3140 63),Z5486⟩,⟨(R u79 (R u76 Z544 76) 79),Z2066,Z3614,Z5871⟩,⟨(R u15 Z762 15),Z2351,(R (R Z3994 u26 26) u90 90),(R (R Z6908 u6 6) u18 18)⟩,⟨(R Z1259 u26 26),(R u54 (R u22 Z2768 22) 54),(R (R Z4824 u26 26) u90 90),(R (R Z7261 u18 18) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7653,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u76 Z1430 76),(R u49 Z2921 49),Z4890⟩,⟨(R u79 Z334 79),Z1825,(R u127 Z3253 127),Z5607⟩,⟨(R u76 Z616 76),(R u106 Z2176 106),Z3683,(R Z6188 u18 18)⟩,⟨Z917,(R Z2504 u110 110),(R (R Z4412 u26 26) u90 90),(R Z7046 u18 18)⟩⟩,⟨⟨(R u65 Z69 65),Z1530,(R u106 Z3005 106),Z5147⟩,⟨(R Z403 u88 88),(R u102 Z1963 102),(R u127 Z3293 127),Z5746⟩,⟨Z702,Z2237,Z3761,Z6292⟩,⟨Z1063,(R u54 (R u49 Z2546 49) 54),(R Z4584 u100 100),(R (R Z7192 u18 18) u21 21)⟩⟩,⟨⟨Z141,(R u24 Z1624 24),(R Z3097 u52 52),Z5432⟩,⟨Z459,Z2035,Z3420,(R Z5788 u100 100)⟩,⟨(R u79 Z745 79),(R u106 (R u76 Z2281 76) 106),Z3854,(R (R Z6753 u18 18) u30 30)⟩,⟨Z1181,(R u113 Z2636 113),Z4802,(R (R Z7241 u18 18) u30 30)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1734 u38 38) u42 42),(R u127 Z3162 127),Z5505⟩,⟨(R u79 Z557 79),(R Z2081 u100 100),Z3620,Z5968⟩,⟨(R u79 Z786 79),(R u63 (R u15 Z2411 15) 63),Z4018,(R (R Z6912 u6 6) u18 18)⟩,⟨(R Z1283 u90 90),(R u63 Z2826 63),Z4847,(R Z7267 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7666,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 (R u76 Z1440 76) 84),(R u113 Z2947 113),Z4900⟩,⟨(R u79 Z346 79),Z1836,(R u127 Z3258 127),Z5647⟩,⟨(R u15 Z622 15),(R (R u106 Z2183 106) u110 110),Z3703,(R Z6198 u18 18)⟩,⟨(R u84 Z949 84),(R u113 Z2526 113),(R Z4514 u100 100),(R Z7052 u18 18)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1548 u86 86) u90 90),(R u63 Z3025 63),(R Z5156 u100 100)⟩,⟨(R u1 Z414 1),(R (R (R u102 Z1975 102) u110 110) u118 118),(R u127 Z3297 127),(R Z5762 u100 100)⟩,⟨Z714,Z2242,Z3765,Z6536⟩,⟨(R Z1071 u86 86),(R u116 (R u113 Z2570 113) 116),Z4680,(R Z7222 u18 18)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R Z1654 u88 88),(R u116 Z3108 116),Z5458⟩,⟨(R u106 Z492 106),Z2039,Z3500,Z5833⟩,⟨(R u79 Z751 79),Z2303,Z3863,(R Z6759 u18 18)⟩,⟨(R u24 Z1190 24),(R u116 (R u84 Z2691 84) 116),Z4811,(R (R Z7247 u18 18) u30 30)⟩⟩,⟨⟨(R u102 Z277 102),Z1765,(R u54 Z3194 54),(R (R Z5538 u26 26) u90 90)⟩,⟨(R u76 Z600 76),(R u106 Z2110 106),Z3639,Z6028⟩,⟨(R u79 (R u76 Z790 76) 79),(R u127 (R u79 Z2437 79) 127),Z4172,(R (R (R Z6935 u6 6) u21 21) u30 30)⟩,⟨Z1364,(R u127 Z2841 127),Z4855,(R (R Z7274 u18 18) u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1481,(R u113 Z2956 113),Z5089⟩,⟨(R Z375 u6 6),(R Z1896 u38 38),Z3264,(R Z5714 u100 100)⟩,⟨(R u79 Z647 79),(R (R u106 Z2188 106) u110 110),Z3721,(R Z6216 u18 18)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u113 Z2530 113),Z4530,(R Z7141 u110 110)⟩⟩,⟨⟨(R u65 Z116 65),(R u63 (R u15 Z1563 15) 63),(R u127 Z3057 127),Z5187⟩,⟨(R u65 Z437 65),Z2002,Z3318,(R Z5778 u100 100)⟩,⟨(R Z722 u110 110),Z2259,Z3810,(R Z6588 u110 110)⟩,⟨Z1129,(R u49 Z2610 49),Z4696,(R Z7231 u18 18)⟩⟩,⟨⟨(R u84 Z179 84),(R u49 (R u1 Z1669 1) 49),(R u116 Z3115 116),(R Z5469 u100 100)⟩,⟨(R u106 Z503 106),Z2049,Z3572,Z5859⟩,⟨(R u79 Z755 79),(R Z2343 u110 110),Z3875,(R (R (R Z6902 u6 6) u18 18) u21 21)⟩,⟨(R u24 (R u22 Z1197 22) 24),(R u113 Z2739 113),(R (R Z4818 u26 26) u90 90),(R Z7257 u18 18)⟩⟩,⟨⟨(R u102 Z288 102),(R Z1812 u100 100),(R u63 Z3233 63),(R (R (R Z5549 u26 26) u90 90) u100 100)⟩,⟨(R u76 Z605 76),(R u106 Z2119 106),Z3649,(R Z6104 u18 18)⟩,⟨(R u79 Z794 79),Z2465,(R (R Z4372 u26 26) u90 90),(R (R Z6982 u6 6) u30 30)⟩,⟨Z1390,Z2855,(R Z4860 u100 100),(R Z7282 u18 18)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13399 ok13399)
