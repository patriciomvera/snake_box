import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s40954 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249018081) (lf 8117414143935113560072) (lf 57349)) (node (lf 103914386137229) (lf 102259078152236) (lf 103914386137229) (lf 103914386137229)) (node (lf 614467) (lf 963856087935975452) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 1004393985764278284) (lf 1990851) (lf 1990851))) (node (node (lf 9739988966106397196292) (lf 3391789) (lf 882782500026875916) (lf 9739988966106397196292)) (node (lf 1324114368627269638) (lf 131952334995520) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12175328513094792527882) (lf 963880277192015916) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943819) (lf 1004423674323501094) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892722831) (lf 3375457) (lf 7231889380094826070054) (lf 13892722831)) (node (lf 32439284424723) (lf 7379400270195359711248) (lf 32439284424723) (lf 32439284424723)) (node (lf 1810643) (lf 7896107285733515526202) (lf 1810643) (lf 1810643)) (node (lf 16712114419) (lf 1004410481660166204) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429642887) (lf 819744752043212816) (lf 846774593728774194) (lf 14429642887)) (node (lf 136351858475160) (lf 702645107706527768) (lf 136351858475160) (lf 136351858475160)) (node (lf 1810525) (lf 8855446074954330406990) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 1044956066809110620) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597575) (lf 3211529) (lf 8560280116893024223240) (lf 1597575)) (node (lf 221199) (lf 138551552344108) (lf 221199) (lf 221199)) (node (lf 1613957) (lf 1080949679992602652) (lf 1613957) (lf 1613957)) (node (lf 16443547845) (lf 1044940126306500620) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 3506491) (lf 6936741465019331723284) (lf 1138699)) (node (lf 1908873) (lf 1117002669690388552) (lf 1908873) (lf 1908873)) (node (lf 13557596300) (lf 1117012562409111596) (lf 13557596300) (lf 13557596300)) (node (lf 7584211023) (lf 1004411579963850794) (lf 7584211023) (lf 7584211023))) (node (node (lf 88520417976457) (lf 3342697) (lf 8560136018197622521894) (lf 88520417976457)) (node (lf 7852236851) (lf 1116971880478507024) (lf 7852236851) (lf 7852236851)) (node (lf 16443482261) (lf 1135017065582231616) (lf 16443482261) (lf 16443482261)) (node (lf 16712130775) (lf 909834889686761540) (lf 16712130775) (lf 16712130775))) (node (node (lf 88520954912905) (lf 1116982327450206224) (lf 846777892263657528) (lf 88520954912905)) (node (lf 7010609527555859234970) (lf 1116976278525018136) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353243) (lf 9298167939321234718810) (lf 16980353243) (lf 16980353243)) (node (lf 141304224522429) (lf 6124949611188743929864) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4630683653) (lf 3375385) (lf 6567788564747913576460) (lf 4630683653)) (node (lf 1564823) (lf 107214598045750) (lf 1564823) (lf 1564823)) (node (lf 118211393151111) (lf 8855401011470265925660) (lf 118211393151111) (lf 118211393151111)) (node (lf 9076870068535266164902) (lf 860290892853379092) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624369291) (lf 3211591) (lf 7748461254658811691028) (lf 13624369291)) (node (lf 4094009387) (lf 1080983768276009050) (lf 4094009387) (lf 4094009387)) (node (lf 8781650092016033906830) (lf 9150593962542034059310) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211053) (lf 882810542271004722) (lf 7584211053) (lf 7584211053))) (node (node (lf 12013723795) (lf 3408249) (lf 7748461266753439596586) (lf 12013723795)) (node (lf 31339772796967) (lf 963849490866372624) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843415) (lf 1117024657037197376) (lf 1843415) (lf 1843415)) (node (lf 13872528070710259417144) (lf 1004413780866187334) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537361547) (lf 963877532842246168) (lf 1098979471933669432) (lf 10537361547)) (node (lf 4362575917) (lf 1134990677303099416) (lf 4362575917) (lf 4362575917)) (node (lf 778327) (lf 860268901815189512) (lf 778327) (lf 778327)) (node (lf 909407) (lf 8117233999950018412552) (lf 909407) (lf 909407)))) (node (node (node (lf 4764917767) (lf 3490079) (lf 6936777489418304241676) (lf 4764917767)) (node (lf 10805813401) (lf 900827140340645946) (lf 10805813401) (lf 10805813401)) (node (lf 57729259970569) (lf 1008906378532012076) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145189) (lf 105013293449236) (lf 16175145189) (lf 16175145189))) (node (node (lf 9731940485) (lf 3293521) (lf 9002893894868871446548) (lf 9731940485)) (node (lf 11745452175) (lf 1135043458626453624) (lf 11745452175) (lf 11745452175)) (node (lf 1728595) (lf 8855364996966898057270) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 1004410481391730744) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312389) (lf 3408255) (lf 891806191956049962) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 8855364976076177129488) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867253129368) (lf 9298140907827865796680) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2056315) (lf 1044946171204460618) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569869) (lf 900827138327379996) (lf 8560181070686570725444) (lf 51131384569869)) (node (lf 16912982172) (lf 9150548914451132366872) (lf 16912982172) (lf 16912982172)) (node (lf 942183) (lf 945830694914506760) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 6789203534629336137736) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 90119) (lf 3187075) (lf 7305793433487435923464) (lf 90119)) (node (lf 6936696433977169445004) (lf 109964249595948) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1663171) (lf 1116978477548273692) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 860288693293219852) (lf 7315726437) (lf 7315726437))) (node (node (lf 9740205143287027277828) (lf 3457327) (lf 1044912086612508684) (lf 9740205143287027277828)) (node (lf 11745419399) (lf 138549404860480) (lf 11745419399) (lf 11745419399)) (node (lf 15772278987) (lf 1117002666804314156) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 1098983323579875366) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706439) (lf 3490145) (lf 6936777503711955402790) (lf 13892706439)) (node (lf 133602945163411) (lf 8855139796094808195088) (lf 133602945163411) (lf 133602945163411)) (node (lf 14832787605) (lf 9298059835337991585850) (lf 14832787605) (lf 14832787605)) (node (lf 16712114405) (lf 990895278490615868) (lf 16712114405) (lf 16712114405))) (node (node (lf 13745439023113) (lf 900809545336029200) (lf 882803390747803698) (lf 13745439023113)) (node (lf 67623924949035) (lf 8043483061248158040088) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057693) (lf 9298239990318203011150) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 1098999263142862940) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1335443) (lf 3178765) (lf 9003056017858387312648) (lf 1335443)) (node (lf 778255) (lf 107214061174830) (lf 778255) (lf 778255)) (node (lf 56630687948871) (lf 7896107269240841109532) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986815079) (lf 76973062479884) (lf 7986815079) (lf 7986815079))) (node (node (lf 5033271307) (lf 3440961) (lf 765693307761541140) (lf 5033271307)) (node (lf 25841543503883) (lf 1008919577168183374) (lf 25841543503883) (lf 25841543503883)) (node (lf 1695823) (lf 1135030259721961516) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 1044940128319766570) (lf 16175194347) (lf 16175194347))) (node (node (lf 720655664502898824) (lf 3260781) (lf 9002893904764476096550) (lf 720655664502898824)) (node (lf 499769) (lf 819734301314039824) (lf 499769) (lf 499769)) (node (lf 65426781003847) (lf 1117005965339246656) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781975) (lf 990899676537126980) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780617) (lf 734172511369134104) (lf 8560172056890246201400) (lf 10805780617)) (node (lf 9224227823600260169882) (lf 7600878297068635340824) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980386013) (lf 9150666047623862812768) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345000124) (lf 7231754255613330292744) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13221568645) (lf 3522841) (lf 7305658327697637818380) (lf 13221568645)) (node (lf 8191210140627507527822) (lf 963870386754863158) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486430125394151096454) (lf 8855446047466539712540) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196226605860044900) (lf 1004410478975811604) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 24740152582155) (lf 3342663) (lf 9002839851673342902292) (lf 24740152582155)) (node (lf 4094009357) (lf 1135026965952036954) (lf 4094009357) (lf 4094009357)) (node (lf 7584096335) (lf 927841584031465526) (lf 7584096335) (lf 7584096335)) (node (lf 8657969261) (lf 1004411580500721714) (lf 8657969261) (lf 8657969261))) (node (node (lf 14161436819) (lf 3506553) (lf 9002839863767970807850) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 1116971880478670864) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711950551) (lf 8043708267617806041160) (lf 16711950551) (lf 16711950551)) (node (lf 136905775554745) (lf 1004423676470984774) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698111123) (lf 1116999920173121560) (lf 882808888305942588) (lf 14698111123)) (node (lf 68723839311917) (lf 8855337958876459368472) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827031) (lf 860280996443275272) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 6272640657369000624136) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208302727) (lf 3227941) (lf 7231952416195958210572) (lf 11208302727)) (node (lf 15100813465) (lf 1080966176089964602) (lf 15100813465) (lf 15100813465)) (node (lf 110514274869385) (lf 900822184887795756) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712081641) (lf 1098959680724262932) (lf 16712081641) (lf 16712081641))) (node (node (lf 1171471) (lf 3277139) (lf 8560199058696801173524) (lf 1171471)) (node (lf 16040452239) (lf 6862873421732043227152) (lf 16040452239) (lf 16040452239)) (node (lf 12470404365078690807826) (lf 8265123229802647207990) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880243) (lf 1004418177973239864) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910023) (lf 3539327) (lf 990885383758381098) (lf 1677910023)) (node (lf 8120639543) (lf 8265105194513416765456) (lf 8120639543) (lf 8120639543)) (node (lf 51133398278171) (lf 9150666034429723279432) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389615675) (lf 122609103372362) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280076) (lf 1008895937198424092) (lf 1044942872938086468) (lf 85837127663781805736280076)) (node (lf 516143) (lf 9150566928849641881624) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 1044940126038065160) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 801715507710803976) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 882780301003620360) (lf 1106053)) (node (lf 8117414155484147122316) (lf 119857706909740) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1459205866317692932) (lf 837755296893321244) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7852630117) (lf 882782499154460684) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731907717) (lf 3359031) (lf 6567788569145960087572) (lf 9731907717)) (node (lf 8486322024707295297670) (lf 981894680869027912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772246155) (lf 1080977167783411756) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930605) (lf 860288695306485802) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1140973581) (lf 3195235) (lf 6936804525309719674918) (lf 1140973581)) (node (lf 1089971177395601554) (lf 819734300642869264) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1810629) (lf 8265105217603160948794) (lf 1810629) (lf 1810629)) (node (lf 8121147507) (lf 105015977803836) (lf 8121147507) (lf 8121147507))) (node (node (lf 10330428900450345598996) (lf 927848735286345744) (lf 1044932977333436466) (lf 10330428900450345598996)) (node (lf 94905178124558541550600218) (lf 9297861658262689251352) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1567320846287716380) (lf 9298140915524447191126) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 114852675792889672658419772) (lf 127558314983528) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 872488965) (lf 3457297) (lf 6567707499954620760076) (lf 872488965)) (node (lf 1319055) (lf 927837191689322542) (lf 1319055) (lf 1319055)) (node (lf 98530627489893313900199942) (lf 9150485866255372320796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6912794663) (lf 1099000914021089292) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033517067) (lf 3547567) (lf 7231925398996240449556) (lf 5033517067)) (node (lf 102816082649227) (lf 1135020368882270286) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644899552838074382) (lf 900815587818078254) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943823) (lf 93465736896554) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570224147) (lf 3375473) (lf 6789203553321033809962) (lf 5570224147)) (node (lf 958521) (lf 8264961079325340647440) (lf 958521) (lf 958521)) (node (lf 12618104422856248573974) (lf 1080981565829988416) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2039929) (lf 1044957722250641476) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 819744752580083736) (lf 891813888537444408) (lf 1269787)) (node (lf 35738222026781) (lf 9150404799263056248856) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218653) (lf 122605479125012) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056891) (lf 630578721870413832) (lf 1056891) (lf 1056891)))) (node (node (node (lf 882786900221427845) (lf 3440925) (lf 9002758782482003574796) (lf 882786900221427845)) (node (lf 4362346525) (lf 1080963977066709046) (lf 4362346525) (lf 4362346525)) (node (lf 4899528773) (lf 9298275991627431346204) (lf 4899528773) (lf 4899528773)) (node (lf 13282196226605860028488) (lf 1004413777510744084) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 9887652990688889487364) (lf 3260747) (lf 7748479269057321205780) (lf 9887652990688889487364)) (node (lf 1433647) (lf 1117015863829921888) (lf 1433647) (lf 1433647)) (node (lf 6510157841) (lf 1135007169977516086) (lf 6510157841) (lf 6510157841)) (node (lf 17248952553) (lf 1044957721042681906) (lf 17248952553) (lf 17248952553))) (node (node (lf 1946361877) (lf 3375485) (lf 8117414162626811232298) (lf 1946361877)) (node (lf 135802102669491) (lf 8043681215233716191248) (lf 135802102669491) (lf 135802102669491)) (node (lf 2040033) (lf 9298086864632337252424) (lf 2040033) (lf 2040033)) (node (lf 17249018101) (lf 108864469827654) (lf 17249018101) (lf 17249018101))) (node (node (lf 8043618171440365453450) (lf 89620667007004) (lf 8560199080687033729084) (lf 8043618171440365453450)) (node (lf 8389107741) (lf 8043708241229526974488) (lf 8389107741) (lf 8389107741)) (node (lf 12987084341976450695200) (lf 1004403881100640264) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056431) (lf 747672312182259720) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208417415) (lf 3162407) (lf 828739304498331660) (lf 11208417415)) (node (lf 1400995) (lf 109964249595968) (lf 1400995) (lf 1400995)) (node (lf 15638012101) (lf 109955995140140) (lf 15638012101) (lf 15638012101)) (node (lf 1925227) (lf 1004400584578973734) (lf 1925227) (lf 1925227))) (node (node (lf 3154239499) (lf 3539287) (lf 8560280123490093989908) (lf 3154239499)) (node (lf 1974447) (lf 7895891089861657165840) (lf 1974447) (lf 1974447)) (node (lf 14698602707) (lf 9150666024534118629430) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056519836713138) (lf 1044957721445335096) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838921751) (lf 123156241842243) (lf 6936804531906789441586) (lf 5838921751)) (node (lf 4362543129) (lf 8855419019271705673744) (lf 4362543129) (lf 4362543129)) (node (lf 121510733439179) (lf 8265105228598277226574) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599027) (lf 1004423677276291154) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914386186381) (lf 1116999920441557020) (lf 1044943972449714246) (lf 103914386186381)) (node (lf 11806208975238779568160) (lf 9298167903037351002136) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876131) (lf 74774039224328) (lf 1876131) (lf 1876131)) (node (lf 8658034753) (lf 7305739390291907379208) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 8560181037701221892104) (lf 1597573)) (node (lf 270351) (lf 131954482479148) (lf 270351) (lf 270351)) (node (lf 1646789) (lf 900805692213428252) (lf 1646789) (lf 1646789)) (node (lf 958565) (lf 909832137485139980) (lf 958565) (lf 958565))) (node (node (lf 110511187435657) (lf 3359035) (lf 8560036929110215540756) (lf 110511187435657)) (node (lf 12416508041) (lf 1008916280780783688) (lf 12416508041) (lf 12416508041)) (node (lf 14832722061) (lf 1080981565829988396) (lf 14832722061) (lf 14832722061)) (node (lf 13429788193594314407980) (lf 882810541734133802) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 2214731789) (lf 3178857) (lf 828753598149492774) (lf 2214731789)) (node (lf 3825623061) (lf 927820693310373904) (lf 3825623061) (lf 3825623061)) (node (lf 1613973) (lf 981894675969933376) (lf 1613973) (lf 1613973)) (node (lf 7986798679) (lf 1099000917242314812) (lf 7986798679) (lf 7986798679))) (node (node (lf 84122774184073) (lf 1008895936393117712) (lf 7305757431078695960632) (lf 84122774184073)) (node (lf 103916399583387) (lf 927825091356885016) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218715) (lf 9150666042126304673878) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792886373586534460) (lf 134153237332076) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1409392645) (lf 3227925) (lf 8559955859918876213260) (lf 1409392645)) (node (lf 1269903) (lf 1080959579020197934) (lf 1269903) (lf 1269903)) (node (lf 127007486189767) (lf 8855364982673246896156) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257831) (lf 1004396185324437524) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624254603) (lf 3260741) (lf 6936804515414115024916) (lf 13624254603)) (node (lf 1053944579064422562) (lf 1117010368419266646) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998051014) (lf 9150485876150976970798) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040714415) (lf 1099000916034355242) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659219) (lf 3277173) (lf 6936804527508742930474) (lf 10134659219)) (node (lf 7852236821) (lf 8264979093723850162192) (lf 7852236821) (lf 7852236821)) (node (lf 14430036119) (lf 1135026961187029056) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259515496) (lf 1098986074036666436) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3959644171) (lf 900809545872900120) (lf 990893080339775544) (lf 3959644171)) (node (lf 8389107771) (lf 927825091357048856) (lf 8389107771) (lf 8389107771)) (node (lf 16980353181) (lf 127558314950719) (lf 16980353181) (lf 16980353181)) (node (lf 1007735) (lf 6789068426640514777096) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2617319431) (lf 3359007) (lf 7305676342096147333132) (lf 2617319431)) (node (lf 6509830169) (lf 1135014320695902262) (lf 6509830169) (lf 6509830169)) (node (lf 4899528713) (lf 837769590141796396) (lf 4899528713) (lf 4899528713)) (node (lf 16712016103) (lf 1004423673115541524) (lf 16712016103) (lf 16712016103))) (node (node (lf 86321394720907) (lf 3178833) (lf 9002857866071852417044) (lf 86321394720907)) (node (lf 11142328850567594852390) (lf 1117024659922944112) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1513262256589701136) (lf 8855337975369133785142) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 7852679219) (lf 1099000916571226162) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537312403) (lf 3506557) (lf 7305793452179133595690) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 9298059812248247402512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2039961) (lf 9298122893429356281928) (lf 2039961) (lf 2039961)) (node (lf 17249018089) (lf 1099000917913403462) (lf 17249018089) (lf 17249018089))) (node (node (lf 51129505521677) (lf 837759151358033948) (lf 9003002003250161090620) (lf 51129505521677)) (node (lf 16912982202) (lf 9298086838244058185752) (lf 16912982202) (lf 16912982202)) (node (lf 1153045214564941984) (lf 891817738707189768) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023647) (lf 7305676339897124077576) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1122313) (lf 3162411) (lf 846753703007846412) (lf 1122313)) (node (lf 1368103) (lf 119857706909760) (lf 1368103) (lf 1368103)) (node (lf 1044945627757707400) (lf 131948912050220) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742763) (lf 1004410480183771174) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301985295) (lf 3244381) (lf 9003056024455457079316) (lf 5301985295)) (node (lf 1466419) (lf 9150269686876188377104) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 1008908577555349562) (lf 14698569875) (lf 14698569875)) (node (lf 68727597867109) (lf 1098979471933562936) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14429659287) (lf 878287698908119056) (lf 9002839868166017318962) (lf 14429659287)) (node (lf 12416639129) (lf 9298167898639304491024) (lf 12416639129) (lf 12416639129)) (node (lf 8191345281055680184474) (lf 8265123242996786741326) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 122609640243282) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914654638229) (lf 100066497314860) (lf 1044946171472969802) (lf 103914654638229)) (node (lf 11806492703664705568800) (lf 837755296490553372) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892515) (lf 1099000913752653832) (lf 1892515) (lf 1892515)) (node (lf 17249050873) (lf 9002839845076273135624) (lf 17249050873) (lf 17249050873)))))) (node (node (node (node (node (lf 90117) (lf 17248952545) (lf 8560136001704948105224) (lf 90117)) (node (lf 121506572181645) (lf 10939269164) (lf 121506572181645) (lf 121506572181645)) (node (lf 680003) (lf 981870486713892892) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 860280996711710732) (lf 1990819) (lf 1990819))) (node (node (lf 79791760533807327459983364) (lf 3457325) (lf 891789699281633292) (lf 79791760533807327459983364)) (node (lf 1324114369164140550) (lf 131954482479168) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12175328519691862294538) (lf 981894675969933356) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943787) (lf 1044957720237375526) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222795) (lf 3408225) (lf 8560054953404329705510) (lf 11745222795)) (node (lf 11289920815357227327506) (lf 7600761199080276983824) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 1728709) (lf 8265042167208377647162) (lf 1728709) (lf 1728709)) (node (lf 16980549875) (lf 1004411581171810364) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429905047) (lf 837759150552727568) (lf 9002857882564526833714) (lf 14429905047)) (node (lf 1531963) (lf 702645109048705048) (lf 1531963) (lf 1531963)) (node (lf 68725987057755) (lf 9150593980134220103758) (lf 68725987057755) (lf 68725987057755)) (node (lf 9298289549712696230074) (lf 1044957723861254236) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1204363) (lf 3227913) (lf 990866692060708872) (lf 1204363)) (node (lf 778267) (lf 819750800632234030) (lf 778267) (lf 778267)) (node (lf 1630279) (lf 1116978477548437532) (lf 1630279) (lf 1630279)) (node (lf 134155989721284) (lf 1044912086343999500) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 1006739467) (lf 3350935) (lf 7231889370199221420052) (lf 1006739467)) (node (lf 127555698213000) (lf 1135017068199903304) (lf 127555698213000) (lf 127555698213000)) (node (lf 14765605004) (lf 1135026961187029036) (lf 14765605004) (lf 14765605004)) (node (lf 7584210991) (lf 909832139498405930) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940489) (lf 3178861) (lf 846767996659007526) (lf 9731940489)) (node (lf 417813) (lf 1134986279256424464) (lf 417813) (lf 417813)) (node (lf 16443285653) (lf 963883575726948416) (lf 16443285653) (lf 16443285653)) (node (lf 16712130743) (lf 909834883244310596) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805780629) (lf 1116999919636250640) (lf 9002857885863061717048) (lf 10805780629)) (node (lf 9224227824150620029098) (lf 1134990677302935576) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853149) (lf 9150666044325327929434) (lf 14832853149) (lf 14832853149)) (node (lf 139104664395965) (lf 6272523563778688778248) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 565253) (lf 3408153) (lf 6789149493632830849036) (lf 565253)) (node (lf 1826967) (lf 900819991971561526) (lf 1826967) (lf 1826967)) (node (lf 127007486173319) (lf 9150548916650155622428) (lf 127007486173319) (lf 127007486173319)) (node (lf 1908841) (lf 1004406080929234964) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 3227975) (lf 8117396136133673811988) (lf 13624500363)) (node (lf 3020251149) (lf 1117012565295038554) (lf 3020251149) (lf 3020251149)) (node (lf 6510207049) (lf 9150666020136072118318) (lf 6510207049) (lf 6510207049)) (node (lf 7584211049) (lf 882803389875388466) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161207443) (lf 3424633) (lf 8117396148228301717546) (lf 14161207443)) (node (lf 31339772698647) (lf 981863889644290064) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761481) (lf 1135039055815114816) (lf 1761481) (lf 1761481)) (node (lf 13872528070710125199416) (lf 945864779774967878) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12550643867) (lf 1008913529116033048) (lf 7305793462074738245692) (lf 12550643867)) (node (lf 4362575901) (lf 7600959361861928157208) (lf 4362575901) (lf 4362575901)) (node (lf 778319) (lf 666607518017028104) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 8559955857719852957704) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4765048839) (lf 3522847) (lf 8560090967907697573900) (lf 4765048839)) (node (lf 10805813393) (lf 927843788759089210) (lf 10805813393) (lf 10805813393)) (node (lf 7047028745) (lf 1080963973643681836) (lf 7047028745) (lf 7047028745)) (node (lf 16712016101) (lf 81371108990996) (lf 16712016101) (lf 16712016101))) (node (node (lf 10537279629) (lf 3342673) (lf 8560181044298291658772) (lf 10537279629)) (node (lf 16040452267) (lf 5756068777307456864272) (lf 16040452267) (lf 16040452267)) (node (lf 63228026216531) (lf 9150512902146787754038) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846332147) (lf 1004411580903374904) (lf 16846332147) (lf 16846332147))) (node (node (lf 702645114753925252) (lf 3441023) (lf 8560199070791429079082) (lf 702645114753925252)) (node (lf 1515577) (lf 9150512881256066826256) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 8855446071655795523656) (lf 1794139) (lf 1794139)) (node (lf 8389615731) (lf 1044957722653294666) (lf 8389615731) (lf 8389615731))) (node (node (lf 85835946946058649289785356) (lf 927831143905607708) (lf 891820485607211076) (lf 85835946946058649289785356)) (node (lf 532543) (lf 9298122867041077215256) (lf 532543) (lf 532543)) (node (lf 843843) (lf 1004418174752014344) (lf 843843) (lf 843843)) (node (lf 2105473) (lf 6936777487219280986120) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 155655) (lf 3195139) (lf 7453367386077380771848) (lf 155655)) (node (lf 8117288054694580748428) (lf 113260637044780) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1728707) (lf 1134992876326191132) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 1004403881369075724) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731907719) (lf 3506479) (lf 9003056020057410568204) (lf 9731907719)) (node (lf 15503581351) (lf 138551552344128) (lf 15503581351) (lf 15503581351)) (node (lf 13893197963) (lf 1135017065582231596) (lf 13893197963) (lf 13893197963)) (node (lf 1126030764498567338) (lf 1098969576328912934) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13892968591) (lf 3514795) (lf 7231925408891845099558) (lf 13892968591)) (node (lf 133603213598867) (lf 9150287701274697891856) (lf 133603213598867) (lf 133603213598867)) (node (lf 16443400389) (lf 7896134307331279798330) (lf 16443400389) (lf 16443400389)) (node (lf 16980549861) (lf 1004423675799896124) (lf 16980549861) (lf 16980549861))) (node (node (lf 18143619751945) (lf 900799095143686160) (lf 9002893911361545863218) (lf 18143619751945)) (node (lf 67623924883483) (lf 8264843990133075312664) (lf 67623924883483) (lf 67623924883483)) (node (lf 1567320846489067610) (lf 8265123247394833252438) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727329366077) (lf 1099000919389798492) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1597587) (lf 3244301) (lf 1098953083654602760) (lf 1597587)) (node (lf 86441664369572614215221262) (lf 900815593925050414) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 47834057990151) (lf 8043681221830785957916) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274567) (lf 122604942622732) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885804043) (lf 3473729) (lf 9002776801278559600660) (lf 2885804043)) (node (lf 58827831894059) (lf 1008919579315667022) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 1117024657037197356) (lf 5302214727) (lf 5302214727)) (node (lf 16175194343) (lf 1044928579018416170) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 3309933) (lf 891803992932794406) (lf 1204243)) (node (lf 4094107669) (lf 7379517363785671557136) (lf 4094107669) (lf 4094107669)) (node (lf 47834326425623) (lf 1135020364117164096) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 1004423676336767044) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416458905) (lf 89620398571544) (lf 882806689282687032) (lf 12416458905)) (node (lf 1548349) (lf 7896026202248525037592) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 9298240000213807661152) (lf 15101304989) (lf 15101304989)) (node (lf 1153060609606779068) (lf 7305541231908302716936) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 10000375941) (lf 3244315) (lf 7453232280287582666764) (lf 10000375941)) (node (lf 1318945) (lf 981884785264377910) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 9150593952646429409308) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282160193960349040712) (lf 891794096455729172) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 24740957888523) (lf 3162443) (lf 7231970434992514236436) (lf 24740957888523)) (node (lf 7315365933) (lf 1080987066810892384) (lf 7315365933) (lf 7315365933)) (node (lf 6510206993) (lf 1008906378532094006) (lf 6510206993) (lf 6510206993)) (node (lf 8657969257) (lf 909832140035276850) (lf 8657969257) (lf 8657969257))) (node (node (lf 7748434236364146507923) (lf 3539321) (lf 7231970447087142141994) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 1134986279256588304) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101255833) (lf 8265069196502723313736) (lf 15101255833) (lf 15101255833)) (node (lf 16712130793) (lf 1044943978019749958) (lf 16712130793) (lf 16712130793))) (node (node (lf 12550627467) (lf 1134996726496591896) (lf 9002893916859104002108) (lf 12550627467)) (node (lf 68723839311901) (lf 9150485864056349065240) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827023) (lf 1004396184519131144) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 6567788562548890320904) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13355786375) (lf 3260709) (lf 7305739392490930634764) (lf 13355786375)) (node (lf 15100813457) (lf 1116994973108994106) (lf 15100813457) (lf 15100813457)) (node (lf 15638012103) (lf 1008908577555300396) (lf 15638012103) (lf 15638012103)) (node (lf 16175145161) (lf 1099000914557960212) (lf 16175145161) (lf 16175145161))) (node (node (lf 1140973579) (lf 3359063) (lf 9002920916466635718676) (lf 1140973579)) (node (lf 131403384971407) (lf 684626312492679184) (lf 131403384971407) (lf 131403384971407)) (node (lf 12470512451469747699730) (lf 8855446061760190873654) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315731) (lf 1004423675531460664) (lf 16846315731) (lf 16846315731))) (node (node (lf 3691192343) (lf 89620667195420) (lf 1044928579286925354) (lf 3691192343)) (node (lf 35737953558553) (lf 8855401004873196158992) (lf 35737953558553) (lf 35737953558553)) (node (lf 67626072694811) (lf 9298239987019668127816) (lf 67626072694811) (lf 67626072694811)) (node (lf 8255332411) (lf 1098989367538212938) (lf 8255332411) (lf 8255332411))) (node (node (lf 85837127663781805736230924) (lf 1008913529384468508) (lf 9003056050843736145988) (lf 85837127663781805736230924)) (node (lf 1564859) (lf 9298140881439586730008) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 1044909887320743944) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 9002812823478508863496) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1138821) (lf 3260675) (lf 9002893888271801679880) (lf 1138821)) (node (lf 8117414157133615890572) (lf 123156241842220) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11953940559313576148996) (lf 7379535384781250838556) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693637) (lf 1004410478438940684) (lf 7315693637) (lf 7315693637))) (node (node (lf 10268778629) (lf 3408183) (lf 6789149498030877360148) (lf 10268778629)) (node (lf 1515687) (lf 981894683016511560) (lf 1515687) (lf 1515687)) (node (lf 8634058124478159274122) (lf 1117005965339246636) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68726792429613) (lf 1004403883382341674) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1140973577) (lf 3228003) (lf 7231952430489609371686) (lf 1140973577)) (node (lf 1089973376418857106) (lf 837748699420786704) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2007261) (lf 9150593969139103825978) (lf 2007261) (lf 2007261)) (node (lf 8121147495) (lf 122608163848252) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330428896601853558792) (lf 963859940119330832) (lf 9003056040948131495986) (lf 10330428896601853558792)) (node (lf 103916399648939) (lf 819738698689380376) (lf 103916399648939) (lf 103916399648939)) (node (lf 1567320846489067548) (lf 8855446079352376918102) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 114852675792889672658288700) (lf 1099005865245966440) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1409359877) (lf 3490065) (lf 6789068428839538032652) (lf 1409359877)) (node (lf 1564833) (lf 963865988708352046) (lf 1564833) (lf 1564833)) (node (lf 98531217785703672605851654) (lf 9298059818845317169180) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 860278798225293332) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722763) (lf 3178821) (lf 8560090972305744085012) (lf 9597722763)) (node (lf 129205167055019) (lf 1008923975214694486) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405532717255) (lf 7600959373956556062766) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943791) (lf 122606955888682) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422773267) (lf 3457393) (lf 6936777505910978658346) (lf 3422773267)) (node (lf 7852204053) (lf 9150404794865009737744) (lf 7852204053) (lf 7852204053)) (node (lf 14430134471) (lf 1008926169741606976) (lf 14430134471) (lf 14430134471)) (node (lf 66528440393833) (lf 107764958199876) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3959660571) (lf 878301993096364056) (lf 9002902921859335503928) (lf 3959660571)) (node (lf 68723839311931) (lf 9297978751853001097240) (lf 68723839311931) (lf 68723839311931)) (node (lf 2072797) (lf 122606687084582) (lf 2072797) (lf 2072797)) (node (lf 1056887) (lf 9002641686692668473352) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1105927) (lf 3473693) (lf 6789167508031340363788) (lf 1105927)) (node (lf 6509830173) (lf 1080971125167358006) (lf 6509830173) (lf 6509830173)) (node (lf 57729259987013) (lf 837765192095219756) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803303) (lf 945837291984273428) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887652997286160605194) (lf 3293515) (lf 8117414150532183326740) (lf 9887652997286160605194)) (node (lf 25841409253391) (lf 1117015865977405536) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583899665) (lf 7600959378354602573878) (lf 7583899665) (lf 7583899665)) (node (lf 140753663541480) (lf 105015306715186) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10182728842672787832836) (lf 3391869) (lf 8560136020396645777450) (lf 10182728842672787832836)) (node (lf 135802102669463) (lf 8265042144118633463824) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843353) (lf 8043744296414825070664) (lf 1843353) (lf 1843353)) (node (lf 141303956283577) (lf 108858899685446) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1286173) (lf 107212853051420) (lf 909830486070214716) (lf 1286173)) (node (lf 68723570745373) (lf 8265069170114444247064) (lf 68723570745373) (lf 68723570745373)) (node (lf 17248821469) (lf 882810539452432392) (lf 17248821469) (lf 17248821469)) (node (lf 2056415) (lf 6789167505832317108232) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13355901063) (lf 3211559) (lf 9002839847275296391180) (lf 13355901063)) (node (lf 1466531) (lf 113260637044800) (lf 1466531) (lf 1466531)) (node (lf 13490495625) (lf 113254932676652) (lf 13490495625) (lf 13490495625)) (node (lf 7449976939) (lf 860288695038050342) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301723147) (lf 3391835) (lf 990873289130475540) (lf 5301723147)) (node (lf 16174669969) (lf 8043465042451602014224) (lf 16174669969) (lf 16174669969)) (node (lf 16309215443) (lf 9298276005921082507318) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 105015709368376) (lf 2007157) (lf 2007157))) (node (node (lf 10268893331) (lf 734170311808974864) (lf 7231952437086679138354) (lf 10268893331)) (node (lf 8120705081) (lf 9150566924451595370512) (lf 8120705081) (lf 8120705081)) (node (lf 138003542139083) (lf 8855401038958056620110) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 1044950569250971730) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230797) (lf 1134996726765027356) (lf 9003056051943247773766) (lf 121506572230797)) (node (lf 11806492703664705601592) (lf 9150666008041444212760) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925351) (lf 122604674187272) (lf 1925351) (lf 1925351)) (node (lf 8657969249) (lf 7453313342881852227592) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1138823) (lf 3326211) (lf 891787500258377736) (lf 1138823)) (node (lf 516129) (lf 136350381572140) (lf 516129) (lf 516129)) (node (lf 15369576645) (lf 927827290380304412) (lf 15369576645) (lf 15369576645)) (node (lf 827461) (lf 945832893937762316) (lf 827461) (lf 827461))) (node (node (lf 13490069641) (lf 3391803) (lf 747678909252026388) (lf 13490069641)) (node (lf 15637733513) (lf 1080973872671359048) (lf 15637733513) (lf 15637733513)) (node (lf 14832672909) (lf 1117010363385823276) (lf 14832672909) (lf 14832672909)) (node (lf 13429788191944845590572) (lf 882798991828877354) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10035172900632860393480) (lf 3211625) (lf 9002839861568947552294) (lf 10035172900632860393480)) (node (lf 7852204083) (lf 981863889644126224) (lf 7852204083) (lf 7852204083)) (node (lf 2007189) (lf 1008916274136809536) (lf 2007189) (lf 2007189)) (node (lf 7986667575) (lf 891820491177246788) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893333) (lf 1008913528579162128) (lf 7453331383668640809016) (lf 10268893333)) (node (lf 138001394393259) (lf 981868287690637336) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810651) (lf 9298239994716249522262) (lf 1810651) (lf 1810651)) (node (lf 139105067245757) (lf 134148204101727) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 106501) (lf 3277077) (lf 666609717912698892) (lf 106501)) (node (lf 1564827) (lf 1116988376039227438) (lf 1564827) (lf 1564827)) (node (lf 113812943986823) (lf 9150512887853136592924) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911047) (lf 1004400583371014164) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 3293509) (lf 7231952420594004721684) (lf 11476787339)) (node (lf 1053937981793255562) (lf 1135024766928781398) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 999912930287337614) (lf 9298059828740921819182) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8855513644349823500462) (lf 1004403883919212594) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403094675) (lf 3309941) (lf 7231952432688632627242) (lf 10403094675)) (node (lf 958485) (lf 9150422809263519252496) (lf 958485) (lf 958485)) (node (lf 16577650839) (lf 1080987063388209216) (lf 16577650839) (lf 16577650839)) (node (lf 113643749955258445950943288) (lf 1098986069003329604) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6107389979) (lf 900827138058944536) (lf 9003002001051137835064) (lf 6107389979)) (node (lf 33539064438813) (lf 1008889885857677336) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826911) (lf 127556167467103) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 6936642379230459625480) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4764803079) (lf 3408159) (lf 8560054939110678544396) (lf 4764803079)) (node (lf 4362346513) (lf 102265520652346) (lf 4362346513) (lf 4362346513)) (node (lf 57729259986953) (lf 100059853537324) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 1044940126843371540) (lf 15638257865) (lf 15638257865))) (node (node (lf 9731940491) (lf 3211601) (lf 7305793440084505690132) (lf 9731940491)) (node (lf 11142328850567594852366) (lf 1117024662070427760) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1513271052682723344) (lf 9150485880549023481910) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 7986896979) (lf 860290895269298232) (lf 7986896979) (lf 7986896979))) (node (node (lf 86321931657349) (lf 3539325) (lf 8560172049193664806954) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 7896134284241535614992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950537) (lf 8265123239698251857992) (lf 16711950537) (lf 16711950537)) (node (lf 17249018041) (lf 990902975072010314) (lf 17249018041) (lf 17249018041))) (node (node (lf 33537050976269) (lf 89620667170844) (lf 1044938474891575356) (lf 33537050976269)) (node (lf 138551150198940) (lf 8043744270026546003992) (lf 138551150198940) (lf 138551150198940)) (node (lf 843877) (lf 1004411577682149384) (lf 843877) (lf 843877)) (node (lf 2023615) (lf 8117333079141820743688) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13745036271623) (lf 3244331) (lf 9002857861673805905932) (lf 13745036271623)) (node (lf 30239724199943) (lf 119859854393408) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663051) (lf 136347495432236) (lf 1663051) (lf 1663051)) (node (lf 7449960523) (lf 1004411579695415334) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731956875) (lf 3277149) (lf 1098959680724369428) (lf 9731956875)) (node (lf 3959873587) (lf 9297843639466133225488) (lf 3959873587) (lf 3959873587)) (node (lf 133605361377491) (lf 1080966172667019322) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389599349) (lf 1099000916973879352) (lf 8389599349) (lf 8389599349))) (node (node (lf 12282159251) (lf 89619861700624) (lf 7231970451485188653106) (lf 12282159251)) (node (lf 16711622839) (lf 9150666003643397701648) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675162) (lf 8855419053356566134862) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 1098993765584724050) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914654638221) (lf 100060054863916) (lf 9003056054142271029322) (lf 103914654638221)) (node (lf 1597507) (lf 85766202294300) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 860268902083624972) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 7231970428395444469768) (lf 17249050865) (lf 17249050865)))))) (node (node (node (node (node (lf 155653) (lf 1157563659344281824) (lf 846751503984590856) (lf 155653)) (node (lf 121508719730837) (lf 13086752812) (lf 121508719730837) (lf 121508719730837)) (node (lf 1614019) (lf 1008892084880769052) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1004396184787566604) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740205138888510980100) (lf 3359023) (lf 8560199054298754662412) (lf 9740205138888510980100)) (node (lf 10847144912193109417990) (lf 136350381572160) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291233317385788735498) (lf 1008916274136809516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 91266713640998) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892706443) (lf 3440993) (lf 765703203366191142) (lf 13892706443)) (node (lf 102816619585683) (lf 7895909104260166680592) (lf 102816619585683) (lf 102816619585683)) (node (lf 2007251) (lf 8855337977568157040698) (lf 2007251) (lf 2007251)) (node (lf 139104933028069) (lf 1004413780195098684) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7896026202252887867526) (lf 89619861864464) (lf 8117450195821876772914) (lf 7896026202252887867526)) (node (lf 33539064487979) (lf 7379400274593406222360) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555816989) (lf 9298167932724164952142) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 120953527591004) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335435) (lf 3293449) (lf 9003001974662858768392) (lf 1335435)) (node (lf 188431) (lf 837765199141748782) (lf 188431) (lf 188431)) (node (lf 47834058006599) (lf 1134992876326354972) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 1044957718492545036) (lf 1892455) (lf 1892455))) (node (node (lf 1812045835) (lf 3375425) (lf 8117333085738890510356) (lf 1812045835)) (node (lf 1400875) (lf 1135017065582231619) (lf 1400875) (lf 1400875)) (node (lf 120959836651660) (lf 1080987063388209196) (lf 120959836651660) (lf 120959836651660)) (node (lf 7449960527) (lf 909820589593149482) (lf 7449960527) (lf 7449960527))) (node (node (lf 10805715085) (lf 3195245) (lf 9002857875967457067046) (lf 10805715085)) (node (lf 958515) (lf 7379481334988652527632) (lf 958515) (lf 958515)) (node (lf 1098999269451923604) (lf 1008919572671742016) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577880279) (lf 945863680263340100) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268876937) (lf 1134996725959720976) (lf 7305793459875714990136) (lf 10268876937)) (node (lf 9224227824150620029082) (lf 819738699360550936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766813) (lf 9298239996915272777818) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606975708) (lf 6789032397843495747592) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 9463472261) (lf 3424537) (lf 6936723446222775697420) (lf 9463472261)) (node (lf 1564815) (lf 900827140072210486) (lf 1564815) (lf 1564815)) (node (lf 8486466157489772093634) (lf 8855419025868775440412) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642313) (lf 882810540257738772) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7453250302387237781643) (lf 3260743) (lf 8560117993903508357140) (lf 7453250302387237781643)) (node (lf 7315234859) (lf 1117012567442522202) (lf 7315234859) (lf 7315234859)) (node (lf 7583948873) (lf 7379535399074901999670) (lf 7583948873) (lf 7583948873)) (node (lf 70926084186217) (lf 1004410480989077554) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12013756563) (lf 3449251) (lf 8560118005998136262698) (lf 12013756563)) (node (lf 30239992635415) (lf 1008885487811166224) (lf 30239992635415) (lf 30239992635415)) (node (lf 2040023) (lf 1135043453861691456) (lf 2040023) (lf 2040023)) (node (lf 136905775554793) (lf 1004418178912763974) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698127515) (lf 1080971123154092056) (lf 8117450201319434911804) (lf 14698127515)) (node (lf 8389140541) (lf 8043681219631762702360) (lf 8389140541) (lf 8389140541)) (node (lf 1843423) (lf 1004384089891045384) (lf 1843423) (lf 1843423)) (node (lf 2105595) (lf 666607518889443336) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9597689991) (lf 3178789) (lf 9002812825677532119052) (lf 9597689991)) (node (lf 15100813469) (lf 981886984287633466) (lf 15100813469) (lf 15100813469)) (node (lf 13490512069) (lf 1116992771199516716) (lf 13490512069) (lf 13490512069)) (node (lf 15638241481) (lf 122605479493652) (lf 15638241481) (lf 15638241481))) (node (node (lf 10537246853) (lf 3162451) (lf 891794097328144404) (lf 10537246853)) (node (lf 11745419407) (lf 684626311150501904) (lf 11745419407) (lf 11745419407)) (node (lf 50033618214931) (lf 8265105215404137693238) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662515) (lf 1004413779926663224) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 3473791) (lf 8560235099588448108586) (lf 1237015)) (node (lf 4362543159) (lf 9298086833846011674640) (lf 4362543159) (lf 4362543159)) (node (lf 51133398278219) (lf 9150593976835685220424) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615723) (lf 111063493083210) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127537679366701088780) (lf 981874339434151964) (lf 8560199085085080240196) (lf 85837127537679366701088780)) (node (lf 516155) (lf 8265123213309972791320) (lf 516155) (lf 516155)) (node (lf 942187) (lf 990866691188293640) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 7231925392399170682888) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 8117450172732132589576) (lf 155659)) (node (lf 8117414157133615939732) (lf 117658683621420) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1613893) (lf 7379517370382741323804) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 860290892316508172) (lf 7047258181) (lf 7047258181))) (node (node (lf 10268778631) (lf 3277107) (lf 1098955282677858316) (lf 10268778631)) (node (lf 12282290311) (lf 927851485340483656) (lf 12282290311) (lf 12282290311)) (node (lf 15772377291) (lf 981897974504865836) (lf 15772377291) (lf 15772377291)) (node (lf 62129722712109) (lf 1099000915765919782) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 7600842263877932630150) (lf 3539297) (lf 801732000385220646) (lf 7600842263877932630150)) (node (lf 837769598262853778) (lf 9297861653864642740240) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14161584277) (lf 8265069188806141919290) (lf 14161584277) (lf 14161584277)) (node (lf 1135043461982863588) (lf 1044940129527726140) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 31337759285257) (lf 900827137522073616) (lf 9002902918560800620594) (lf 31337759285257)) (node (lf 94905178124558541550665770) (lf 8855139800492854706200) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1567305453124927516) (lf 8855419057754612645974) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 68727329235005) (lf 127556167499880) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 7158066364012550996100) (lf 3293453) (lf 6124985642184786214924) (lf 7158066364012550996100)) (node (lf 1319067) (lf 900815587818102830) (lf 1319067) (lf 1319067)) (node (lf 56630687883271) (lf 8265042150715703230492) (lf 56630687883271) (lf 56630687883271)) (node (lf 7047274535) (lf 1098983321835044876) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885902347) (lf 3506497) (lf 6789203541226405904404) (lf 2885902347)) (node (lf 10994736874783114616842) (lf 1080977171206242382) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 7449731147) (lf 1135039055815114796) (lf 7449731147) (lf 7449731147)) (node (lf 16175194319) (lf 1044957720505810986) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 3342701) (lf 1044926380263669798) (lf 3422724115)) (node (lf 7852236857) (lf 7896026197850478526480) (lf 7852236857) (lf 7852236857)) (node (lf 12617996332616565440534) (lf 981902372551442496) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577650871) (lf 1044942878508122180) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393353) (lf 107212584615960) (lf 9002893914660080746552) (lf 12416393353)) (node (lf 4362575931) (lf 8264961083723387158552) (lf 4362575931) (lf 4362575931)) (node (lf 16980386013) (lf 9298276029010826690656) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054572732) (lf 8117197971152999383048) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13221601413) (lf 3375389) (lf 8560036924712169029644) (lf 13221601413)) (node (lf 2214830105) (lf 1008906383028650038) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 9150666010240467468316) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196222757368004680) (lf 1004411578487455764) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 24740957921293) (lf 3195211) (lf 7305757411287486660628) (lf 24740957921293)) (node (lf 7315234829) (lf 1080987063388209219) (lf 7315234829) (lf 7315234829)) (node (lf 7583948817) (lf 1080963973643763766) (lf 7583948817) (lf 7583948817)) (node (lf 13577380161132323242088) (lf 1004423675128807474) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1220629) (lf 3187075) (lf 7453331375972059414570) (lf 1220629)) (node (lf 101717107957927) (lf 7600959357463881646096) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711868569) (lf 8855365006862502707272) (lf 16711868569) (lf 16711868569)) (node (lf 16712130745) (lf 1044943972181205062) (lf 16712130745) (lf 16712130745))) (node (node (lf 14698111115) (lf 1134990677303123992) (lf 8560181066288524214332) (lf 14698111115)) (node (lf 4094009373) (lf 9298059816646293913624) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 1004400582565707784) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 6789149491433807593480) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 8117396131735627300876) (lf 11208351879)) (node (lf 1008894837687255184) (lf 1135009371618508858) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 13490512009) (lf 1080966172666970156) (lf 13490512009) (lf 13490512009)) (node (lf 16712016073) (lf 1004396186532397094) (lf 16712016073) (lf 16712016073))) (node (node (lf 3154255887) (lf 3424599) (lf 8560235087493820203028) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 7379382255796850196496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470512453668770955282) (lf 9150593966940080570422) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846315699) (lf 1044940129259290680) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838675991) (lf 10939293740) (lf 9003056036550084984874) (lf 5838675991)) (node (lf 66524816023607) (lf 9298122862643030704144) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357961242) (lf 9298276015816687157320) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255266875) (lf 1099000918181838922) (lf 8255266875) (lf 8255266875))) (node (node (lf 86322065875085) (lf 1080953531236483100) (lf 1098986069003436100) (lf 86322065875085)) (node (lf 1564855) (lf 8855446045267516456984) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 1044957718224109576) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 6936804508817045258248) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 7453376393276635529224) (lf 1204357)) (node (lf 270363) (lf 123158389325868) (lf 270363) (lf 270363)) (node (lf 11953940559313576148996) (lf 8264979100320919928860) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 893029) (lf 891817738975625228) (lf 893029) (lf 893029))) (node (node (lf 13490004101) (lf 3424567) (lf 6936723450620822208532) (lf 13490004101)) (node (lf 1368201) (lf 1008916278633300040) (lf 1368201) (lf 1368201)) (node (lf 14832722117) (lf 1135020364117164076) (lf 14832722117) (lf 14832722117)) (node (lf 13429788193594314408036) (lf 860290894329774122) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 18143082815497) (lf 3260771) (lf 7305739406784581795878) (lf 18143082815497)) (node (lf 8929061901273685835922) (lf 79169132527632) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810581) (lf 9150666026733141884986) (lf 1810581) (lf 1810581)) (node (lf 8121147479) (lf 1098983325056270396) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330428900450345598984) (lf 981874338628845584) (lf 1098976173398786098) (lf 10330428900450345598984)) (node (lf 103916399648923) (lf 83567179038744) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305051) (lf 9150593984532266614870) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672121417788) (lf 1099005860212703327) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 73733) (lf 3178773) (lf 6936642381429482881036) (lf 73733)) (node (lf 1826977) (lf 981880387217866798) (lf 1826977) (lf 1826977)) (node (lf 98531217821732469624815622) (lf 8043708243428550230044) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 1004393986301149204) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403029131) (lf 3195205) (lf 801722104780570644) (lf 10403029131)) (node (lf 129204361715851) (lf 1008923977362178134) (lf 129204361715851) (lf 129204361715851)) (node (lf 113813078204559) (lf 7896107279136445759534) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 1098983323848310826) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570256915) (lf 3482023) (lf 8560090984400371990570) (lf 5570256915)) (node (lf 499733) (lf 9297978747454954586128) (lf 499733) (lf 499733)) (node (lf 16577650899) (lf 1080983764853276736) (lf 16577650899) (lf 16577650899)) (node (lf 70926621122665) (lf 107759388057668) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 6107144219) (lf 89620398735384) (lf 8560199078488010473528) (lf 6107144219)) (node (lf 4094124077) (lf 8264979098121896673304) (lf 4094124077) (lf 4094124077)) (node (lf 1810589) (lf 107764958093380) (lf 1810589) (lf 1810589)) (node (lf 1056879) (lf 6124985639985762959368) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1006706695) (lf 3490077) (lf 6936741460621285212172) (lf 1006706695)) (node (lf 2214797329) (lf 1116992774085738550) (lf 2214797329) (lf 2214797329)) (node (lf 40136939708425) (lf 900815587817930796) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404873) (lf 1004418175557320724) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887652997285959254020) (lf 3342667) (lf 8560136008302017871892) (lf 9887652997285959254020)) (node (lf 61026049810471) (lf 1135030262339436640) (lf 61026049810471) (lf 61026049810471)) (node (lf 7584096273) (lf 8043681236124437119030) (lf 7584096273) (lf 7584096273)) (node (lf 1990771) (lf 1098983324385181746) (lf 1990771) (lf 1990771))) (node (node (lf 86321931657363) (lf 3416479) (lf 846770195682263082) (lf 86321931657363)) (node (lf 100617327796375) (lf 8855337954478412857360) (lf 100617327796375) (lf 100617327796375)) (node (lf 2040009) (lf 8265105225299742343240) (lf 2040009) (lf 2040009)) (node (lf 16712114409) (lf 122608834936902) (lf 16712114409) (lf 16712114409))) (node (node (lf 51129237069845) (lf 783715955829489692) (lf 8560280145480326545468) (lf 51129237069845)) (node (lf 139100906021021) (lf 8855364980474223640600) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101304993) (lf 882780300131205128) (lf 15101304993) (lf 15101304993)) (node (lf 2056383) (lf 6936741458422261956616) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13356032135) (lf 3309863) (lf 7231970430594467725324) (lf 13356032135)) (node (lf 827437) (lf 113262784528448) (lf 827437) (lf 827437)) (node (lf 128106595131529) (lf 117653516058668) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255283307) (lf 1004403883113906214) (lf 8255283307) (lf 8255283307))) (node (node (lf 3154239495) (lf 3490139) (lf 9003001981259928535060) (lf 3154239495)) (node (lf 1974417) (lf 8264825971336519286800) (lf 1974417) (lf 1974417)) (node (lf 14430134419) (lf 900822184887844922) (lf 14430134419) (lf 14430134419)) (node (lf 68727597867123) (lf 122607895412792) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10268893319) (lf 878285499884830736) (lf 8560118010396182773810) (lf 10268893319)) (node (lf 8120639513) (lf 8855446040869469945872) (lf 8120639513) (lf 8120639513)) (node (lf 120410684874907) (lf 9150548944137946316878) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 1044957723190165586) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730843) (lf 1135014318951071772) (lf 1098987168515063878) (lf 121508719730843)) (node (lf 96718788228421268288241696) (lf 9298239960631389061144) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990887) (lf 1098983321566609416) (lf 1990887) (lf 1990887)) (node (lf 8657969217) (lf 8560117987306438590472) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 9002902895471056437256) (lf 1204359)) (node (lf 778273) (lf 136352529055788) (lf 778273) (lf 778273)) (node (lf 13490495621) (lf 981870486714056732) (lf 13490495621) (lf 13490495621)) (node (lf 16443580645) (lf 990868890211549196) (lf 16443580645) (lf 16443580645))) (node (node (lf 13490135177) (lf 3440955) (lf 9002758786880050085908) (lf 13490135177)) (node (lf 1515657) (lf 1080973869248479299) (lf 1515657) (lf 1515657)) (node (lf 14765605060) (lf 1008926169741606956) (lf 14765605060) (lf 14765605060)) (node (lf 13429788193594314358828) (lf 1004410480452206634) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9731956877) (lf 3228009) (lf 7231970444888118886438) (lf 9731956877)) (node (lf 499763) (lf 1008885487811002384) (lf 499763) (lf 499763)) (node (lf 16443482309) (lf 1080973869248479296) (lf 16443482309) (lf 16443482309)) (node (lf 16712130803) (lf 891820484734795844) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893321) (lf 1080953530431176720) (lf 8117414170323392626744) (lf 10268893321)) (node (lf 102816351084699) (lf 1008889885857513496) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353243) (lf 8855446081551400173658) (lf 16980353243) (lf 16980353243)) (node (lf 139105067049149) (lf 134155384815724) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4630618117) (lf 3293461) (lf 9002677717688710758412) (lf 4630618117)) (node (lf 1826971) (lf 1135002774548742190) (lf 1826971) (lf 1826971)) (node (lf 118210990497927) (lf 8043744272225569259548) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 860288693830090772) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624270987) (lf 3342661) (lf 7305739396888977145876) (lf 13624270987)) (node (lf 1053944578863022218) (lf 1008926174237950042) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998050958) (lf 9150512897748741242926) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1974385) (lf 860290894866645042) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 3252619) (lf 7305739408983605051434) (lf 12013707411)) (node (lf 11363716799950966112276) (lf 900799095143661584) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 135804116066455) (lf 1117015860944044096) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710259515448) (lf 1099000917779185732) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85232590957988797898440714) (lf 927848735823216664) (lf 1044936275868319800) (lf 85232590957988797898440714)) (node (lf 68723570860077) (lf 1080947480969347096) (lf 68723570860077) (lf 68723570860077)) (node (lf 794719) (lf 860264503768612872) (lf 794719) (lf 794719)) (node (lf 974959) (lf 7231790284410349322248) (lf 974959) (lf 974959)))) (node (node (node (lf 2617368583) (lf 3440927) (lf 765688909715030028) (lf 2617368583)) (node (lf 6509830161) (lf 107214866481210) (lf 6509830161) (lf 6509830161)) (node (lf 7047028805) (lf 900819985864507436) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803301) (lf 1044916484390510612) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10537246859) (lf 3244369) (lf 8560172037099036901396) (lf 10537246859)) (node (lf 11142328850567594819598) (lf 1135039058432458864) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1513271053890732048) (lf 9298059833138968330294) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 8255332435) (lf 1004406083345154104) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537345173) (lf 3359103) (lf 882798992701292586) (lf 10537345173)) (node (lf 9076653869361651925142) (lf 8043708236831480463376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950489) (lf 8855419050058031251528) (lf 16711950489) (lf 16711950489)) (node (lf 16712016057) (lf 1004423676739420234) (lf 16712016057) (lf 16712016057))) (node (node (lf 51129237020685) (lf 107212853215260) (lf 9003056046445689634876) (lf 51129237020685)) (node (lf 138551150198940) (lf 8265105198911463276568) (lf 138551150198940) (lf 138551150198940)) (node (lf 876645) (lf 909832137216704520) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 8560054936911655288840) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13745036271621) (lf 3309867) (lf 7305793435686459179020) (lf 13745036271621)) (node (lf 1324087980348203014) (lf 123156241842240) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 12175328519692063694914) (lf 138546787123244) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255266891) (lf 1004413778718703654) (lf 8255266891) (lf 8255266891))) (node (node (lf 9731956871) (lf 3293533) (lf 6789167522324991524902) (lf 9731956871)) (node (lf 3691405331) (lf 702640709660016656) (lf 3691405331) (lf 3691405331)) (node (lf 133605361344659) (lf 1135009369000771642) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724936103172250681444) (lf 882810542942093372) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14429642899) (lf 79169333854224) (lf 8117414167024857743410) (lf 14429642899)) (node (lf 136901614297241) (lf 9298239956233342550032) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956933029609626) (lf 9150566958536455831630) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 1099000918718709842) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506840682637) (lf 107214597963820) (lf 1099005860212736104) (lf 121506840682637)) (node (lf 565315) (lf 900805692213264412) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 666609717040283660) (lf 1925315) (lf 1925315)) (node (lf 17249050849) (lf 7305757404690416893960) (lf 17249050849) (lf 17249050849)))))) (node (node (node (node (node (lf 548869) (lf 3162371) (lf 9002857859474782650376) (lf 548869)) (node (lf 121508719730829) (lf 109962102112300) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630403) (lf 1080949679992438812) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 860285394758287372) (lf 1876069) (lf 1876069))) (node (node (lf 9740205143286557491204) (lf 3408175) (lf 8560280119092047478796) (lf 9740205143286557491204)) (node (lf 12282355879) (lf 136352529055808) (lf 12282355879) (lf 12282355879)) (node (lf 14698537163) (lf 1080973869248479276) (lf 14698537163) (lf 14698537163)) (node (lf 16846250155) (lf 122606687453222) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745222791) (lf 3473761) (lf 9002776811174164250662) (lf 11745222791)) (node (lf 133603213631667) (lf 8264843985735028801552) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728661) (lf 9150485882748046737466) (lf 1728661) (lf 1728661)) (node (lf 16980582645) (lf 1004418178241675324) (lf 16980582645) (lf 16980582645))) (node (node (lf 1253401) (lf 107212047908880) (lf 8560172053591711318066) (lf 1253401)) (node (lf 32439015923739) (lf 7600761203478323494936) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718605853) (lf 9150666037728258162766) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889492573) (lf 122610311331932) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1597579) (lf 3326217) (lf 1044909887589253128) (lf 1597579)) (node (lf 778263) (lf 95668450885678) (lf 778263) (lf 778263)) (node (lf 56630687899719) (lf 7600959364060951412764) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449944167) (lf 105012756578316) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885787659) (lf 3408193) (lf 8560054943508725055508) (lf 2885787659)) (node (lf 32438747504683) (lf 1135017070347386952) (lf 32438747504683) (lf 32438747504683)) (node (lf 14765555852) (lf 1117015860944044076) (lf 14765555852) (lf 14765555852)) (node (lf 7449731119) (lf 1004423674591936554) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715081) (lf 3244397) (lf 882796793678037030) (lf 10805715081)) (node (lf 7852154901) (lf 9150368766067990708240) (lf 7852154901) (lf 7852154901)) (node (lf 1761367) (lf 1080977167783411776) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 1004418178778546244) (lf 16577880247) (lf 16577880247))) (node (node (lf 12416393365) (lf 1135014318145765392) (lf 8117450199120411656248) (lf 12416393365)) (node (lf 9224227824150619963546) (lf 7379517368183718068248) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843421) (lf 9298276025712291807322) (lf 1843421) (lf 1843421)) (node (lf 1153060609606975676) (lf 6936606350433440595976) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 10000343173) (lf 3490073) (lf 7231871351402665394188) (lf 10000343173)) (node (lf 1826959) (lf 927841589735833654) (lf 1826959) (lf 1826959)) (node (lf 7896134315035445444742) (lf 9150566931048665137180) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751488355205487820872) (lf 882786897200971796) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1155085) (lf 3293511) (lf 828743702544842772) (lf 1155085)) (node (lf 59926403964941) (lf 1135026963804553306) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302198289) (lf 900819985864589366) (lf 5302198289) (lf 5302198289)) (node (lf 7584194665) (lf 891817741525762098) (lf 7584194665) (lf 7584194665))) (node (node (lf 14161240211) (lf 3473785) (lf 828755797172748330) (lf 14161240211)) (node (lf 65424633258023) (lf 1080943082922835984) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761433) (lf 7896134315027861192776) (lf 1761433) (lf 1761433)) (node (lf 16712130805) (lf 990900776048754758) (lf 16712130805) (lf 16712130805))) (node (node (lf 12550627475) (lf 1116982327987077144) (lf 8560172059089269456956) (lf 12550627475)) (node (lf 35738221912093) (lf 8265042148516679974936) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827035) (lf 1004393985495842824) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 9002677715489687502856) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10134560903) (lf 3195173) (lf 6936804511016068513804) (lf 10134560903)) (node (lf 10805780625) (lf 1008908582051905594) (lf 10805780625) (lf 10805780625)) (node (lf 128106595147973) (lf 102258876825644) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803273) (lf 1098983322371915796) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 702640716170477700) (lf 3227987) (lf 9002902902068126203924) (lf 702640716170477700)) (node (lf 16040452263) (lf 6715299469142098378768) (lf 16040452263) (lf 16040452263)) (node (lf 12470512453668972421186) (lf 8855401025763917086774) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880275) (lf 945857083193573432) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910035) (lf 3506559) (lf 8560280135584721895466) (lf 1677910035)) (node (lf 3825655833) (lf 8043744265628499492880) (lf 3825655833) (lf 3825655833)) (node (lf 67626206978131) (lf 9298167929425630068808) (lf 67626206978131) (lf 67626206978131)) (node (lf 8389615707) (lf 111057922941002) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280084) (lf 981891931620196380) (lf 9003002007648207601732) (lf 85837127663781805736280084)) (node (lf 516151) (lf 8855419023669752184856) (lf 516151) (lf 516151)) (node (lf 13060808272824844976194) (lf 1004423672310235144) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8658067569) (lf 8560090965708674318344) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 9518817189505810874372) (lf 3227907) (lf 8560172030501967134728) (lf 9518817189505810874372)) (node (lf 8117414157133615939724) (lf 117660831105068) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1459221259681833026) (lf 9150404801462079504412) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 860261) (lf 882810539720867852) (lf 860261) (lf 860261))) (node (node (lf 13490004103) (lf 3424565) (lf 6272640663966070390804) (lf 13490004103)) (node (lf 15503646887) (lf 927851487487967304) (lf 15503646887) (lf 15503646887)) (node (lf 14698504331) (lf 1008919572671741996) (lf 14698504331) (lf 14698504331)) (node (lf 68726792478765) (lf 860285396771553322) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1187857) (lf 3162467) (lf 9002812839971183280166) (lf 1187857)) (node (lf 1089973376620322978) (lf 783705503087034384) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16443400341) (lf 9150512904345811009594) (lf 16443400341) (lf 16443400341)) (node (lf 2023543) (lf 1044957721713770556) (lf 2023543) (lf 2023543))) (node (node (lf 84626873552489231146975240) (lf 927831143100301328) (lf 9002920932959310135346) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665754) (lf 9150287705672744402968) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441861148) (lf 9150566962934502342742) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68726792364093) (lf 127550597431391) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1089541) (lf 3326221) (lf 6272559594774731063308) (lf 1089541)) (node (lf 1319063) (lf 900827139535339566) (lf 1319063) (lf 1319063)) (node (lf 98531217821735768226848834) (lf 8855337961075482624028) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449927751) (lf 1098955282677751820) (lf 7449927751) (lf 7449927751))) (node (node (lf 5033385995) (lf 3522881) (lf 6936777493816350752788) (lf 5033385995)) (node (lf 10994736881380184383498) (lf 1080977173353726030) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 7449731143) (lf 1135043453861691436) (lf 7449731143) (lf 7449731143)) (node (lf 16175194287) (lf 105014769844266) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570207763) (lf 3285391) (lf 1098969576329019430) (lf 5570207763)) (node (lf 466965) (lf 8043600150440423374864) (lf 466965) (lf 466965)) (node (lf 12618104422856248672278) (lf 1008923970718318656) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9150697582724241866934) (lf 1044942872669577284) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6789122479188201341064) (lf 783715955561054232) (lf 8560181064089500958776) (lf 6789122479188201341064)) (node (lf 35738222026797) (lf 8855256894083166552088) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101304989) (lf 9298276037806919712880) (lf 15101304989) (lf 15101304989)) (node (lf 1153060609204125884) (lf 8559919828922833928200) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 13221666949) (lf 3391773) (lf 747674511205515276) (lf 13221666949)) (node (lf 2214830097) (lf 1008913531129298998) (lf 2214830097) (lf 2214830097)) (node (lf 1646665) (lf 9298239962830412316700) (lf 1646665) (lf 1646665)) (node (lf 13282196226605860044872) (lf 909808494965243924) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 9887580933094851559428) (lf 3244363) (lf 7453331363877431509012) (lf 9887580933094851559428)) (node (lf 11068532865973856059404) (lf 1080987068958376032) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7584096329) (lf 1116992771199598646) (lf 7584096329) (lf 7584096329)) (node (lf 16175194345) (lf 1044940128856637490) (lf 16175194345) (lf 16175194345))) (node (node (lf 1677893651) (lf 3219847) (lf 7748479281151949111338) (lf 1677893651)) (node (lf 101717107957911) (lf 7896107262643771342864) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843401) (lf 9150512912042392404040) (lf 1843401) (lf 1843401)) (node (lf 141303956283625) (lf 1044957722384859206) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698373275) (lf 1135014318682636312) (lf 891816087560699964) (lf 14698373275)) (node (lf 8389107757) (lf 7896134288639582126104) (lf 8389107757) (lf 8389107757)) (node (lf 8657838173) (lf 860288693024784392) (lf 8657838173) (lf 8657838173)) (node (lf 2056439) (lf 6936723444023752441864) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355835527) (lf 3326245) (lf 8560117989505461846028) (lf 13355835527)) (node (lf 1368227) (lf 109962102112320) (lf 1368227) (lf 1368227)) (node (lf 128106595147913) (lf 1135009369000722476) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063176) (lf 860285396503117862) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5301739535) (lf 3490135) (lf 9002956945263654748180) (lf 5301739535)) (node (lf 1433745) (lf 7600743184681767469072) (lf 1433745) (lf 1433745)) (node (lf 102158438020456222074355730) (lf 9298167919530025418806) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16309182643) (lf 1044936275599810616) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691175955) (lf 102265520676922) (lf 1098971775352274986) (lf 3691175955)) (node (lf 66524279136281) (lf 8265123208911926280208) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357895706) (lf 8043744299713359953998) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 990907373118521426) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386186389) (lf 1116982328255512604) (lf 8560280150977884684358) (lf 103914386186389)) (node (lf 1564847) (lf 9150593950447406153752) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 105012488142856) (lf 1876163) (lf 1876163)) (node (lf 8658034785) (lf 7231952413996934955016) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 8117459179931387346952) (lf 1335429)) (node (lf 270359) (lf 131952334995500) (lf 270359) (lf 270359)) (node (lf 1459221259480481796) (lf 8855274910680699322396) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852564549) (lf 1004411577950584844) (lf 7852564549) (lf 7852564549))) (node (node (lf 10268844169) (lf 3506487) (lf 7231871355800711905300) (lf 10268844169)) (node (lf 1908903) (lf 1008916274136809539) (lf 1908903) (lf 1908903)) (node (lf 13624713357) (lf 1008923970718318636) (lf 13624713357) (lf 13624713357)) (node (lf 13429734148749317144620) (lf 1004406082405629994) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1140957193) (lf 3309923) (lf 8560118003799113007142) (lf 1140957193)) (node (lf 466995) (lf 900799095143497744) (lf 466995) (lf 466995)) (node (lf 2007237) (lf 927851479636181056) (lf 2007237) (lf 2007237)) (node (lf 8121147447) (lf 1098981670956818492) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428900450345582600) (lf 981891930814890000) (lf 7231970454783723536440) (lf 10330428900450345582600)) (node (lf 138001394393267) (lf 900803493190008856) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101305051) (lf 9298167937122211463254) (lf 15101305051) (lf 15101305051)) (node (lf 114852565098911132447113276) (lf 1099005867393450088) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630585349) (lf 3195157) (lf 7231790286609372577804) (lf 4630585349)) (node (lf 1269911) (lf 1008901984982138926) (lf 1269911) (lf 1269911)) (node (lf 118211393167559) (lf 8265069172313467502620) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257863) (lf 860280997248581652) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476770955) (lf 3227973) (lf 9002812830075578630164) (lf 11476770955)) (node (lf 837765199679471754) (lf 1080981571400237142) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532717199) (lf 8265042160611307880494) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911023) (lf 1098971775352168490) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570453523) (lf 3539313) (lf 9002812842170206535722) (lf 5570453523)) (node (lf 958525) (lf 7379535378184181071888) (lf 958525) (lf 958525)) (node (lf 16577650887) (lf 1117012562409111616) (lf 16577650887) (lf 16577650887)) (node (lf 66528306077753) (lf 122608700719172) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959644179) (lf 107212584779800) (lf 9002920936257845018680) (lf 3959644179)) (node (lf 4094124061) (lf 900803493190172696) (lf 4094124061) (lf 4094124061)) (node (lf 16980353181) (lf 122608834625599) (lf 16980353181) (lf 16980353181)) (node (lf 1056863) (lf 6567707497755597504520) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1543577607) (lf 3522845) (lf 7231889365801174908940) (lf 1543577607)) (node (lf 4362346521) (lf 1135007172595253302) (lf 4362346521) (lf 4362346521)) (node (lf 7047028807) (lf 1008901980485435436) (lf 7047028807) (lf 7047028807)) (node (lf 16175145191) (lf 990873288258060308) (lf 16175145191) (lf 16175145191))) (node (node (lf 9887652997286160605188) (lf 3490127) (lf 846758101054357524) (lf 9887652997286160605188)) (node (lf 11142112669538808283150) (lf 1135030264486920288) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1513271053890732104) (lf 8265042165009354391606) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 7852679251) (lf 1098976173398679602) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268876947) (lf 3441021) (lf 9002857878166480322602) (lf 10268876947)) (node (lf 135801968418983) (lf 9150485859658302554128) (lf 135801968418983) (lf 135801968418983)) (node (lf 1646745) (lf 8855401035659521736776) (lf 1646745) (lf 1646745)) (node (lf 16712114361) (lf 1098987168514957382) (lf 16712114361) (lf 16712114361))) (node (node (lf 51129505521685) (lf 819744752848519196) (lf 990895279363031100) (lf 51129505521685)) (node (lf 12685099164) (lf 9150512885654113337368) (lf 12685099164) (lf 12685099164)) (node (lf 17248821409) (lf 1004410478170505224) (lf 17248821409) (lf 17248821409)) (node (lf 2023663) (lf 7231889363602151653384) (lf 2023663) (lf 2023663)))) (node (node (node (lf 7305658333200028598407) (lf 3326247) (lf 8560136003903971360780) (lf 7305658333200028598407)) (node (lf 160535408902148) (lf 117660831105088) (lf 160535408902148) (lf 160535408902148)) (node (lf 15638012041) (lf 123151745286188) (lf 15638012041) (lf 15638012041)) (node (lf 7315742795) (lf 1004406082137194534) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301723143) (lf 3195229) (lf 1044916484659019796) (lf 5301723143)) (node (lf 16107552912) (lf 8855121781696298680336) (lf 16107552912) (lf 16107552912)) (node (lf 16309248211) (lf 981886979388473402) (lf 16309248211) (lf 16309248211)) (node (lf 8121131123) (lf 1098983324787834936) (lf 8121131123) (lf 8121131123))) (node (node (lf 12282175639) (lf 734172510832263184) (lf 828760195219259442) (lf 12282175639)) (node (lf 66524816023577) (lf 9150593946049359642640) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675210) (lf 9298122896727891165262) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 115455969452114) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521223348365) (lf 95668450738220) (lf 8560280153176907939914) (lf 88521223348365)) (node (lf 11806492703664705601568) (lf 9298275989428408090648) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892547) (lf 1098953083654496264) (lf 1892547) (lf 1892547)) (node (lf 8657838145) (lf 828737105475076104) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 8560199052099731406856) (lf 1335431)) (node (lf 221207) (lf 138549404860460) (lf 221207) (lf 221207)) (node (lf 1876165) (lf 1008892084880932892) (lf 1876165) (lf 1876165)) (node (lf 15638241477) (lf 1004423672578670604) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379382255801213173892) (lf 3473723) (lf 6789167512429386874900) (lf 7379382255801213173892)) (node (lf 1908921) (lf 1080973874818842696) (lf 1908921) (lf 1908921)) (node (lf 120959836651660) (lf 1080983764853276716) (lf 120959836651660) (lf 120959836651660)) (node (lf 1957999) (lf 891817740988891178) (lf 1957999) (lf 1957999))) (node (node (lf 9731956873) (lf 3309929) (lf 8117414160427787976742) (lf 9731956873)) (node (lf 4094058517) (lf 1080943082922672144) (lf 4094058517) (lf 4094058517)) (node (lf 14832672917) (lf 1117002666804314176) (lf 14832672917) (lf 14832672917)) (node (lf 16712130791) (lf 1004411581708681284) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416393367) (lf 1080971122617221136) (lf 8560136028093227171896) (lf 12416393367)) (node (lf 138001260109995) (lf 1080947480969183256) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832853149) (lf 9150593986731289870426) (lf 14832853149) (lf 14832853149)) (node (lf 141304224719037) (lf 5460866824533992112136) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 172037) (lf 3326229) (lf 6272640659568023879692) (lf 172037)) (node (lf 1237135) (lf 100066497396790) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 8265105201110486532124) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 1004403881905946644) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 3162439) (lf 7453313349478921994260) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 1008926176385433690) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998018190) (lf 8265105211006091182126) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856946281) (lf 1004406082942500914) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161191059) (lf 3375481) (lf 7453313361573549899818) (lf 14161191059)) (node (lf 1499191) (lf 927820693310537744) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1135030259721961536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164280) (lf 909835989198389318) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10537361555) (lf 963859940656201752) (lf 9003056044246666379320) (lf 10537361555)) (node (lf 68723570860061) (lf 1116976278525181976) (lf 68723570860061) (lf 68723570860061)) (node (lf 778331) (lf 1004379691844468744) (lf 778331) (lf 778331)) (node (lf 974943) (lf 7305577260705321746440) (lf 974943) (lf 974943)))) (node (node (node (lf 4764852231) (lf 3473695) (lf 9002776796880513089548) (lf 4764852231)) (node (lf 6510092321) (lf 900822190994817082) (lf 6510092321) (lf 6510092321)) (node (lf 4899512329) (lf 963870381587218476) (lf 4899512329) (lf 4899512329)) (node (lf 132506789388489) (lf 1044957719029415956) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 86321394720901) (lf 3260753) (lf 882786898073387028) (lf 86321394720901)) (node (lf 11745452199) (lf 1135043456478969976) (lf 11745452199) (lf 11745452199)) (node (lf 1513271053890682896) (lf 8265069186607118663734) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 7718199347) (lf 882810542673657912) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268876933) (lf 3383707) (lf 8560181056392919564330) (lf 10268876933)) (node (lf 9076653869361651826838) (lf 8265069165716397735952) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711753881) (lf 9150566955237920948296) (lf 16711753881) (lf 16711753881)) (node (lf 9445854497302812360888) (lf 1044946177043005514) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51131384569877) (lf 900809546141335580) (lf 1098981670956924988) (lf 51131384569877)) (node (lf 138551150198940) (lf 8855401009271242670104) (lf 138551150198940) (lf 138551150198940)) (node (lf 876647) (lf 1004413776705437704) (lf 876647) (lf 876647)) (node (lf 1958079) (lf 765686710691774472) (lf 1958079) (lf 1958079)))) (node (node (node (lf 40133852274697) (lf 3375405) (lf 8560172032700990390284) (lf 40133852274697)) (node (lf 1324114369164197927) (lf 123158389325888) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 12175256455500754599946) (lf 927851479636181036) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7181262891) (lf 1004418176765280294) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745239183) (lf 3318163) (lf 6936741474914936373286) (lf 11745239183)) (node (lf 3959840787) (lf 702640711002193936) (lf 3959840787) (lf 3959840787)) (node (lf 8929206034056095482002) (lf 7600959380553625829434) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 882808887433527356) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159239) (lf 783715955024183312) (lf 8560136024794692288562) (lf 12282159239)) (node (lf 16711622809) (lf 9298275985030361579536) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956382669815962) (lf 9298140911126400680014) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 1044956072647655516) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719763613) (lf 102265520603180) (lf 121508719763613) (lf 121508719763613)) (node (lf 581699) (lf 927827290380140572) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 1004384090159480844) (lf 1925283) (lf 1925283)) (node (lf 17249018097) (lf 7453331357280361742344) (lf 17249018097) (lf 17249018097)))))))
set_option maxRecDepth 524288 in
private def p40954 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x217e48b85e684572184115485d90be08aa42cc8630455212e42e822a9037216411541bd909606f2007c81b001d205e40b800e9027204c007480f901e003a405c80b001d201e403800e871f0f941c7439187ca0e422b6c5bf0ad914be2e0852e8a5b170429645318b8214c2258c5c3096111fe200847e89071004241447d880211f2276c40309d917462de85d0a62709c4989530d84be4c32981c3eb260549362e3924ca5f309c497c52ef87d64bba972c0e325c94a763fb929ca59719fc96552b18dde4ac292fc3fd24bd4976139925ca5330f9494c528f87fe4a3a950c5c72541488e2d2922285db0fbc17644c18b96130215bc271056d0aee13882ba857309c415c45778b8e15da249c40909254876139921c8977172c25d44b98b9612e225fc5cb097d0d6e1f6835a86bf0fb41af436187da0d821d4c3eb07510e8e1f583a287430fac1d0429184de0a4215ec27105790c36139830c862309cc18844ff881613fa225c407089514fe2e4853e86b30fb41ac435d87da0d7218ac27306290c3e139830e862709cc18942bf84e20afa226c407089911262038448888b101c2224447880e111a98dc6ad244115fe2e3857e8af7171c2bd45798b8e15e22bec5c70af917662e285d8a623101c98852df84e24b7a109c2730425498e1f69262a63318743864845928a211242dc85b04554c5e0208414a62b17d438648ef921623ba44ac94511294c4e17080bb05754c4603a863f08994c3e0838103005910561fe8414a61b16f43fb85d0a61732ac2648c92a6131dd42d287a8a60f09441d881b303cd215e4588856a5f7097c97d530584ce06ba981c77707454c0635586a90c094bfe1f6817706b1250e4a28942a5fb1f1c3e787a4a5f716f43fb85d1253e0fda97cc4090d12181297bc04b24950e961f583a4a5eb08b411b81aea5e74bc4130823704194bc613081aea5df1ddc1d252958ff64a52976c08725d7247c412c8ff10494ba6203846b0c6e1122973c0ed05b94b9613183d50b724b821d3c3eb074d4b8e1f58777074d4b860e1820ea5bf1a2406182bca5bb1f9437d8792a5a34b4496b52db8c1a193296cc6b70d66181296bc0a7055d4b565bb80cd18954b4e230860d08294b4643c8828a59f1f9c3c948d3880219fc46992caa59b00f420b52cb81620aba20bc613082d22ee47f88ba907b23fc41e52c98da21b3c3f052c7917a20fe451883e897b171408084bca58b1a8c1f480ed05b54b0e3f583f488270ff43098412a583029c93d52bf8c221e2c34d52bda5461fe43f052bb880e172c2e4844ca57302c415652b784ce4ad60808128a567186430a91eca563052427f434987ce0d22041c0370826020c957c82111694a761f1929ca55b00dc20952ab880e01bc085844c861300b4913830906b94aa6452888592be2212953c233048a04a2952c903109f255442752a38ee61dc4302523d8b96042c91e52a18ef213dc2bd529f915a24264858908a53b097c1fc529b8096490401652998ede06ec1c7529787d61dfc94ac6a90fc14a4e2e383eb0f021f82948c7070f51084e377814906210846108822d04254a3e318806308694a3613b928b810a4a264338821929e2082943c7770fc14a163fd87a4a507249c434528191d6257c420527f821e0212408c869102220ac93d527d8f121a6a93dc03124f3045c068440f87fa103a93bc5e71246253448752758cee1a5a939c13d005949c61fe8416a4df039c0f681f7049149b6209869b24d722dc493c93d124d49a60fd812101cd499e4918696903322ec40c926590da09da931c72d03060d72465c8cb129a22ca930c03d0586186c13b41a183420664124525f8c2e010420b525d8dda1e04189525b84a608ac2e8885912be240241dc92f1075496606884cd0d2d1d3e465894d10511d163a2874f0fc1495e0ee80d6a4ab05b438a9253832a1d04928c84712162522927c89112be24fa926c7750af5492e05b80e68d3b1d2c3ac87e08d331a742ee8698a49319dc34d52478bbe192a922c0b705be0aea921c1630046490409280e6a48304ec09c8248a47f18b491d92358c9a21c691a8870a47b1ae425e47af8b961ae426047ad8f5a1f143d7523180e600b290cc2732431001e0038003246121de2e584bc903b207443b48c791fe231a45fc94d1195202640488bea477000491cc62d050148de45f9235929a246243cc94d10f123a646088cc902b20544745233800e000448dc62b08652036406891a911b205444648c1901a2302918c677090148be467893d11cd234e24088d310f948b6465894d124521ce4a7887291a72064469522b834e058a914c94d10e121ee49e887a906324d4418417d82fa0604016522782fe05ec016522582ea05cc01652238eea07142bd52218b8e121c25e521f9132257c4a843f787c60fda90ec13d0621486e04580910059333e066811a974b486c667837506d22e92667d21b199e0d9c5df521b86e60d941b88bb0a43304f43728310a42f08bc11b820ea42b182c39b86fca42708c411c820ea4230cdc8dd520f869a0e02905c26f0bea0c1c1485209a416482419883172305482e194920aa41b1f343e281c307494826904920b866e0c748bc5209a2e20c948d15207a33e1b1c8d0520586e20dcc4e452038f9a1f2c900c06d00e20922208c3fd08213e7e01a803f00763e7a8ffc25f07e9) (ReplayFast.packedGroup 6 0x134412e87fb075e0a9c99688a5110a226416d87bb0d3e0e4436981bb0cd6357ca1893898b424e229b9c5b105e21fec5bb8d3d194e330412d80ed286e359433594391b0616e436987d70fa21eac1d583d51a260a9c9d38887110a226c45283f707e21ec41b1837106ca0e345f78ced05f24dcaa1cc7fb24b550d615383af059e21fc4418885115650d2a1bc0ed04b616c46538ad115a61fec2638d830d5a16e436993890cae19846cf92a30f560eac1ea8d13054e1dbc0dd8391113e226444488a5286b0b6c3da83f6a86750c45bb8d83098e3592a18d43116c6130c5ab543189a2132c6a7542f83864bbaa16c365166550ae12d92c50fea221445283f8a7f74fec0e7936d074d50a611c9313074d50066898ca719821dbca0053ed83661dbc2c2839127da07a2a13c4190b665096243849ca84705c438d822b112e0d22a10c15702be00b2a0fc81509d9507602280e6a82350440e4830ca8370164141541980fe0652a08c21328220c3aa0bc687057950560a8824d03cd504e3b3879490a321440f554118dda15eaa07c047013d50360bd8358a81716d40df815907b20832a04c1bf02b2082aa03c2fb2531501609e830ca807102c2048578a8030a9c96293eb07214ffe0e1820ca4d316d411b817502e64d249c29268a7fb1c6c1a453fb891e07342be53f9803a058a9fac48727e9210e42181e2a7ef05c438d926ea7eb1f143e493f38afa4fc611c8876a7df215c0f453ed90aa22829f5c89b110d4fa6422884aa7cf012c07353e5847215f29f1c80d10c54f8641788bca7bf19349eec80d11694f6e2c1930ca7b309949ce53ab87d64eaa9ebc047252a00b29eac3c727954f4e42288a907f14f463448876a6971dd49a552e18b564b82990c7fd26414db615d82b70d124db29e7c8ed12094f3629184a6a7970fdc0f493c990aa22b29e3c5b3094d4f160df81c124354e7e0d9939ea78706fc0e0802ca73f0efc9cf53c182d606529dfc1c5041d4ef60e192e2a7770a9c44293a6a77306fc0ac820ca76f1f1c3e787aaa76b1a6c417892ca7671ff49d8c7770f554ebe2bc850704194eb639287e0a7571dec1d293a98dd21f829d3c6a705b54e964068866a7471dfc1d345998eea16643d5535987964d629d0c1b3273f1da41c8539d900617629cdc80326894e663f59392a72f160c97d5395883212729c9c3f70f2a4e4649c88a682b7056c0aa802ca71f0a9c1c8538da636121c08481050af213e4016538b91da14c22d8c7fd0b614e263ba9387838a4d2a9c2c0e502c2082a9c1c80d12494e06335925aa6471ff4991537f847e06ba9bec3f5263a06529bdd22706bd4de63c0857ea6ef13c42bf53758e3605c4298537382ee0d729b8c47b09454dbe3bd81c706160ea2428c851108a06429b6c1cf0af94dae427885a90af215c4ad536983761dbc1c85335910a226499a82daa6cf1c0c3d25365860a0d629b1c41909414d860bb835ea6bf1abc369535da6620fda9adc16d03294d663f583f6a6af07142be53558c7e112a9a9c1c307b14d4611c8128a69f06d42c3934d8ece15ba9a5c4870af94d26130815d04154d1e243923ca68b09942d785d8a68709ac9a0c5a70bb14cfe243933d839e1e042be533b84a24ce63fa83f6a66f106425353358f760e42999c69f05b54cc641988aca63f172427892228b6316c498f532f910622aa996c7f707ed4a9695281e8a657145c253532982024c6a993c1b303d124de4578936a64b09ac2ec532384d64c862d485d89087213c421531f84ca176298ec84711594b9e2d5820aa5a71a9c16e52c3902a22e2960c5d10f2a24e448152b981c6082a956c44d08f14a56032806704914a460ac802ca4df08ac48a526d8d5a12fa934c0dd0059496e35686d2a4af12d422652458fd216242e8524382da25a2377c1490dde0c4a8ffc04b2485333e025926e86130fb418449698b7a496a4b3c3fd24d9020e1fe808292cb00d494649638072495a4b0c61124f9257e1278cce92ab00dc96949538ee64a52469c0b111a5253e1f492e6929b0f8c961441787fa105a4a2c3fd255924f633f92b8926b0b1c960491b87fe246a485c04524d123fe3fc929091eb09c492243f987c60fe216dc3e905b512162008484885f0ffc217443587fe10d21a5c3e706950b761f482dc85af0fa416b4481880212021c6c3e507190b661f482d891630f8c8ff43f587c60fd21f9c3e307e50fc61f183f089d7100c275443187fe10c2219c3ff0865139e20184e689df100c27744e9880613a22b7c5bf0add21664588858915f22c4457484991622122115c90b04552156485885491af242c46b48a3921623d2419c90b1065211e4858846801f228c007486f914621ba417c8a3105d209e4518826902f23fc40b48fd91fe23f2470c8ff11c120b647f882c926724d44994889926a2222441c9351105223e4a2888e91db2514476493992aa254a479c95511e5226e4aa889a91032554440491192be244240dc95f103523ae4af88ea9133257c44c489192be2242497c92f127123ee49788fa837b24f40de48f9927a23e246ec93d11b9233e49e88ce905724f441548db929e236a430c94d10c1201e4a6880691cb253447247c392ca1f0a4aec9690f85245e4b087c2922b259c3e1491392c61f0a488c95d0f85179e48a85e6921f244c2f348639222179a430c90f0bcd)) (q (ReplayFast.packedGroup 6 0x1a2406182bea96719e443054b1852e38caa57c67f090152b640a88c4a5134a2413b54ab8b8603e411554a995ce0db457554a78c323e4aa52c5110bb1528e1f683ef294318fc03a8290a93f17cc00d8290a4b321944368869117e20b4493925909015276315842ea93714cca4cc06b0895525e058867f0905525645d92709cdf39bc068549387d60fbca46549198f60dac632547f84020f5a744c6e5061d39ce05380d49cdf20ac4344e33a8fe39bc1918e33062e39cc1928e8907da069ca47c7570701523605b82b6a9171cc41c0548988b618ac02d8434a90f145c3af548588a618ac96d548380861042a40c637089551fe1f583ed061e50143728e3306763a22a3ec3c5129951ee1f28769122151e61dc83c519e951de44888a4a8eb51d4a3b8d4b099a2d4aa3bc4d509922d32a3acb551a9a132c6b15473808620642075471a8e213442618b5aa8e32da42638d70a7531bb49d4546f8ed21e52a36c803264951ae381870b25b151a638a816d0a61519e0718263041d519602c8037010e518e9578410a46309240a19230a8c31c540b687ef04b20644420884711d62524298874128bf108c3218478a8bb073c3c0857aa8b703ec07e802c92bf257c998d33107f151663958360a8af1064292434b8e3605c41a553a187a60a9c9d054518b1207a2a27c16d0e2a14baa26c89b122d2e662648b98a8831e248ea54398a0a14fa429c93310a54a6e05b827125352b6656c84cf0992353aa04c4cf098630e2a00c4c9185d4fb66b084cf1b494f4612981b50b0a4a9695285d0a717094c9f6538986de05ac38b834a99474e24651858518154e262c1858918054dce6af85831ad94cb60c1853e9723160c5c8530b84b20652972c7150e79050e0a3814304914a4612b83c50fd60dc41fa527387d6070c1244d1583860e9a689cd131a2a35a42668d4e9a2b131c2698d869a272dec5b184c516ad343e0e2848d0af9330e2da80e50842129a59dc07f27812c9e2658d2895b716d49c2940900592b666b484c31b0d268e3f986910ece160c3ca441d95b2330c26a841d0b624dcca28943728aa2b6c4d1938916e62d2459d83b50fe6097c1fb9441114a2c9c44c86b9247a501c96f8b331a0f0a1c17649a3934626842dc8d0699872b6c2d89373083a51542dc945115a62b446618d078eee0f540e192ef0f561eb437287c9097e21dc21c848925c9330e2d89373083a2b645bb94552712367c56d8d130376330c1d594011a7a1ae491e825b26724b7c45282ed11320a1ca038cec998716c46899373083a50dc56c8adb28aa330c35c923d25be0bb469e829705260a1c1d78ced06ca481a661c5b126e61074a2a93891b3e344c0dd943715b22ddc1da940095b72b642d89373083a51549c49437020a042408594390d462b6ca2684d515a6513c11c85b919852b6e11c80e90b7226844d18b7315b62cec661c3d524e64bba56dc2a70ede06ec16d888711360ed41c84ad98b624dcc20e9455271216e4a1b8ad915b636a45bd8da304ba343c11c8231020a04240858cc31a0e484c10680e52521341e1ea8d069a1f4dcc2d8841d28aa2dec2dc943728a24cdc2d88da904ba4e246d18adb15b216e406e80e51a1e48f4a298489087610e401681bf1a2a0f5497787ad06164b9638586049a2b514c21b8d9908461ae468a82bd05da350414383af19e24cb40b8871b271622a2687c5b11b5209746618cbd2776341e68a94411a81107620e945905de341a20ec2ef083a341e0718d06997b0aec35893d0883b098c2d88cbd15a62b446538d83098a35942dc80e325ca026c25382ef1a2604a420e8cc1054e03a411c80fb01fa00b49d3820b1a7a04fc443924d1136512c6cf4cbda8b216c49b9945504c64c2c26784c91a9e026c2dc80e325ca04a41778d0f01d2484c65e82a7075634a4351945705b551662d8937328aa098c6d48cab1b0e130c6b485b901c64b9404d82ef1a2a04a466182a701d2484c9d383ab1a82515e442825f114a4cb2a2ad4551b522dec2658d86a8ab515426a84cd1b0551565bb84c916c5514e35c810b097d50dea1b8caaa8a351445bb8b7b099e2d5aa28d45109aa134c6b254519b5213446b4544f89aa34f46898d9f075e06eca00544d95a2135456c52738462484c10680e524e54ff60b893fca8970ebc1539368a89313546b254478cde0a8aa21d405241150ee17d91329a0f50ec9b985b104c64ad404b809b2712341c6a08da91956330c68a94431b45341e6838d3d194e33046898d9f17de1fd415383af0ede06ec12b9445872250f41fb4d07899e347c6448cb91a0e357ca21c25f28830a9c1d7876f03764cb4a1fc391287b226c453543ba6e64b9417b5439998213545935437994e135459053dfa7be1052997d32f059d21fe35183af054e0b3c43f8883110a22ac16d821926714dce17a9372a77b4aa416d53bb87aa4ef29c0c25f26594dce3fd82f126e64e045a48b21164e097ca1b943116c619ac07c85b90da61f443d583ab07aa4cb459d93bb114950de9b993811692097c1788b271642268c4d087fb0d5a1b4c32b8661254616e49c487ab16e60eac1ea932d16762294153876f037622641c85381a6e6132c26882f10ff650e4a1d9381286e50f43bb83d50b721eaa9c0cd1f270234a2a1ecd072702343aa1dccb9270232f2a1ccc892702324aa1bc0ed26e6) (q (ReplayFast.packedGroup 6 0x4e9413b550b822e035aa84c0a901a1541e0d5819f0491541633b95018d8e1a5aa7ec62d00b20a02a7dc393062553d605494f4a9ef18ac22d805b086553d633b84809c0718ac22d8e02a95b13b4a56891aa5af19e416392d6a9cb18b4a0d54d58c56116c32654d188c6533e363864aa99321cc40554c58e5a4cb2769c03b006a3ea271bd2c324e137ee7198e371c0e0c8c6fd4e37a98a38cc71b4e8f8fe20fd4730d49f0e7938dea498e371cc20c8c7694e378c36010c93888bd10de3a3c71b82c5296d3a3e1918e8f058a52c2a62ce331d820c8c72254bd903622929e5c2512795528e09b94a2a96f186c0218276a963186c0218819903249c2a51c6df09d9527e457894aa92b24bc49452618fe21cf44a588af07f13d963f883f880bb02ac02e800e9ebf207445e4f3f80b253aa79cc2070a493bde91482809c670be4719861b0c323ce2719cec71c663cfc77b833b1e363e4a7a8c6790d2d3bde14f833b07d60fb41978ef69e9749c493586969e7f396c79f829f1c793cfe1f583ed1d120d8ca7a8e669def3a2477b4f1b87d60fb47444ecb86763ce2763c3eb07da501274fc059010d38ce1f583ed280a3a7c7638dfb00860ff4408862d07da38cc6e0805908c2255445988bd116a48a4413880d0506021c96d8369030e1cc41c08e3c9c67010c408862d08ba105445a880d1c66192a763ce9f00860fac1f683ef06760c3418780230bf61b9415f8eb51d8e09dc1628f989d8f52544364e9f85f20fac1f694051e720cec7224e338d7a0fbc09182f69c2b0b3413b4ddd8cf225826e4c565090520464088dc91c6653547694dd988c618ac02d94bc9023372471983ed07de3854a5b8dd900f201a414885f3298a204433c8f1a902320446e48e3329464e0c7634dd99c2a11ec7658dd9059a0b1470c4dd99c2a3b2c6ee94b71022183c71994a304ee219c40694bb1bb2219c406886d105a20443078e3329461b1ca5d94b1126a3a7a765d4b71b9238cc24b8ecb058a3c6ea6a8e8e9d973774408860f04ee498478d8dd29c2b372471994a31c2a3b1ea6a8ec69d474a0c34b4e159b9220443078e33297624644048e15270619dca6a8eca9c2b204422b862b1c660b14a64949f1d46380e02d8f4a9b9320443078f5f1c063cfc13b8867101a52ec6e48e15092e38cc7b294ce9e7f372470a84971c063d7c408860f1c66528c7a88f3f29971b1c33b928d8d2e532c4964e15a51a380c7af88110c1e09dc433880d1c2a52ee31586c7297538567018f5f1022183c719829504ee21b441688252946376470a846324f6045c0048084a98f03542c39248a9870fbc17b528d9c063d7c408860f1c66528c7138f51052a4a346f754bf822e0212a5dc4570c9552c6408860f1c66528c70a94fb29fd4a3622d805b022e4a32701ce33293e52c47018eaf85860b347574e039c66527c70182c51c4d52c64088dc9297638cca4f8f5f0c1e52c4a5187df0f9a0fbc24b86d305ee043c7b282c51d3e18ac22d805b0d8e52e604292eb0c953d96408860f1c66528c7a894b91eca18ac22d805b0956202421954bb9c6652eca7b84972992533aa5dce33293e0b0ca614dc99ebe38cc6e494bb29a23c6e4088e3329463c6c315860f08b6016ca5f8276a97737247af88110c1e09dc930c8110c1e38cca51886d1176531c20a4dc99c660a547af94fd1c66527c408860f2946539420a92611b920b146f75261917a21bc719949f1022183ca5194bb1d3e0b1493054fd9c66527c74c82c51e6553de71982951b793d7e71982951bbb00d401d8043102238cca518dd31b7a37646f78457092e001c6ee4f4b895610ca408ce33052a52c47c694b11c6620441629500902352c46f4950510223cb4a7b88bd10de540a408d4b111d22044a828e3329463d2c6f48035092e3d7c25594fd1d5202c4162848129962352a82d4b10c2a3e32408d4b110223e32a80d49f1d5153de01a94f6902352c47108de9059a54047af80a910225412a7bd4f70829541616686152a0700d413b5501a962388416686151bd200d4a5b8ea904ee029c4085233905a49ea474c6790cee3aa4a5b8f5e800f12ac00388e92465386670194b71c3153fe315864aa9fb527c71953838c1218ac22b86c70c964e0c34b54fb9b7a116c70a54f991d21202a7bd4b11c66528c23084551e9553d6198833b1c7953cea188d6492cf1e244b354f1998e0dbc68f54ef8bf60afaa76c7550cdd3c8605380a91d3252dc79054eb806e10549578084a9d300dc45e88b5104e2034043836f25b5539e1b7837718b5539622984611bb1527e1f583ed07de0ae4a4f82b6a9c7183c30d8f2c8c93203432454e182da4b94a6fd2510321537602d8086a9b717ec38654d9830e522aa6bc05b031a021aa6ac3eb07da0fbc187830d0bea00741484f3987d60fb479c8e891d81531e2298461298d534e05380d0a9a30a546e954cf852a37baa66c80d0c95532e4378276a9931f541f587df07da0fbca6285f30d160a4400d82b6a98f0a546ec54c587d60fbc16282b929870a546e454c191761052a5fc86510da219c4048825101a52f648d8085099a192aa5dc0350c56116c02d83ef117a22d4413880d010a192c08786bd05ed49861f5926106460c747138e6128fe3c42a5cc0350c56116c02d83ed103e2464043864d030e0dd439883811de552de1f583ef296b) (ReplayFast.packedGroup 6 0x4ac41918ed08107554c75685c70b9614ac71280b91f22125c24986791e6217ac2fd86130106397c0209271116e249c19782c506763bc434d8f970eae1e1438640838b96171c2958e25092e02e42498f311f22184c2ff87dd0f961b4c2048099034a37b422f85c50b9650842ab805328ea043c041452b813214ac72f95451e1e3e4416687d30f9605745c385211f061eac3c781e11815551604c852b1cbe05747c882cd0c2a554c75686792a9e20a44178879125a4b5c34d83832a89554e2e385cb2aa3030c3448492aa9f00ec2958e5f1f220b34a69954f022e37b2aa7c1a5013155163c283daa80304f45e8c6e5062520e641c8f308a5714ac7c84839889e1144aae8f4e8a5700e4097814d09c214ac5e88f310a2e054c41c88f90a223e5c06387dd0f9608d411e85cb1f06082c3c4859328ae2fae3698b9097a300e40978403258e4b32295c1dd1f0614ac2898f968a57076c78781dd1f06026424a8f3124be0ccc19388bd1de23b4441781ad1bda24d44b08eac81330264215c5151cbe144c29541d78036039a07bc3271cbd03ce07980f7100d02662e28235047a171c2e58f8303ae2e242158bd917e20264aa8442b9f0610ac5e883cf1e1d2f467c185c50b8e075c5c483d91f222f441008e5f058a0c8c75683931da12f461668e248133146c7c185c50b8e075c5c48f970a56397c5c382011c4a0c94768809905863ab44e6c39307b102667c18099085717142158583173910ae2e38b9a813314ac72f8f830b8a171c0eb8b89170e08047128f9703a602642e58beb139a2f640ac832500763b44aaf8f7509ca15947b18bd1062617d42fd84930142006c06192bb1d5a3d3c1618e73085655125e8cf8303ae3e5c1928ed10a56397c2e285c717122e1c1008e2507262e8c1618eac970f3e5c19b8f0e83af500472f9553007e075c0e983d5170e3e4419186151da21b94189812b02a620ec45c8bd11f06500472f8b8706463b44aaf8f750dca554c0eb83d5062604ac7c88615007e02642e385cb0e0e556c5eb8be91e9e159427195591ec52f462e285c90e6215842278517082a3cc25c3d4010a56397a0ebd4011cbe075c295c33b1f2d075ea008e5f007e553c1b18f83013236e42e285bb0b8e172c3798f9106461854768955f1eea100c09787072ab63d3c29585171e6249c445988bd107e054c0eb81d5170e2f945e88be908561fbc3a18807129203cc1154b87a802397c1918ed12abe3dd47c18b872aad557e2e485c72a6d2e1e7c18b872802397c1918ed11f22185401f80990b92171c20492b11eea04bc27195591e9e556e38385172ab555762e485c70b96111422385f30036124aaadc5cb0b924c4474185c51e621584227846d28ca37b2aacc4030b8e172c21584290a2e3cc493888b310c2201c33880a109252e1e2e285cb170e16145e954018a365002aabc5651ec55006a008f972aae38940258163027a0c947685557aaa650047c185c52ab2556c2c295571739556e2e39557173555665c09557864a0b0c7688ead2aab0e4c1eb554986c20e02a00d4011da20c94aa45401aaa6080471283d50f0a553ca02813d067e0d341898e830daa1b947cb86190076500439886fd127622ec93885191e61500601d954f0b8a17242b08519089e3cc4a00829d1bd9554eaa987d30f96146c3d455539e1e0cd472f554faa9e3e5c1988ef0aaa3082c07184cb15f52e265c4955117ca16245f555518b0a161c5f8554f9de20cbcaa6c51b1cbd4e9e07c93a6aa9754dc29255498a363e5aa9fc46d2a614b1e963815281330264a3885572a7d51c62e285cb0b9251c4aa3cb4f1aaa132c6a3409985ea02629dec0f90d4e4ef2aa2c82b101d51363b7944d280d0266a9f82470b9208d42e595452a8e55246b984c30996355c04c8b6aaa93091c2e482350b96132426a84cf1a8e02645ad5547848e17142e482350b9635c46c984c5099a35545b48099813204a2aa2c5c50b92172caa28d711b2613142ab8d54aa8b17242e595451f06126c24c8f911e623d8c3099549099213542678d4716b60264aa38478aa9317242e58d730986132c2558d5716d63d3c04c9547a62237b4741805901055516aa185c50b92172c2c295451ae63104261855701c651d2aa2c5c90b96132426785571a8d550e2e285c90b8e172c6c58d8d099235baaa0c7f507e554fe2e285c90b962f3c5ee953d09922f7aa9ec7dd0f961b4aa9dc25f0fee1d9c2c183c528fa54e69c88792aa6f102c9585535916a2034a99c8bd104e22cc4048dd89c2f385c9888e00aa6301ac223552f8e2a05b43f8837707f222a442288ed12860654298845b0e8150263c081cf074d500602c8087103e209c91488bd0506176c20a53938fd61d9c9c94f4b8c263d2a9aac07526a92e46a049401184d2e265c48b9117154a1e3fd9286aa5b0de41af552ba7ba192a9a8c22d26a154a64009324aa4f018c140552585e20aea6e4c0a91b91548e1618fde9f6f0c9419d8fb6aa431794276551f859a1854a8ed259059a185413b5265905a499292cc0a90cee4962a8dc6370891258e2fd82bc92c30e4c96f492b8996163241ec9610f12077430886d7025e248c495892911ca20f441688fd125e13ac0a989630b261bf419981190b9e4952a8cc7d10aed545e3eb86d2aa2b0e4c15e55138eea15daa88c60f04ed543e30494bb2a1b)))) (q (q (ReplayFast.packedGroup 6 0x39ca02fc5931e620174712803d00161414289851b1eea3e0c72f856503ba3d8caa98ead1f220b1c73993e1082d01762c98f310016020c0c385c50b92146c72f805d089e15843ab8ef1031a37b4057806b00bd02be2e4805d089e164c79885cb088e017e2288f4e80bb164c798800b0a36397c02085131f06104445988e5117e14147ba812f00ba017c7b180618aca12ac27685e508f9017e2c98f310016146c72f80410a263e0c208805d116a236c45988e5117a020c02f816d0a0a3dd409783fd1b7216ecaa98ead015e01842f0842d085213b400785690156216412c825509b1018605785931e62171c7c886132aa63ab433c87dd0f961b4c00585051eea017c28d8e5f0082144c7c1841100ba14a445c88fb1166020c0b6812f07fa1bcc6dc85c50b76172c03088610dba0a14217858d1af209340ea80f310b110be2dd85c70b96173c488893f0e7210bc2648d490aaa35f2217cda30aaa3572142c5c70b9612bc21a40af8b263cc42e38f910c26554c75686790fba1f2c369800b0a0a3dd402f851b1cbe01042898f830822017429488b511b622e447d88b311ca04bc1fe8db90b76172c057806110c21b7421785cf050a257421ac6c11af510be2e285bb0b8e162c6ce87870d822572057c5290bc218bc21484ed0ace25742e786c909ad017645e88b30106017c0b6800b0a263e0c2828f751e9e02bc2b280611ec61c6402e88f10a6102be7a788b911f622cc47288bf117a020c02f816d0b263cc4005851b1cbe01042898f830a0a3dd409783fd1b7216ec27685e50dba1b6c29888f111de01747b1847d090603cc25680af122a21642e7824d0b1901762e585c926223a0c041805f02da164c798800b0a36397c02085051eea04bc1fe8db90b76554caae8ead08da01746f6818b00b22164056800e80c3017c00585131f0614147ba85931e620ff42b284e31ec6554c7568f910cf2184c430405f8b263cc4005851b1cbe01042898f830a0a3dd409783fd0de6020c6dc87dd0f9617242dd85c70b9620f47b1955301723ab47c884930da6105c2f985eb0bf6550c45988bd0ad2159c40488e509d6178436d86df1da220e402f8f4f26224aecaae8e83003a01ac2aa805d1bda06340c5818910b2252c38683130e7e4eec0a88c4280bf17142e485bb086a10bc030805f095e30d42aa8f0f1b2a364c36487391286244a787c25910b20a1261ac5c50b92232e6aa84c91aad20e62c98838907b164c798800b0a36397c02085131f0614147ba812f0b8a17242e385cb0aca13a46c58d6f102a22e426184108b27145c00544e5aaa63d8a142c4af0b9e257204cc0630c6210ca005cf970fba1f4c3e585c50b8e002c79880990a223e0c2818f75092e10647b18f910f4a1b4c2b2878901ef4fb46d0409980163cc47cb80992a8a3d3c71285c9046a08f42e385cb08e6144428185191f063dd472f820b03ba03dc7b18565186a30f42128c2a81ef146472f85031eea14447c1807901ed04c62e385cb0956159461a40f78072554c7568f91058e19e441e409980163cc46f685111f06389412385c5046a08f42e585191cbe082c0ee8129022e2c0c58384c308322c02005c0431f2e0cec7878e5f1f2e03dc36b88cb0c2e49c445c88fb116623949148809081a0ff40418db90fa61f2c2e285c90b760dd437d85151f0615942b48f632aa63ab40058593049a02643d28d96813305b438a84e503222104475881b0a6202ac02f880680171cc404181870b8a172412c87ef0ac2002c04c9254801717142e48083030e1cc42b0844f0fde09646dc85bb0b9613ac005813103222104423881b12921d043898717086a3d3c9888e8305a60a12787ce5f1f2e03dc36b861724e222e449786fd1e1e1e247c840f79f2e17242e380f691973e5c2e485c7119603de7ba840b25623b4428380f6909723b442548cb9f2e185c93888b311ca1b5c276812f1cbe232c787c5151f05232e0418f970c2e49c445c86d71166239427384ed025e397c09a812b001a05b447d88bd105e061c6dc85bb119601e4023833102c6064c0e988410b2216343c682591e1e206c1008e250222033a465cded0c2e49c445988e50dae13b40978e5f026a04ac006808309ce05b445c88fb117a20bc6dc85c50b76171c2e5833111961e3437d8f0f2aae15546cf8d7d04b216240c88c471082080440d8e2501de033aaabce5f0106061c2e285c90b8e172caab858d1ab6074c22a81631e9e0044223555784b2064442288a92522117c68c48cb91f624bc30b840d030e17142e4858b0dfa51843988560813301e4a30408381063d8c7c8867701323cc42158f832aae3dd42b2955b2ab23e5c36b84ed001a001424188cb082d556e33b88e7102a233c45c84830006105aaacd54d01323cc42158f832aae3dd40418f630aca3e4433b8041025e105c45988bd117e239441f84832946054c0588ed103a6077c75695551e1d555e2e485c708164ac476885070646397aa0fc06b2575026628b8f970a063dd436b80831ec6144428c80991f06397c4688565025e507a04cc5031eea145c7cb80831ec63e4404c87d30f9617142e385110aae3e0c3d285650f12553c6b084c31b41553e33b856508f955162e485cb00d611a4223452b822e12ac5ae408381063dd429585071cbd37761638ddc970f17ec27f452b8b92171c20480831eea) (q (ReplayFast.packedGroup 6 0x53ea0f8f90815718b431580551b8e39ec19782991e1d0156315862d0c4a190c92a80ab085e015402e80af1c2e069c0258325066e03ac09e816304023cc478140558c5618b4055842f245612b423080371b6618a42ed85e10b760c9c20a88b3117a239441f882701d6557c7b18055025e13ac0a984ed036a212a02ac62d0c5602ac217832701d6557c7b1922b095a118401b85db082a22cc47285e1029e13b40c5862b0c5a48ac25680ab085e053c02a8db3031216ec31485e108c200dc2ed84151166239419380eb2abe3d8c275853111e2216447688b5101a189c2b589130e6a19f4362865081d717242e58ec880ab118401b85db082a22cc2f18055100e03aca7540ab8c5618b491584ad08c200dc6d986290bb617842f185c90b76172c28d85930a26141420a842b1ec622cc09788e509d613b42b285690a42554c966818b031214c4478885900aa201c0558d7ca59b18b431585051ec6144c21585e10a36164c097922b095a118401b85db082a22cc47284ed0ad213ac45e8827107e36cc31485bb02a6212e0448087049e015c02a884b0a614956315862d0c863c3c198842f050a18ac316832f1e1d48ae3218db70c5618b419d8517085d36de28c80ae9b6717242e58db7262236ca7cbc70707c13e4614c8e7a9f073c0c9888e769eeb22dc7b4c9270d293b2676493111ce13d8e2e485cb1cfe4c447a24f558c860a127a7c2951cf5371e2e485cb1bb64c446e34f41815e04f402e8e1706623c3c79882931cf53cc602585c90b964c442228e770402155c0b14f0f8b92172c77193111ce9385e2e485cb1c2d3b46914881e9d670164326887105013ab6100922a92cf02dc15d44e58b92172ca98442d904e2322142c51b015f3994005860f00ba37fc76880af1cd60a147289553092e38e424c8e49058a396422e804312cd0a160578e6b1d5a3b44005860f0b2610044878927050a10b472485111cb21e242724285815e002c3078ed10b2639ac7568401121e249c36386951d661e2472485111cb102be00580af05093bc62e385cb0172124a768c6770cf23944aa98e38815f10b40574285850a01746ff800b0fba1f2c2e385cb1da2392428e8e59092e39442b286d30d8e35ec6ae84ab08ca3932768c60f0b26010c20a88b5101a533a759c85f1176103a756c5c90b8e1b5c36c8e552a6e38ea750cda5081d39ce30494b29cbf08041f04e3586e238960c88deda63a0fd26dccf690aca3de261acc35189d36c62658c949b4b4f7496d4d7d9d424c4473646fd8f121bf2601c51b085d20f61af940490731454253405d80ba002c41e8c031cca20e433ec5c90b9618b4315867c9073172c3079553107235f401d85c504ee21b4433882d11762034a6984150c96043c79b86bd083251d26bec44f2aba3d5422985191e6d310e02c8964885b10b42298e4c98070174601883c986b36942c28daa9807002c33c95531072183ca80803b0c1e30d241ec05d2aa638e4aa9803b10723acc00585151d4e20f430787dd0f961b4c3638c030d3230d6496886f1c29300e2e285c70b0e16246ce483d8076183c2e385cb107a21b4434882d124e035405084930ce25402424c2f705260bb241ec03b0c1e385241cc2cd05863aca38cc585193d1b6e09e81628d9312ac04c46c188c2251233ecf5526223a1a08ac46129d1001e22b800680bb017428a81148cf7324c65384cb164118be12f87f707f24a7c986411580ba002c72881150a223924306803d08a610544598809095653dc04c8dc5052a38d2294c4191a9913963638694822b045402e442d8b92172c2278461088e01ac6e2416f909e240c2e841158016172c2e48e4d262238d42718dc50a22392408a85131cd5045630580590062118420a88bd104e52fa02ec00b0b9216ec2e5805d085a39647288db11cd61004054860b0a52392401e9271116622f445a9229117e209c417880d0b2618bc241867b0cfa1b04726931109c638d46e2805908c2045440392db010e0a0c0b787330e6e1cd427281908d8339ac72c8e490c1600f493888b3117e02a431784ab08fd18be2e485c70aca395420592b10b9f0c9471d45938b92172c316862b1c6a4c4472645298a52002a295cc310b0a3592294c5031caa15940638247046a171c29585931c9a55146e2812908c614a22c9c5c70b96115c2558d488a57031c12382350b8e172c23284731c9a3714094852a8a53045c5a845218b92172c316862b1cfa4c447a04115807a076408a80ce89cb21244ae44e38b92172ca9f44af8c1a118432644ad8b92172c316862b1cf24c4478f4435884611e2217c5c90b963a349888f58885b1464063849e885717242e5862d0c5610a674093111e91017628d8e591ca2017473242858a0a39520eac56529450176054800b0c1219dc0ea8e550a16392401e9271116622f445b88bf105e249c24182cd00b9075633b84011b9222fc45992cd015f145c724405f827a0c4a02ec0a9298d002e005859300ba38940ea805f1cbe14841618ead2aa6127a02fc05f0b263cc402e8e25007a002c2158f830a0a3dd4097828524e222cc45e88bf11ca20bc27680af0bca3ab46e484e4850b164c30d8f3083ab002c28981d5050a017c02e8235047a171c1058c02850b146c00541d58016553402e8e25001607742898f82815f017471285931e6200f40ee80838586) (ReplayFast.packedGroup 6 0x87c0f355ad8b6a1292ad5c75f0ac156a62b085010a7d569e1b48b28a437071c90d55a5840e0f82a54c7f126f92cce599837529512cce599836715f1568e2c084a6ab4356841ba8369175d5686678836717e5567e5de83751a81567661084ad1a694df612b937caaef02d4abb559b840e1272accc049013d565e033853eab2b16843d25593839e0ea2044d2af0111564631694fd2b1f21c432553898fe2095c9c4558d9a4e132c69d558b87ea5626a4f8740837b06f4407558780e614e42255585872a0c4aac1c7f727a15606422889512864ac40c883270e7955fe40f80848b531f443e485a8aafb1f9437d873caaf71d5c31141d78022075aab8d57118ca0d9463d5579872639e2abbc1f101cd559e0259566aaaf05445fe54778026555a9c4d38928ee0fd25c9c36d172555d61cc82bcaae722bc1fa557186d20dcc62d556f884a14c2ab6c191043e078aab5d24102c555a622d846123c54a7e986929f11614bae97580848b5316a43d255678402058c01180e6aacb53f484d485182a209344285563850e0d7aa8dc287270d035e38b874081a7035c00180d288df11bc035951aaac3132c648555da55e2512aadc8bb27a9556637d8373234531beaac83c5075a31baaaccc67077231f2aabc01b013d55361a7954382820c42a9fc05929fa54d67688084aa5b01ac224523b8c5a11743258919123e48a445d923b0829548622e8412aa1754ac20a5505a4520cfc13f550185a20a02a7bc0bf057553a60df814a9e0700d4781495f84b6257aa11c5c128450c2630083089eab096c7aa484b8076212a37ec6110df9534630494d0a9af00c4a85545184a6514259dc25516754fee3c093faa4d308bc93449c184a62702738c5851ce1533e091941c9c2b00ec70a4db38c1a36ca943c3eb250d52ee30494baa98f184c92454bf8c125412a55c3e929554e162da9384a65b0b1c9964f9182fe3e42746c72d1d1952ce1e3933aa94700d4a88538782ee54b2769c0431da5343e2d18d0ea6b309449ac534b8b424d2a911c5a3270d22c63fb88b09d07171c911406180c23a0aa3ac27304e2507e1ec93ed87c24f760e183a8a7ab1834360532d814e19e415652cd8916041425d52bb8c6618d43f052a98b3e4aa2958c71706914aa6278925496bb2d746ad8b5109963522944cb5f28e949560e2857a96bb2d7426884c71af12d765b784c316b948ae249849c89f71de427d51e180e6111a5b0c237045e082a27dc1c509f6168c2bd4b5f96c22d7c26384d31b012d7e5b08b5f098a2dd280cc68109252d8626884cf09862d82807c63b0891402603782489f230a341af4f839a4a131c68d4f6399be131c66b44b181f21a9c2584f5587e24aa44a74f4184c603f41244f319e823d547988457201d3d567aa8f4188be3d027aacf3120113d3e7a79193067642ca7a7c325064643e27a0c46308b24782798c45d08a24062781d28901013bc69d483129d93172c08082489d5b095c0c84e8d8a0a4cb24e0c5850ba126fe4df89c10c093a1e128825b04ae2b8a47cc8f911cd39fe35886049cfb165c243857da7ea176411682310afa1f4443b4e7b84a61fdc9ea4e79816e0af273bc7c90fa21e9273ac26301c64ad2738c1b51c2d39b65ad84c916d5385e12981e89c0b0db41b58bee9c031fbc9724dc99eda554c75c4dc78b8a171c6ad8c2b0b1235826d9c453262d35f62648c7e98071b943864beb84024bda041c643050a020c28b8061065e0a4c7704955aaa60b14702484b859a543a39ac3932801191e97288eb127d020e3218285010602ac229860d00821054030832f2a6a3bd414c8df28b2721843388ef0895b1fbc9e840838156114c30686430a3602bc0208415116a2034a5d40618c860184057805d1c02012c28d8e8d064a0cdc1988e711cee39d409e8eac80c33a1c2568e7f0156164c73c84530086183420a88b300c23a042898e8d0dae020c73e83ff00aa19dc430442b8956246a041c0ab07fe0154aa98e6d1ce63a1a030c593095a05342c085250156164c73c84530086183420a88b311ca22fc2568e7f0856020c0308e7c810712b473f85931cf2010c05584530c1a105445988bf11ca22f44178083116e249c45a880d00aa3bc474386710bd617ec36386950c8e19f63c287310e19020e2158e0103ba19f473e9553010639b233ec5652a4237222c9c4ad1cfe145c2888e81029a02ac11a823d0c86115c2c98e7d092e380410581dd0fba1f2c2e285cb08322fac61645e38832309a2c9c5c70b9612ac2b294571a9112b62e485c708164ac47388505064e3a32215c5c90b8e04bc0968e7f2a6e39c20c5c023002a039a075c03329ad02ae321842b015e02ac2838f628157190c21580af095a10bc0c58e7b064a0cdc05580eb0bea3d020c5c5c90b964c440c5452187aa1ea20c5c4ad085e1b5c20186430856017470b860f00aa3a1c29088611232062a290c6710cee3bc473e44ad88563d520c5c18b1b8e183c02a94d11d0d10ae0c58dc706760cd41978323085e3c3c07586e52abe3d8c201842b05263a1c256886d1176255428b8e78895b39ec0c58dc7006a183ca888e15058a385c73680b707260af418985f3003a4aea215c5c90b963e0a0c5c4e31e9d053e10093e681570c9419880eb1e1e0d3490e40558c861894316862b00aa371ca0f80ab015e053c78783311805))) (q (ReplayFast.packedGroup 6 0x9445c256f78fea0fe2b7ac61b28e55bce66c84c919a55bc6675836b17d95bbe13782a2addb117c8ad55e7abce5bb426784c91a2d5bb668e84c31a4d579e69d95e71a3531ae8a5845f1fa930566358c15075e3012b75c7f50d995ba63fa86cd126e4ce2635c3c7076231aab73c0db01c2489a932c2c324c959266a484c91ab94bbe981964925dd5b96117823f02515b8e6818d5b289632dab70c6450d995b7eb48825704a22e2a2b6c767036a161c2b656dd8fa2071caf083a8adb7381467656d995b236a46c184c51ac933ce5fb836b19e55b5e958821f071d5b5637d96cd25215b4e37d953aada316b425356cf8996345ab66d49f0e7d5b2ea4f957cad93018c141525182da4944972562bac564e7ab52c7f12d49079e1e881e683d705440f556c78df61f9412d837328fa5b16a4f92e4ac335864abe56c384ae093457f4cf78ece33da60ec58318395b0685c832322e15afe09e963aad7b07ec13656bb86ea2edaad3d5a716920dd457555a786e20dcc57c542da85a569c5a4542d86e650b2b5cc71706da562ab5bc045013d5ad62208076aadb09340a8956cac5b58b46b556af84a25abab59c21f2cf12cb638a8b2cad63130c5b24f839f062d12b57c3c32b155ab621d8076ad5715dc0e853678fa21f249b356a9841e145410456a7905a0342b52c7e51a7d598eb529663178d5a9626784c517a55a8e1db8cf4abc31f7c3ee81412bc152aea5588aca437072c90d55cf84b2573ab50c7f107e95a7e31d844cad3b48a4a725667acce3d3ab4dc6e5062133ee08084ba982f305c67d83b718415a663f787f11a75562e3f8958a9a6f308c9e88d3681fb03f403b56978e2a3982b4ac3752c595a4e68e8d6906ee2f22673c7150e2e339ab48c25f2d214e2669d938919d55a461298259170558be3f9962ead1f16146d1568d8c761112b45c01f00360044146922700ed0c7e18f9178ad13468c85c832722e15a1e61285851a710c267c88308a40b48145438375136d29263f883f51152250c06b87410e2a2922b42cbbb049a307a507c16d141d5a0e9fe82fb19f15a061b98cdaacff1fc43fa8d6883d70f0cae993c903d5339638a8ce4acfb1c2c73b567b8c2653aaaacc3c52ab159e612883c32ba64f240f14c1787860eb460b5677816a02cc1245675809a039ab39c01100260432b38c145072a0c32b37c06f089159b634182baacd702fc1245573aae623c2b34c59b0aed599e379873eac57487ca3741e78ece161c0da81e6a8a31bec3f7962a92d316140da896882df16240b79450accb23bc45654df8e2a05b4a6f8740acc713245e1566186de0ddc666565f88e61272a73c59f29cd56060b587172b0159762c08524acb709cc1b056599412281c302565789a22c62b2ac01f0891594e92780d6aba709441e183f4ab5f0dccae946bb8bea17ec35d485782a20f0c12683f5115222b442288552b5d079e0f3885725b959460b587172c11593e2dc8e7697f30f0c1d68bf8ac9b1c34904564b89c223b4a2754f7874653dc1d2564983960aeab23c7d10f925902b22c7e902a21624b175643920a1742b20c5b30f4958feb1f83609cc30ddc94886fb1cc158b63f282532c5958fe11b83a8ac7b13dc2438576ac77012c0b1563981c658de2da8210ac6b09bc139835aac671a0c4b356318fa21f242d987a8ac5b0f44b16562f849a17444828903108a213cad7d5af032158b62c486fb2c57586c2e856298c6619ba945c0352516528a73fc6b51cfd589e1b88a0eac4b0f445fd54e789ee4952712c1712add283e12b8e2493fb102c2038a0f298a27f2712c15107863892a48d4e72921588e4d589ad0c09287650d8a1d0c0928565098a150c0958861b680d68e871c6c0b887d10fae23b444a852f27fa138417c86f08e7f1d0c3d9873eac3f0434124561d84a62bfa58ccb1909862c5ab0dc9051206250c49c873d2c331ee496e561781760aeab0ac16d26f9216e44d885aac2716d4253443580f210d2b08c943127257f637d95fcac1f0dcc1ba8b94ac1b140c29f560b8b4a4d5ab04d4df0e79581e1c982b8a89b16fca26560580460074086560383060d82b00c1710a5d51361f3944ca91313542648b18885b016ca44842d010957fe87c845d21c157f63c887b90e7957ee0a88190a5034a040ca55f98b120f2c94f55f782da57c2afac23706c157ce0b592b090170214410880aa64f0eec993484382a2210aaf8c4250e2a14c2af7c9391281210e1268843032157b69888478abd70f3461055e9808649c2975c05b25d653faaf3c4c51a49579638b836f0e814fa69f48190abc7107c3114ded84ae05441e18ded032557860a28248abb70404aed55df898a133c64755dd8e2e05ac9295251a4a20652aedc0b501723b24ac384baabb31e3c3c591baabaf118c8a955d589e21582ae9c3c3253d574601a94a308b6016c94555cf8fde57360ca92510e79572e48c92292a4d57260c1835eab8f133c58e55c59dee2192ae1c01d013d570601a803b1f6156fe81391e908aa47c2adec3d50f55549e3189526ab77134c2628b18ab0b0514ac248f391e6229aadcc5b52691499601d926529a5034e01d926501a556de7e283231fd155ee3ae957aab6b06d49f794129f970c8c7e555b382a2063a7dbcfb71f8e0c8c7f54197832e3f0aad8c03f04ed065e1918fe68327065c10b8192ab5f) (q (ReplayFast.packedGroup 6 0x22cc40492291bee3e5423584772f3937de2e185c11d1637dc23697ac9d1704fc73483231dae084c149833f29ca3a2a7cdc13f065e39a27abc13f1cd23d5c7ca829f065e3be27abcf890b7a170c09f8e6900823d5c3038415116a236c26c810f09ae1af4459922909d23dec1978ef906463b5c10982f7069a0a741688e8b29fa37da7abc13f1cd23e242748f7b0082170c2de8411116622d440488db09ae1af47ab8f950d8e3e6a7abc5c10b7a48bc7ab86370a6619bc2a88d54a45f170c2e08431251e016c745829b1bed13a60208411258613a27c4c13f1cd2113c7178f3b0082117c22e84511bee3e547ab8637293214cc7bd84e9102a22e430d92709ed70b343a74e2f827e39a47c48e2f1f36170c2df84970a063dac7bd867708fa48bc2744f89827e39a42df85bd0a22140c7c48f7b03ba13a447c858c89d316fc2e0812f09d15eb6a4e8f56af57200c92d579d9bee3d5c02d8430827f04fcbd54f1791ba247209fc5c30b82186cbce8df72f5a04fc7ab805b0862202445989448b1f170c2de8f16827f5e746fb858f1d1601d4203826f2f5a170c2df85bd290622cc45a88bf11ca236c26c81171c5e012c09f802d014202e423f8f6a827f16fc2e0812b027e13a47bd579daf3a11741508f94af3b011c2e185bd290622cc45a880911b6136408781a52f3a170404f82951d164a3c2368f56af3b170c2e0805300d610c47ab4f17a9065e6426c4eb78b8616f4bce458f80b25eb430d97af021e045c71794732f5a186c01b85bf0b7a105445e88b9104e23ec04381872ace3c5c1e682c1079e3adc2c792f704063e22bd7c61b1e7e5eb622f97ab8a323cea0dbc879015a0abc0db8806af5319dc24157a78062021208ac62d00b222cc08a922928351bfe37f87051cfd5e961f687230fc15e7e03a979eaf471c843af57a190061ab42ec8231097d48069008290a1630cec19290b0a2b345648ad845b1fad5e7e31f8448a82f0e6ca0b46eba7520c3a373c6eb0dce1f82bced4832f32135a90fd21f07215e6e90f8792af33237445b46e38dc61b843f056c584b61fc4b6283f883d3093c1e980cd03d158f63bc963ca95b1ddc1d4531d87920fda969c15902c24c3a36ec0f925a5159e3fb825f07f222a44a187150e8205b498e864506ee1c543fb825f0b7a0f8c26486c30c5e0fe445488a5108a23b44888ead28d2513c36e8567025e016ca56531d86ee4c72bcbc8a911da51a426594ff246e246abcac71f0e3a181259dc25b06d64f4c59d57938e2a1d021bec37d26c15e4611f84be8e9f54243a794f4af1f22a494e531da6164c7494e578d85ee5e2e08586b92ef648f2a0cc25528315e2698e96f6af0f1ecc1fc57858ff21e92bc1c43728a55e061bb929c9bdb0dc46f6577f8c7a1f82bbad2bb0cdd51e6a3c9774aefb09bc176577ba5be0bb2a22c29328895de60378446aeef096c1fb57759a420eb46845773a49e4ff2bb8c177035d5dbe86f82c521455db612d96ccaed70a8414f81aea88f09bc2fc85f1288d4d7612d935d02355da6204840509395d9ebab84b8aecb527c1f956558bf25952bb1d76118e20f14645576187820f3c690575f82ba0832504ca07141200b2baec76904315d6e39787e0aeb31114babc44b00de21daac4d58907f15d5612783d3019a56d2a9cc3c50fd654e494857538e0e1d7aba8c5b70f59197e3e887c50da5195632a865f2545511614a81ae8cbb0a4c1b046538cba194c9514219875e0a9c3fa86a32ea20b6c10c822128895d464438885113622941c8821526715d3e3ba8995132e1f443e282f70da65d3632b866125455d2e041800aae931fcc3f48d42ae8f307c69f85871a655c06b8091a908a246bab52c7ef2d495b0e12a96c2ad331fb4b4c55f386de57ca70ac6151c29539e3bc94e6ac171dd4b0555c98e5a5722687c77d1a1d50be1ea942ea463101c918538da8064e32acbc06b2b2d5d166b18d5d0b0a30baba1d28f23615d063f785d0ae7f49ac2075079ae7a41e282bc2cd058a415ab9ec2cb2e795c56b8a9088ae7b0b341629054ae771b1cb7e573989922a6a807c06b201d5cde228845d23995cd62c28d18ae670654b98d31d07e15cbe31d84b32a595cb613592b4ae571c5c39d5725ae4a5bdab94c2c5228935f66438d7d19095c9e164905cae1b41c416191469f470b347d14c15982a5c32b92c9372dd55c8eb318bc8aa5f095ca9756a78a8a1112a57c0b1295d21f6b53887caa6b0164a9a5721a44a4c12b8fc60f23f95c7630786150c3647a287ed119058a43f2b8dc0591e055c261d89708ae33437422f8fc2addb5bb47eb845d1fb95bb623196ecae2f5c5c801845d1ff55c5e231845f238d3e8e1628fa297530db45d45715858645aaa91d5231f615c4e8ae82c1239102264a2803701115c4601f8fbca76b19e416380a7276a0342b87c61325655c36b868c1eae170b147e956df858a44eab51d70b2d463062b42d6df2d095246a488b94ae1b33e41dd8c76ae175c2c1e383b118d15c2e5fe83af18255c260d993caae0f0944b5c570586de33225c9d49117262e82b06d60d0ac15c0e16691bcae03117422b91a4aca30dbcb2856ff913e22249d3569184ae0ddcb7b5685ad225a12b7ec2cd20ed41e683c82c322a95b363f896cd07f15bee38a958aadf3185462156db854e4e9a702ce052db60ddc5d64b8584ae) (ReplayFast.packedGroup 6 0x121c6b844e9889e1194236846b1bd63cbc7b980370c2e391a218c50109ce170c2e085bd092a12647978e1109d2113c23584771e3a375408b805b09b2230c21844e9892a140424c84e71e5e166c27484090242170c2df85bd1252150455e8d791b3a356c2698b6f020223dc133854509dd24a628084950932166c2a084e71e5e38442df85bd05ea0a845b781171ba923de47b854911f358a43378637097d23de2df85bd1b3a356c2698b6f05424ad2462c72506ee34ca392c7bf043a089c3db92528a03140428a813f0c2e126439288f9102a22e492f9271007a37f2392c13f0676394a2c7c45f1bd513be33796290b1a18dc277458d8c6a1c9430244efaf2256a2274c48d0b8616fc2de84890a8235e2273c4ef09d204fc71184e70676392a277c51109d3163c711813f09d2140c6dd8f6e89d3388c363813f0b8616f427484630b1913a609f860b1c461b1c3c488e709d2170c2de84ef11ee23ec47e88db125224ec26e8695021e179490a8de108ca0124035809f0a0606b4773458f89d204fc71184e70d8e182c6da8f2911ce1e247928df11e46163c2318e291ba9163e09f858f1c4513a609f8e2309ce1b1c2e185bd118a24c478e84e91186135a498c8c51c461b1c09f85c30b7a140c70e88d909ad2316462813f1c46139c22b8f1d1e8e239c6f248c5827e388c27388c508ae24c2462c13f1c46139c46289318a223c72462ce23027e139c27488c5102a1404288893089cf182c22e84e69c4704fc711860b1e6a117420788b31012239471788f91ea63ddc29985090a0208a2717c45709d138a6035846d0b7e16ec2e085bd0a6637dca9885f5090e12d46c584ff0286154c00a8ef89c4704fc28c833b1cc5387640488e509d223e47a148c391ba230a70dc2a7192d37de236949a9be319dc6fb922d0d2937962818f429bc3140c6f04dbb91ce0cec28c8e5691c71ffc3694121883e0482429c46d0447011c0d2809e8243214c111813f024217ac30385c30b7a3cd44718dbb11b2248c26c810f09323c8c33b8dc31dfe081c6f282c51d3639e497b83932161379633b8dc31dfe1a6c3c283e09b870b2c95f4dbb917e37dc24c8f2291c7088c79a8853027e38443118e8b024217b447181171baa04842d385bf0b7a166c23b8d5a91c700ec16685c30b7a1364471882f29a60cdc74d83251dfe3b0c09e94fa926323e47924853827e088c7948f3511ce3d5c79246cd8402069cb5f458f8b8616f4363858d89ae237c47d84ee89cf139c2c64229893a121c114458d8b8616f436384d68a1316fc2e085bd1aa6153c6c542298b8617042de8d470a9e35c2111c2230c86188a111c13f024239742c68223045237c40218e2f1bc2142419d8dc28453160445a88db116622fc91485c30b7a08a426c8117021e22cc45f8df70c0e00dc7239473058a0cec2c78e1b0a1237f22c7c58f0932393a2c7c281017202dc752447f8dee2182140c20327cd08a62f587c10b8616fc11487b70b1e3adc08b8e291c461b3423f847d1262002405885df110a3ac416d88f505023a122c6c607128a37c40218412844722e447d82231be213bc6f242238c0e22e447d87c10b7e088c10e87b70b7a0cec6dd8f850b1e3adc2c5858d022e1e340f188530d9936ee45c88fb116622fc6fb84ef1b76395c7ad810f022e0cdc70e8f090172053a2b8c5711ec2251445988bf1bee3e3a72ec2a10c45391e20a92c311f1388e7c28e2909323d9a6ddc5c30b7a1364273d799081d04862f885ef0c0e17a42df85bb0b82113c0908e4708be11742288deb1b763d34a96958700d652642998f730dae139c40a88b91dde3cec080927124be00bc01e8e5d1c463e2476b4eef834a06b472e83331ddd3cee04f802f24e1391e090844f0bd23cbc22b84631e3a375403594990a8e391c79d809e9c8f113c0908f2f08ae3c742318dd50bd252642a3952d00d6561c0808f95024e36d42dd833b1c8e011cab54f959b6a17c42f785bb04c609249e18f3b808e3a2a725c5151c8d23e636b85bf0b82139a090ce4b02423c7422c82a11ba9239e2df85c10dae13bc47c84e689df16fc2de8f3a8243392c7458e4b1f2a3c9479a844f0bd6181c0908dd5006a13bc70888e710ca0cdc13b8eff058a0c9474d95791d85239e36b85bf0b823e6a277c0350dae16fc2e08117059a3854432886d11ca20b4277800d01a1048636b8f351b6a17c42f785bf0b761704237806b008e48bc708949d005a04ac09d84ef11ce233c6fb8f23096a0484920549d80d611bc6da85e90b760414ac38f88a51f02e4016522f8dae16fc2e08e1510ca3e6e47284e69f2b392c7ab4f89816a59dc090c1a102425ada7bdc0b700593d5e2838e8b8676391a725c44f08be11447258e8a9df309ac04f4e4b8b7e16f472580431c5e37842838dc324be22e447d85011e763792717c5bf0b8238ba725c5bf0b823be40218e4b1e8638be36b8e2f082d392e19d85071c953cee3c4858a9df33be402185e9293214cc0358417117a21bc79d8e151c353cee02281230a8e027a77cc6070b7e170436b84e7102a22e4af44ed7805a04849204e8b8c0e17a42df85c11ea637c4a4c80430a663ddc36b92711c5f4b0c273413f827e38bc79d4e69816602e443b4df78b8616fc33b847c89d3170c2e0949c827f3e24a418f9b1df23d5c09f8e691f1213a47bd85c30b82))))) (q (q (q (ReplayFast.packedGroup 6 0x35c42a1857e839b07342be45bb808a4a3a2bfc7250afe17042de85c3045235c409086f30f7e087411387b71a965e7c4a385330a6e144c2a3854517a6360c2dd858f00f257341b1836f2b92337a2ddc5c30b7e16f46bc8aab155216ec31b858d0cde15ec11d92c88e4b16f411485c30b8235c42a385bd0452170c4988d4b0b8235c409086f30f7e087411387b717a62acc6c185171d1a230c3928cde956716f411485c30b8215146b849318b7a08a42e18930928f145c09048e791ce1e42499c4f10af115fe114857f0b8616f4498c5c10a8635c2462d3ef0f2515fe090861d0c4217a411485c30b7a352c2bf952d0b1d1f0662484d3160d08a63e082290242144c9fa47c196b61f0446285410aa62aca462c5bd0b7e2d6c3e085c11b16151c1ba8be48f8316fc2e085bd17b6362c4988bdb16b608a42df85bd0f8224cc6d087fb1a6623146ce493396b632fc4a588af17b616fc10e85bd28fa34ca3e0cb5b197e251c4998bdb04521f042df821d0f6e16f461e96e11b3930f63fd8da1187a34ca65fc1210de61efc3db873c987b252c457947c97b72d6c11487c10b7e08742e088030a8234b46c688c50a9e354c3229724918b048437987bf043a1edc36388c496b708a45ad85bf0b8216f46c588011b1d2d6e2a08229024216fc2de87511b3d15c66168151178d142625c857110ed139e27384be84532d6c0908bdb197e10fc61e85090b7a16fc1148abd0f6e1efc67484371ab62afc379821d044e145c2a3854517ca367c24486050c3a163c03c83752b9933a638187010a8e36846cf8be51cc234ca65fc5bf0b7a14241148bdb02421bcc3df821d044e1edc7468ce9197e1c042a185471b3e356c5f283690a2e230cae64cbf8a122f6c11485bf0b7a32fc61e8abd157e048473f84bf047e12243028729287132fe09085bf0b7a188430e857f126130f60908517093908a65ed848709e208a25edcbdb0a1217042de85bf1b160484243850504512f6e28485c10b7a16fc2cd8d8a8a1314245adc513024114262a085d904d24c9409086f30f7e16fc10e82270f6e170473e8b671a5a2f6c284855100fe363c1bb95cc956716fc2e08d2d06ee2f6a47bc1cf0f020e92473c95b115e0fda0f5c37103d5230e22f84591e39163e461858f1e5d23161fc949f0e75230e22e84631ba91c961b795cc8df31ad421f84be8aff23dc22e84571e3915f60e4802c8ae308e425a857e89df098c95a44e988721ad425f44e7847e14fa218c7750afd0afe25c84bb0fa24f92114c5770af21f449f8413f839e4de2090c4ef0862170c2e085bd027e08a40908d711b0a13c42ce9512824308a409f84ef0b8216f40908d97284e0afa090c5470a8a048421884ef0a8608a409f85bd2baa139c43b84b90472101c2bc88c30b3a2b52273c22909de575421887d12cd108a6277843109ce170c2df85c10b7a362c6bc85430a8e15146ad8be51b3e15c443b86ad1b3a30f4699413f89de04fc2df85bd045213a42a286fb1b3d15c62de85bf0b8635e40808b6f00fe231227bd5e5249e57ca274c4ef045204fc2e185bd09d2151437d8d8289d310c411484e910ee12e411c85330b3615e2274c43104521f442789668845313bc21884e7024204fc2e185bf0b8216f455a8d8b1ae22acc15f85551b2a1be411487d11cfe13dc274857f047212ea114c5c10b7a13bc15f844f0b8635c42df8d8b086212e4232857104510afe2e085bd09de10c42e18d71247a32fc2df8d8b09ce04842be887709720414084844b0be618dc2cd933d1a220afc70d8eaa8afb17042de8ab30b8635c42df8d8b156a1f4473f84f72cd113be2a8854f09dd15c622784e7027e11ac23684e91e5e15c46f544ef8b4e150427784310afa10c499e854109ce1efc2e1821d0b82351c6ba8d0b1a46154c5e783772b161c941d9807f1aee4c8c5ad48c3897221dc299843f047215fc2c6c7790efa1812280c6ad10ed10c62e185c10b1a230c24384e70862239c2808d750b7a35c4691813f0f7e08746b78d770aa62f3c1bb958b0f163e12280c5c10b7a170c6b8855b2a52351c5ad84d30a0235ca473c5c10b7a170c46184870b1a35c421884e7027e15442e085c30b7a35c469187bf043a35d42a98d6f179e35dc1bb878d2b1516362a0858d1186121c2e185bd0a8a360a2c6c8c30862139c2c68f8109ce13c44738f728b1b150c0908409118612342de85c3090e1504554858d0e6210c409f85bb0df636143ba84f1249a08dc11d853f0c6e19bcb2387fb0fc135be3fe87750f49230e21884ef0a8210c42df85bd09de230c498c5431ab5230e21884e711863e0427788e71ee614cc28188f79e9a114479748e789ce04fc4738f8e9187170c2df85bd1af2230c21884ef024204fc2a18d5b126216f42df8d9f081223dc37d8da0987b1efc10e87b706ee1d04a4f96f692633674b14866f09a618dc5b78929820212fa47bc5bd0b7e2af43fd974d0f49230e218854509dd14063348f8089df139c2df85c10b7a362c69684ef1b1a51b44018b670bb209a45ed85010aa2363a280c3770a1201fc39244ef8b8216fc2de8d8b1a5a170c6b784e70f7e08742778d8f0a12154c2698bdb16ce0ddc991958b0e4a364403c83cb1cea30f2277c5bf0b7a17046c5855b2a52354c2698b66886316fc2e085bd086213bc2d38d8a89df170c2e085bd0b2e) (q (ReplayFast.packedGroup 6 0x2814348941312b2254442a84a1018e385cada8a7f0436093448889b71d86157454349eb9b1e3b3454589dd07a62812179c2f31d81279e4f389eb13e93b5e04d84789d9b10142048ecb8b6612726c7cec1080a10246c5c0e32b592b262cf8e9a956b363c6c54a4f949e531455a49978d2251ba4bcc9791d36265a4f5cad70b0a2b224f3c9e70b0e162455f49e793d6160c4f34ec3880e102c38b87151482531453b4ec185e2261c7588a75099a2a0a758c6b91d613ade52e8767027e29ea758c4070812042c2604eab846e08bc1064ea7880e102435684c09d4b3a948eb82c522a13a9616082cb22d13a8e35684b89d370714a0147af82161eba74cd43d25313a3686790d30aca4342745cbd10dde05149264e8584c249ca740d1ad065e4382731d0d70676477a72ed79909b5396646b84b09caf18f439694989ca70ecca374e4f8ff25d4a725c63d0e425262723c6ad201d39160b5836f261538beb3b961e9c532c7cab08ca49c4717aca6d4ccd8b4249325d7cbaf06ce333270fc8670bbe5332666c36517792ebe5d783711999387601e84149c3709c40358407008a3dea708c2012c75383e2268e018be6124a6fec60d247537c6306862d2a1505a60b38169100d37ae2658bd49bcf05b494094689bcb1ab4b4f4de1820214026eac5b307c1374e2dc84a69b771cb4b014da588c236949ea4db58c7e0a4c93182909b43030c34482ba8bdb17d42f6866e9b1f0c9419b833b215d362e6c58323066a460a6c5d0d9063a42da1bec72306f935de1d8933a9adf161cada4d2d8d5a110425f4d1186d64f02685c2fb22e133a62e493ac997f4ea418a44f983061cb414383608393072427c8578897b09ac05c84bd0fbe1ad4aed4c598fd606d42c393ca8afb0ec499d81b3287d0ee61dc857c98a70adc05d966a987b0a745f2c2952b912f6e0c98bcf84ae4f4a5c9d1c708ae470a5adc6590cc61812573c2c120b9033e01e841527c2033a500c5f90be219ba4fdcb9329212536858918b06464382461c61b0c1e46a240cc5f30bd619ba407c2712ef91efe391835c8f6f4f0c1044385a0ae4574161908085fb203c1c2803b1e421edc17e881107d60fb4a028ec105f627ec17f83171dbe0a7c14e8f2d1ba60164a6494e4870b0bf41f58e0f1c6637eca498ec11d320e14a3f8efc8f6f1efc3db8dfa85fb0bf4407ce4506463b2a17ec80f10220fac1f683ef0f6e314c500827b10323c8401d94051d820bf418b88071dbe219414f94e304ed20667078e331d82206418e8efc90330faca3f47b787d61eda407c3eb07da31643df8dfb07da0fac62c87b78f6e3bf41eb82011c1e1efe1668f328f6f0b2c79946cd8c2a3a8c70a469b86d62e7a23ac62d0c9511be09196b68857095c12d8af4884f1344454894311da21141bb84d50fde51a40b697931c024c2c305805b2f2d0a6e33c869a800f029c40340018002002c366846f1e56001c7a495451bce528c43489270536125c7ae94bf1f0d001e000800b053611bc79584971eba1b347c380072a1d0006000829b08de3cac2e285cb08563d242138de708ea14a60919288885717242e584670afd109e14d846f1e56125c7ae84ab08b200042e58529053611bc79584971eba12ac22c85c50b96109c20c8d4a884f116421386cd09aa310c4a640018002109e30a8f8680031af414d846f1e56125c7ae86cd0002379c01a827710d2249c93a8f8680031af421387b7053611bc79584971eba1b3402a864b12322484404886f04ee528c0008de72a8a10ac7a44427853611bc79584971eba3e1c33b86bd0d9a1a5c491892d084e21bca818de6884f0a6c2378f2b092e3d742278f870cee1004aa281231e9251c421388610a2e1efc7c5446f88de186c366947288531334647429b9c3e0a6c7ae8f871c2a21a449395531d4e19e430a84291bce1b3434b86c70f6f0a84005429b901e3cac14d86190a2e3e2a14dce1f015210a46f3880f1e5600ec36682770f6e0a6c19d8f8a8f6f146472c429b90da55147a483ff11861edc40b806305365d2a407ce1f00761b3430d88188853387c2148f8b0c32203c7ae95531d4e24c608b9264901f10a47c586191c3e02a401d86cd04ee21b441692788853203c2e485cb00b2016c214480f9c3e2b9c7ae95531d4e029c4988f2b0a163dc4201880e95cf387c20080a912623cac407c80f0f6e230a407c03b0d9a203c4159278926300ec366861b12622ace4a288bd105e49e24a6c2971d011b363668f8685370a6c74046cd8d9a0b147538947aaa61272498c44f0b92172c2308455001615fc7a4446f8b961174228845f00163d242378de69187148c72c46cd8a2e3e2c4618ea705820b0c7858e1f06760c941988e591d9a1b3477548c39f160cec7c588c31262002c198829f1dd524c672c95531eba10043df86190c86015402e8e1f016e08047c3867710c2533c48c94d11bcd230e7c583371e151ede097812d0f6d1efe36c86d70f6f3b34aaf8f708e4b1fac1b9894d11525844453470995ce0bec57447018dae13b22c7d5c504ed15f61b482fb0e2e1da42be893f2af915f644888992dad08a638487010c09089e1f786b70fc1087612992a4824315f411481210de61efc2e1821d044e1edc2e085410a9e154c28b85511a8e35d46918bcf06ee573403c88c30b1e15fe31b84448afb08a42e185bd0b82) (ReplayFast.packedGroup 6 0x1a8438389a68b870c0c3348405080e170c4c883030cd2101c19e8405111e5c0453845c38606008400c85c28ab713045588303080e102ca62833d004200644e28ab704ae05b4426807912ea156a426c405080e10244fe8acf131a2abc67d899f109a264623c89e6931b2634265899e931b0c0c261898d153d25d6181809b153e1f0c2a88ace8ab7027c0ca855b108a5e3c567488dae163fda426cab1080e0cf418184050cd219b44e2899f153e01fc353cfef08a23fc22e1c555013d0cf6446833d0b861a9c4268a87159d213644687c3880e102467d884c8d4f170c19e888d0d4e2aec4cf46a7911a134453a45c394420bd44d6833d0f86170c52c8ad68b870cf426083c90b861a9c4cd45c3867a223426889eb098e2aaa19ec88d089e0c0c01084050032101c2e189750cd22ae419e49758b860c0c2ae8a2112ea27142668ac51379170e4468a210b862ae44de82f5098a27123e1c9fd0f862afc4468ac9133e266c4f584c313212b2617a85c3157e223456784c3155d1f0e08787c2957f22342698abe958b3ac417b47c3804e101400c84090f852afe44689fd150e2aee267899a9573157418149ad860615644d6488d911a2ae44c68302957328844ddc9bb15631564181488d944229744dd8303111a157454c4a8b8ffe19a43af4a87880e102426284cf19f62aaa541cfa32a4529fe230915e94e3154454c4a5d8aaa0c0a510c37109812636336898c93fb154418149f58a2612924f8c72306bd279e268888c93bb40bc162903a93a71fa42e848d381da4dac0f44765806e234a3b1c7650ec6218a4e7c71706da1cf24e4c7cf0f5126fe10a921e9367095cb7b498d880a101c76b488f880a101c335847887f716dc1ea83fa911b263426584d5151e27ac54f484d8986133c55745fd8b6e14922fbc7fd264917be3f789c08b5716cc29243039d9a0c0a1fdc7fb27610fd6972924f25610cf604f8f3086070c0c510830315c20cf44e78375109a18042f7870d080a102c26087f107f6095c1e089f507ea38d4456814d121214942c085ab261a2b5a19ec3030aa6155c56b8a71154d0c0e4e984c113fa1fac90289e70bde1804386830313924a4445488ad108a24241fd89f1067a2b2456993db15890fee01584050032102c0e9885702c6597219ec405081627742928541029a2ae40b68eac86071fac181833d2eca55f219ec6010bde17f42fb840708161c5438b89bf298a26ca181c6fb0fd60fec202840b2522095c73088a9114a1c943dc87110e261c5c422888f11321a3cb8795390b0214940a68ead067a087c0b382c50bce0e44446830293fb1fac30085ef0bfa17dc4d68a1d13fa3982527d1c1065e43ea4f3c3c50981274e4f383d1079e293c4e949e793ce1302527c6010bde1c340ae8405081629724f3c6010bde1c342a9802b0812102c4f3813f15920c4c1ed92090b36101420581a70a49279e30085ef0e1a10142058a4f0b02279c0ae8524949f4bec5698abf149e0dcc37d87932bde55f253dc3c925f616042c1858915263a6c4f04a77812e4c12538c4070812130c2688a71156129d62698ace949f101c20587150e2e293a179c3e307d20bca538ccfb134d29762da8524909b101c205816d02d6213252cc9a713d6132c55849fd8e2a1c5c4fe4a4184b25822514c4d5131a101c20484c919f62a3a502c3cb18b127762d589f0936f213c4539380930f0f2ca0a93c925211e4e3b387eb0f2525e606693ca83ab010c30d8e3703a925a6391835a922f070c1d04485801e2354242491586220cfc1414913a4ba15da480c0350c2a4a320b7c7e902dd0bce1798a2e822b04549ea48d3aaba021a42cc3670c6318c4b64484d94b2531455d47c3893a12842dc80e68d4f4bec350c5810b12160c4bc45c3880e102467d44c189823b3454544318812102c21844c18d422a0c2e18a7f09822774202840913d629d42658d8b130d1a862e18a7f0d4e101c20484c90d411a9e26a89868b8713044ee85af2ed113064b482f314520fa42608a871d861f94353890114fe1f0c2e1891711364e8450245c38b7e170c53d8e7d14e91f0e4808a7f109a09344db87c30a9629da3e1c84d042e1f0c2608a870fca1a9c1798a2907d225a4761840b0812297409f8a7b0b7e244c476890114fe57c42a78a70909b25a4205840914ba04fc53d81b509822a1c3f28ec305e628a41f486a70b7e25744808a7f1b1e21644268a7702da154c4db484d880e102ca62854b148205ac4db47c38816102452e813f14f6161c0da896909822a1c3f28ec305e628a41f486a70b7e2454451934d0f862224488884d080e29d44f58a8319f6261c0f488d3258925a6204840b0ed23ada480c6a709822a1c3f28ec305e628a41f48409081616f412985890ba22404484891528f63ada353c2f31452101c204869f0d4e12e453a44c19b1e154453f87e9098229ec2a28a7705e628a41f4896902da15644db4d8f85e628a4203840901da03e435089868983151453b855114fe16243f482f314520fa42038409081604fc2cd8a5d0aee500c0d987d10472130453a80f90ab2490c4db49eb880e102475146a199f629d2179cecd1b1e2a2c35089eb05e62a0c7588a75080e102450283dd0d22473c25591d28d4327ac7668d8f15160bcc54187e71d6229d435085c313ba1014204840b027e29ec0da87670b0e))) (q (ReplayFast.packedGroup 6 0x2442518c27304de0dec4b4487d90fa280a517c1c50b3e4d22515ca6d0b062992514c2612ebd289e38a8910944b09cc137827107460e843e795f4944743fc1629122944303fc1378271054e0ef487f4a19854e286a4f3c60304e617c4b26485b90b627fc1e689d890b70ed41db89d086fb106425240ff86fa03fc17789e710b6132c178899c90b7216c1788aac81ff03fc1be82f115960bbc4f349fd87120d141a3926e93ef52b41eb49eb8ff61b4a4f3c0ff06fa216c4f389d593aa26624f3c0ff06fa216c4f0c4d5099a2aa21d8c98513060ec44bb49d58992263a4d3ca810fee2b745348a1704e20f744f690790b12269a49bd6eb126e55024e2c27304e24f7243ec3b313fd203e2518511094103fe1be887d01fe203c3e493429387270c4f68add18b22b024e1c7f5138627cc56381b52795270e34889d118b228424d7c9af13a20ec44ff49af875e0f1c4ec49ad84e22a0a4cfc25b2ded26465018a89077a296a43ec37d0a9e21f24c6c597092521f642d887d131a2a344c484cd153526364bf898f098a26724bfc4c709a62ab243ec26f04e21abc40182ed04624d0242dc10b0d72203a1bec37d10b628dc99182f706fa216c51b932312fe16b443e8a2b003e17e426385411462112cbd0485b90fa28ac42d89d5135a289c97d8585099e13442618a35147225fc9948a3090fb26bc4d68a270a9e28dc97d8581266d216e1be89eb10b628e44c68a39135e0bdc04d84ef1385216e1be85b9135e4e6c51b899f09a20bd44bf437d90b628d420283d906f9216e42d8a3d135e27dc2f885f904e221f42c18a37273615442a78a39147628ac33786910c8a5c5243eca3d144e26b44c8885b13ee4e4c3488a39273621f24dbc5b50945216e4ea8a3d06fa0f742028a3513ee289c4d687eb036a161c4bc897f13224e4c348885a935f26441be89af136e278420283dc936f005c01289af01ce26b45139323146e26dc00b8025135e039c9918a3713aa031c1be89ad138926be4d789e713d716c451b49e781c625fc4d784cb1462279c26a8a3893cf25fc3fd86ad0da619ac4f349af81c625fc1be8207132227844d78a37099628c424392230f8a1f4417b86d3057e127423389e789a228aa4d7d39b1cfa28e42668a309323289c12b825f132226ba4f0ca3d146a289c06389ad13ee27843488a3913ce31644ea49e7946a289c4d6939b272e28da4f0ca270fd6031c4d68d6f13aa038c9c98583146e4e6c17b49c59ce228d420283d693871324518438785ea039a1bec9ad04e227dc83c8025002e270c07389c3135a27dc4bf838714720df41628a2704e64e6c51b87f72702229c49c84cb14621ab42688a2b0cd61b4c3e287fb241a488c51e8a25146a160c72949c3870e216e17a8a38870f09cc4d689f706fa0b148c0827120f21af417b80e30d7a0bdc51387f513ee0b1406389ad13aa0944a5988a712720e1c51e8d6f146a1014512876910b60c0c51b438793ee289ca5988ad10aa09444d682730bfe4bbc5128387137b0c8c0f1437d935a09c44fb9079018e289c13985ff226645544de86bd0fea1a4417b8a3d25de038c51289d503660df24dec271135a455430a826f21fe27dc83c8025002e28e417a897f01ce4e6c51b84d1145619ac8a9923b137710648a5437d86fa0c8cb3c49ad93ee0f0451349a7818e5c224cfd3371455199e333925a86fb289c137837106e60d944d78a3b06fa288a4cdc5870f25265e3f389969323154c51b498d899e28aa202c1cf080925d624393f290fb4bec51b485b84a20ec41fb88a5113222b442a81b3021e4c8c51e8769273e216c9e59399260e0b1c99680a7007221f242dc5812a5228ec2a985410a9e26bc519952f14551ace35982ec8f33099497347978f321ec43cb484d860a0ea206bc7ef01ad1f0e0dd876f07220b3c441889e8f670e941d086a78d0e259a350c7470ea21f82300c64b081e170e2ef8f748ab7359c61685871ab5130672b9360886318b4307864c88130104204440b8e3e1902204d2c70829101e1298251049e2d12202c27304e21e041d4433d84a2093c4c243038b121e52179c1830e5a56a2015ce8707e1009e0138ffb08b6471a013c45508a6400a010c2572f123ab200cc3030aa2006401380210605006601380190606155451440278606154400c84cf09a62a1c4cd40218aaa2a6200cc303003219a4013833d080a101cb80829d1e6100660158027060610142038409003201e403f8f31133e1d7467d85c3155e10942a28ab6803300ac2ad8a5302d628640c3802714ba0cf418180210032101c20486a1013e33ec2608aaf04ae1f0c1e086a7159e4df442085490f6623ac7128ab680570c0c2ac8027138a27f44e184c313d626f2013ca5d1376297454f884d145e009c07480f91d4e2a3a013ca5d13fa2a642de80270056008400c8a090ab62914300831102d609644ba8aa705e62784a17840b076a2982179c2f3067a05449f481b1036a10c4549440b94ba156c52282f30c0200ac188840b285e3a0c5308a930376216ca03497594ba27f454c80270056008400c8a0914f61302426ca5d1099223e837845320d521361788a9e8d4f0cf49e046a1867a0c0c20284071e621d74353455b86060dec2ad45c3867a1014203845f2349156e2608ab10ab60bd42e183030e462a2c350855113351a8619e83030c5e) (q (ReplayFast.packedGroup 6 0x3c416d434784e209cc8998303862e44e2180c27104e644cc13790ff053e0a748a98fd50c5a183c01a885f10c6205c4398301283508861388025002e039cb9e899104e25c9a0f4c271077641540668984836f005c01280e704e609c40999303135e41e2099c1b704e2245c00b8025026607a410ac0e720f107a609981e90b020c0c48b8987036e03fc10a946d2a5208841538a5b13b229a453582510d461a44b74854f0c8a297a110c1b702660c0c48b898704e245543488a6913da2a049cf943d26b1085609981e90606261c0db80ff04420a9c17a8214844327642c48a66842b04cc1818917130e06dc13891550d22269c56541b994fa26142658a72826703fc1688271036e245c83c80e305ee4e6c0f48581130e04cc53e89850b06132c53c8a73038a0e82099c0ff036e0d1c1538271122e0b4483c80e322aa0bdc9cd898703d21e248ab87870d1e031c74b827322663a543b48a210b020c0c30185f10bfe21f445688a51066221444c93a728960e441108215036204cc0dc82db0d3e0e1c24283a10f061a843864485931e007c2fc811b09a201e454684190cd6150c95643a1a636121c11893ae870f09c455e897113322aa408d8487006a0164242914c868f06dc07f830303d2160448b82d104e241e4071898305ee4e6c5338a2b099613445318a5f083250920f4c303122e261c0db81e9068e296c1c3869114d24e6c97d8a66870f0c0c1a38a5b03d2245c4c391d70b5e168c5338a6504be4e4a1a3c1e9122e06dc07f8271054e45448aa8271122e03fc0db82a704e644ccb9e8203068b0c8c85041e98606245c4c381b701fe0094138801703d2276c4ec82a70ed208644f68345070e5cf21a2c7690fd6394c4df939883d30d141818917130e06dc07f83a114b60a9c0d993a11142227c44c8855111225440f48997130a2a0499483468743261c0db80ff26b22294442889927420e84162898726b2229c49c89170f2e245c139832523010e86181891701fe09c48a893a714c645541818987036e009413880170d225cf453480e7093237821a2c1b7130e245c181834501fe276c4f289d90ece0a9ca2581bb0432228444f889913da228c44488a50ade4e9c1c7847b1bc2278a1a2c303122e261c0db80ff068a29e453287eb054e58ac1669708868b0c0c48b8987036e03fc3b381b5068a296c15393a11142227c44c8855114622244a881e90ade265c4c2847b150237841a3d3a714e50d160da8917130e06dc3f58251068e4f2a181c917130e06dc1398271080a0e8451281c3068a0c0c52589d704a2161c62c8347859a4e4a181c30304e609c41d187c50742070c20289870f2a160499288d30b120d1a3cac27304e20e840e189cb018e0c0c1a289870fd606c41d18761080a245c9e5879505ea270a3cac7eb27321e5412f825712b627a44d488af0aba0fcc1b689ee860706dc1a289870fd609cc13883a1045a0e8c3e287610386101448b8025002e039c1c7973d114e24e43ca85810bb20c0c469c9e50b0627a2181c79506060d1e2c38abc868b09cc13883a10362070c5128405122e261c0db80ff07d20094137801714f228fc4ed85bf0b0e0d1c4c280e7067a03344699045068a41821a3c27304e20e840e189db130e101453c85870b7e289451f83a30ec2245c0db826f1446245c4c381b704e20d1c8aa869113cf0bd4540434781fe245c4c381b707d209cc16a82f515021f9c348879523020d1c4a849cb922e06dc4c8c27120f1245e4c381b704e609c41e483d31322245c4ed4987836e09cc1388a89130e0ebc1e38a6d122e27ca4c3c1b701fe180c13985f104e2261c53682a722660bec1928a5722ae28c43864987930e0d8c0db8a8904e609c41d081c3036227cc12883f1115a21544e591330646078c06390789397261c1b18a8901fe09cc13883a1038627cc12883f1114a22b42028ac70b7e289452b81b107461d844f389a507d2272c1bf8adf0fe21c5c48886a305ea2b724e5ca8913e6094407f83e9005209bc00b89cb02c605ac0a8822b05a642524c3c1b701fe2a241398271143e0a9c5368405074228940e18ac70362295c4f985bf04a20d944c388ad07e1287e544827304de09c487f913322720d0452b8a3125fe2b7c1bb89ca93cf03fc0db82711512279c53683af054e287c52b8a3104e644cc30185f10e1a0c948ab4a1f81fe06dc1388a8913ce29b41d782a704e650ea4f3ca8904b603fc076810f036e0fa4139802504de09c400b8405074228940e18ac70362295c07389f30b7e0f1c066904520c20d041a294bd07e1261e07f83e904e609bc138836522e2444489c834505a608aa43ed3812eee26621c7c7eb2eee4d644bb41b79406287c43e838f13a206dc9ac88a7127209cc137920913ce1bcc4b4899b13f2284451a840513fd06de9ac88a71272229444c860304e617c42ff85f904e20a7414f81b713fe10141d183a114221d840d88587130e4b74b11855914390e3e50f887d14061fac51989ff146e0d8c14e829f07e6229444c81b78ed21fac4b6827304de06dc4fc8dbb14620de45068a1b2d2e26aa0dbc0ff04e609bc13882fb226644248bf838f1fc60aac13d94a3006a06dc4324a37946627fc50f887d140609cc13789e7146a25a44fc4a3586ca342a519c27304e2245a43eca0304e609c443e83cb0742070c4e84347868e) (ReplayFast.packedGroup 6 0x6411445bb803216ea2c6c0190b19073600c81cc8f6f00643db49e380324b4a4ecc0192785275e00c974c8ca7006432949d180325e524e5c01926f51bfe00c86fe8cab006432a49c380325c824dfc0192dcd26f600c921a937700649e249af80325a2a4d4c0191cfd269e00c946a93370064a2d415b8032056a4cbc0192841264600c8ada930f006494d498180324b624b8c01924d125be00c93d692db0064980496b80324af24adc0192545253e00c9226922f0064912417d803205f2016c0190059181600c860491a71e2434c48a19bba525437e422184e609bc1108a3e913f121c18046678ffe199a445c45d1c390f6e92683da90fb2a34b9c8a9490e70b14166903e90c729344c084cb148d217e2c28e7a90b74414161904e90af095cb99484d8b6a4cda0b7c25302dd206e12d83f8902f0f2c4cd47b580ea36d23cbc7752b290ec63f883b08613180c1844795a8ea03c23b6c1c710991dae0848d2c8857097c215469f8fee5d222dfc59b2c79168605b94168b33006416880ff261d15f6b3093888adf1f94afe44858fca586a216c3692b010eee2cd938c87630ddc50741eb84ae07aa1d0c3732d5d0c2639383088713113cb2b43878fd639821a1c37110ad0d061e896448607116c21642d586ee52a210ac3e7284507a608496ac82671fc4b10412d8c261a52078c0ff05aa07a4153812d026603c42dc87ad0a360c0a0f4c21503d20d044bd83430996282a1a1c21502661fec92d85f10bfe180c2fc834112f607a4268866b2cb10d0617a821585aa04b407881b7070e0d0c1a08a0313f208545099381114a2264a3381c5280e28421a0c0f1026616c407f82d5054e06dc07880e301e20d0c9098271025a09cc899826f21fe0e1c0db82630252026c14e91390682294452684cf14850e1e0db80f101c603c40db826302660e1c2d293be870f0e1c0db80f1026609cc01285ff04de124c2dc8e75242e0a741ac438784e609bc07881330b72485c10883610f8e1f3c1c342d581fe0b4416a82f702661fec07882d504e209cc98185b90f561f449cd834794ce260c26889eb0cd6297a16ac0f101c604b4139827102664c0c16a434585ea285a1a1c1330b6e03c2180c10110ed04b609683ad025a0ed45014215826616c407841e981e24e6c509412d84e609c4099930314b60f044ff40f1825a09cc1388133260607a44ec80f101fe0854180830384e609c41a2913286030a9c4e842158052005c2a9816283d307a4139827102664c0c0128017060225ec1d88214860303c4991813283d304b4087827304e204cc9818025002e039c0f482d5a0f227fa0f4c34703d204b40788301036a16fc07f824f01da09cc138813326060fa4181881b04560b54452888b114227e4bbb83f125321ed41a0894e860709cc137830313f236ec1a1434781e20d1c1c4430382d60c0a1c4c13304e609c498182ab14c90d1e0f4830101e204cc1558a108603043c012801701ce0c021a1ca0d02da0c0e2a989aa8603093c07f80ed04e20334b9e943485ab03fc07683e904e609bc40d822b114a222cbbb83f10f6a1fc41b182db12d2286453542ab8ffa16620f4c10f03d109ee5428a31147d07a6139827102664c0c52d80ff004a005c0738a03054e07a2110d2ff136908662d993b681e303c4096c27304e204cc981885a81e3086450989d104a609cc1388133260627fc0d980f1025a088430185f10bfe09bc2fc82f5142e133cb2c96f508324472110c10f0b7a09cc1388133260627fc07f83e90c0617c42ff85f905aa0b4c11089f904f6280c3fb938113fa22b4115816b0686588c8b88097053e3f8c8bf860f1e05088607f82d304e609bc6dd8a0d0b7a03fc1f486030be217fc2fc8a03270222b4115816502da0d641bc9622825b086450989d104a609cc1388133260627fc0d980f101fe0aac012801701ce04b435e8221060241843669180860303fc16a897b01da16f41f48389060227e44fe87f714050c062de80ff07d209cc1378dbb141a280c3fb9381146222945138a1a84431af400b802501ce09bc82286cd22450866078827304e204cc98180ff054e299c160827304e204cc98180ff054e27644c880c704324e0452d421984e609c40999303115a21547388a650eea16843d587fb27ea29a42648a62825b25ec50984d5142d03c60788a13025a03c4139827102664c0c07f821905ea280c4b689d1142e26bc2be86a31aee0c04899421984e609c4099930301fe280c4e8897b135e06cc0769381266a22920dbc0ff026f0b4417b412d81e209cc1388133260627fa078c27304e204cc98180ff043225bc5338a5b135e06dc9c09133021e229444282f514d21a8c16d80f501e2133c52f809b1faa00d4042881f104e201c45e812d026e520c850914f0a1a452a10cc271068e0eec1399133044203fc17a83a114fa25c456594b30d460864180c8a50eda1dac44282db01ea03c41808302874309c41dd82f504de43fc0d9810f01fe0e84063812327163f5402c8485158229e4267887f152259ec4dd448584e2094c1399133090a4e0445688551379121609985a10eea2a042648a73090e4fd42bb85050f510e8613883bb20f10e1e3d48523093d0d1e110827304e204cc98189e910b60d1c13880ff05ea27b413790ff0d4625ac14e89db1faa4e0410c8059114a1db43b58301110a)))) (q (q (ReplayFast.packedGroup 6 0x218c72a47018b8a17243ae85608bc75ea400687008b2317242e5846b0afd03ce14f85810fba1f4c3e5806101e616440a687a50bc61b4c19d84970832002c2e285cb1eda140c9448f7d01c6048c2b28df908c6371a2f1c5810bc51646005806101e6183c2c087d30f9602bc3dd85911e321e9472f45918016183c03080f30f7602bc02585810fa61f2c3d28e5f1e26164428c8f008b231e24af48043117a22e4192886f11f63afc0d3850704ee1b6c78382c503a63a5c2c8955312a11eee0578519066e3cf47ce95e9059622f443794b68bc71494aaf85ce81e7002c30787bb0832002c2c085c50b9208d411e89551c6201740ee803b029a082c2818f7d080604bc19188130ac25a140798463053a37e2079c7310806106402a83630b92171c2e5864d0bc630ac614891906f603cc2b482151819204e01d8187035a054c6fc883710760164410886b10260204064827692ab0cec6db47bb8f763cf4709833b00b91eee005860f0b0217242e395e9008622f4437827712aa38c402e814d2a961eea4aac33b00ba25524c1c60d008249c24bdcdcd27aa3b1208ac00b022a5d2a4bbd5371dd125562c084a512aa38aa4b9c25712ed255e12f871513c91b7694c93eb0db925462b28f04910f1c541c340ab80b202aa431c33b1ef9173e3dd85cf1cd51eee19d83231db11ec61ba96d48e731c6cb0043bb838a0eec21089e88b7b1fa42de92cf12ae25444a189110d861ce23cac33b207517c684682c322dd101612b87f12bb90e3e0fd924a868f10646b3433d820a04244cb427b827a3842110c2db0f764e3a0dcc4f1089506de139826f06f24bfa00bc27304de005c1b181b7037209ec1108373138e4bfc52a427b867e0da44cc41b9836e28c42ac899c836f0dd41b3837104f5005e0db840503721ab419e897b1406096c07f80ed002e03c41d583f1115a20cc454894302361b4c30185f10bfe17e43218669053e19ac50e8a0700fe04cc4c7433d936a0cf44e287cf01e20f540db840503721ab49cd86d3036e09cc13786430cd20a7c335835b071e0d1c44389a50df626821c7cad510c61bec568434789a2221c55086fb15450cf607f81b7136a06e435680f107b216c419e82a7068d0cf60db81b90d5a0cf43d88029853e27aa00bc38f136a06dc19e81b912e61e5406386ad0052007c01280170da60a84335811709a226b450449738d5a03c413993d90da608144ea47958d5a09c450986d305420a7c08b888c8b4b1fa42c192c0871f26d40db838f080b1f143fd8794871f26144b9898512f606e40db86ad067a03c41d583f1114a22642d289a50f2a0f643b08405071e26522d2c0ff05a203c41ea898328962654ba785a50f49275615081171f6d26d607881b707c20cf44d8c3d70eee1fecb2049ab867642b24cec9b506ca26c24ccca5506ca2a124c9c27304e20c5c89b498f84e609bc4fc92ff13552626a51803510ca21b44339229104a25fe40694e5067e28da4bbc16d1c691ec6139827122620c948a4477990024d1219ec7790f6215442aa833c8f631de40dc87ff0cd2496a3bcc6f301e2180c13985f104e21c343cd879f0ef203fc16887b105ed0cf619e8a9b159613444ce47b18372180c139801f04de17e435686d30c8619ac14f87b11b76218c443c887130a1344537488781e20eac3fb93811152250c4438aa114860dccb95488784be13444d0942d2d99218e4cc8ad114fa096c1b996cc8f63172c22584bf047e09141ac975a8ef316c4990822d13ed0cf619e8999099e262219ec4d309aa2a520dcc33d0ef206e42a78a6f098e29ca3bcc33d0ef21ec4556897f1536132c2a78aca8f6325dc9cd833d01fe03b407883ab131e0f543d88a0b1552298c2689381054e2a34452866b110a4ccc4f547b192ee03c419e898f07aa4e6c07f825b0756180c2f885ff0bf2132c50a8a67054e28e49d387b10fe2221c20e889b14620e3417d8862931f4e6c3ca87c50fa2264c26584c7131e2a524c9caa909a22a344c7c66b0da525de012801701ce03c41f083d7004a17fc20284930b66128a19ec33d130a264c4d2898f0ef226744bb897384be095c4cc855312e525de4bd89850fd628e44c18405138a26543b087c50fa20e3e1c785810b064f644cc438f930a1fac07883ab07ee229c49c92dd134219a4369433d930a264c4d2898f01e20eac07f8977067a25ec1ee8405071e26544528587140a27549c94993931e1de44ce80250bfe1fec4c98999098626242d98419093a124c202879713061c1c4d087ef0372097c51c897a932703c41d58553264225cc2a785510a82092c4c289891342264c3f895f706ee55ca51cc0f1075603fc15393bd07ed1de63bc8a39131e13142a789889473134c266854f151904de35e8136946f1934a6c808693c30a9cb7f93a093ab221416393a68ef327844ea44fd8ef213f492a4a1f8b46071450f4a3580e64022519c5872ea91e463f386fb06e61e449c89540945725bc1054a2784c6038c512c5b5144327641054a1f84c64ae250cc26125ea082250bd133058a4602508c1090059283e2d987ac8b3f167c0e28a28941b17e431c863700ee00b24ffd45d093204fa4fec7d70f921d7a328c0db0251193e32885db0c9d18ee31d977e93e70a5c17649ed879e4b724f4c5b5038a0eec24380e5093d27961b996cb28f9006600c8b5a8453) (q (ReplayFast.packedGroup 6 0x3c0c385c5007203ac2e48561089e1464098800b0c1e01541ba864d123e22ec2078114807300e409888128073020c00781870072091c77d955f09c900e600781870b8a172409880af0016020c01c8ee1130622d440680ab0ac2113c02a860d0c9622dc49382430fb25d2c13c835f2dea26141918ebb0dca0c3c1c98ef51d261a444c740ab8e62155404180391dc204c40058055095e3744a4284248073003c0c3813101061f2c2e285c90fb2185a007c0390a2e020c11a8131001600e4ba581d506463aec0a6860f0b8e1724a9b8ee9025e26143ec824304f20d7c372830f07263a4c201803f0156374477095e909c622cc45e8ee3245221bc031952704ee0aa400741d5846a020c3ec8243026200e4ba5827906be002c3078055015e0174291850f2432382c7708ee91d760ff4af481d50dbe22cc2c98ee4846b04c401c832f050900e601c832f007202ac09880af00ba0cc419483171bf238c476c8f19034a09ea01cc1310156020c6e88efb0072382c11a80af085e13961928eba885f020c77d81a5066e08f613d8edc846b020c11a8581029a10bc292955f1d7500e6098800b0c1e020c11a8ee12bd222f441f803900b908d60418581046a08f420c87d32a8a146441b8ee309ca106409887dd0f9617142e586d30a5120de098851910270cbc05747d3810602ac6e883311bf1185e20c85172b55139610581310016115c41b88128073020c2e485c703ba00e40a9842f025e25dc75d442f81060c641938efa884b1394771411586623cf2055c131015602bc00580830a321094770846127aa00dca3288bd022a3c3a212c331026202ac05785190a36002c79e846127aa00dca3288bd085e045641394dc81d704c404187cb0fb2146c3af40ab8262020c3e587d9029a109408a80ab0c2e14143af40ab829a109408a955f010602ac1918eba81571064227814d084a0454aaf80790262002c0558827117a0c644bd40ab8066021c07580aa8c2f053430b4115846a090c03c8083035e04c41238ee9022a145c7934425829a08d41218079010606bc2708425048d185e11a824300f2020c0d785c50b921582212c08302625d2c13c82a2848f04c404185810f9617142e487d90ebe515c2b041318542185c28c80830262091c3e98df2848f109404186170a2e14641508131128e1b5c12385c50832172411a8243035e158439888b90dfa24ec41688a112aa3944aa984971c7224d46ff48a1884a1b5c2e286170832172411a82430a32020c15081af0ac21cc46ef9553092e372c4508dbe92ab020c0c68ee52aa6125c74989351c15251e77d89991cd5091e09882a10c2e146428b8083048e1f4c3c48efb031a39aa3e9ce65031a3bd2098c6170a2e1f2c3e985810f4a109411a82430a32020c15081af0a0610642e2823d0b8e172c5c4820b01c6125c4a381310f1236e45ae49478c2e146411a85c50486020c15081af0832172c5ec8bf109862f32212c2350486185c28c8083054206bc2818517083216442c087d30f9617242e58f451caa3ba46f1818d128e1e945ec8be3084a2f324a3c6170a06145c7be87891ef122e630b85170f961f4c2c087a50a3210642c880830b92171c2e585651afe35846c884251dc63d641998e4c907b0cc473541318c2e125c28b84190b2217142e385cb1eb23db42b284ab16ba35e407185890261185e30b89470a363cf404183311dc1185e30b89470a362554041861b008657a445e882710de52dc198831706523b6478c883d1bf2016c22a94dd010a061c13d81171c6120f612187d9034a09ec71882c31d720e4c14a883c8c2f251c283851b010617142e48ee91df61b5c30b899d1ba211dc0d285610e6257a445c892f0dfa3bd24cec95508aa251c28d80831df6185c4a288bd104e00dc19283371d763b744aa89470106016ca6e8085030e09ec08b8e0a928f020c2c089470a4a557c4ce8e3f1cd60c6c71d499daabe020c4ce8efb064e3aea4ced55f06660c6476c4999831a37e24a3c9471c92020c1978ee0932b5dac2b049478eaa187404185810c3657a445b8927132a0cbc1918ebb18061e1477a898f128e3a4a4cac7550c3a020c2c08e3f062e38ec60187851cca263c4a38e38931f0b1414d4985930a38fc1948e42930b0cbc19a8edc92ab16440418ee3065e3934198851b1eb125461b38cca922b011c0b148378b021f4c3e587a4848f37e43c48df281e72e1c24940838526020c14f800a810703cc28b88370c1e03cc0418055048e17142e487570ac2061c0d68915081e519445a880d0c961b1c6f949158b8a091c2e480f30eae15840d68187106e254401f860f010601546eb8059010e209c490864b0d8e3cda41bc95101e6091c2e285c90fb2172c3ab8561035a0c8c48a88371bae1b9422d8f1f088e00749c38310922b183c04180550b92172c22995e908c222cc6ed8dcd2452111c3728053003a24524a8c643050a03ca123c0f30eae091a431c60d1d4120ee3078059131120de1918ec4848f10642c0849d053e1064123829d08f1091e20c8581048e02e42534247853e018400580f3050a11b42ab87dd048e554c17680550832113c2e485c70b96383ca9e805307020bdc19f810f050620dc43a88bb130520de79b8dd71d3a18541628964902717142e3855b1b8e16142c18c328e0311dc0d687008f77171c2e485cf2a6e) (ReplayFast.packedGroup 6 0x17162e285248f431dfc30245d58f4203220ffc1ff0baa09b2647c20724953166a29955098a718ec2244c2b985643747e1845521c530ae615846108a63efa615cfbd08b6436a614c72b0e4e18125f1c2d101fe0fbc1588399122e02ba5ecd027058a3f725d5c71717552e4e15e85fb06291a1634280c8970f0c8c8bb4b5b8e921d4c064457d97da15f46d44b37929a3edc2308f4e9633008c0c24b118a9e201229dc53b0ac12b8606483a9095e1cba56fc39907ad2b761cc80ae95b7185c1c08ad78e9a1d6c0644ad595aa3ff42288ffa95ab116422f91c295a7331c1b48d1e959f275c3d54acb86de2eea564c45f23552b1e7f6845f232d2b167e9845f22752b0605d810c957f57242b04abd8a22128a55dd73717252ae60be91e0956f56fcab4901108a6406a559c0370c1a4baa53fd159156629fc7ec4ab388a611547ee4ab19ed22472557cab1155e400a558caaf08b24732409c81323412abe22b84631ff92ab60668c18950f066c0d180ae804f009c54391c2955724843254aa98a7211e23d9c0b70f660ada553c0b501cd2a8e668836f1781164613c8811015e253c2c84a9f9f06130c59f4a99847208c41064a938f9e1f143af4a71952629c460c4a9387920f1c61941f383fa07cc05745db806e01642ed405d901222fc02e886093ff02dc34492df13fe124a547c45b25d52a3661783c71a39176e04294eb103e176c77b4a8b9cba4f52544c61d0dca4be2543d1cd08c23ff2540d1a3067642e253dc62b14d529d602296b7283a29ce48b86de94e30f4c6904a6d8a72111a535c60d2a1529a6306952b1c39299e19d907a94cb016431694b894c706740d480ae94c327640574a5f827a00b252ec125023a02ba462c1b50ece2312509c4191425296e30786152111296696894d294af038c7cb4a5584c6070c1054a5392b61e92528c58d134929361b48cca947b2c54588836d16410e261c48a3c949703040574a3b899e28ea4f4c9e9285a1344a18899d06da243a523c58d0aed2916694836b19c528fe4f8835f0c6a19ba51dc4c319c10e261c48a3b18fd0e261c484c7191d28f658c8b1c9477132c6424a39892a42fa51bc5190a06430201cc81d00722f0a51ad28311a528ae30a861921f528762f2867109da158c2494a158cd2284e2a892889417524c4b396330be61a1c34e856128da19ba504c03b2a11280e16686770d9927e61bb8bc293d33e0ca1683651ec5275668b84cd1a3920a69508492800f534c00388288f2b1e5484649c7895e0c424e2c4c5098636aa4dac4c5186d26b64d69083058645824d6c2c5059a41624d2c6850925268659b8cff0996340a4cecb2b0996334a487d6cf16790d1e1a386d78dae36142638b788daf1344b58434796b235442658346880319dc20086110dae49dc93a45e78dde4cf4a9b45e38c2219dc20085650dae243c2f388cf102a178a062c99b005a13fc06d81cd091e03124ccc5890b0630aa4c3c1cb038e00b24c2c57b0925260e4cd812892f708c49bf497787da05dc057496fa7da0e8a4b5c26308492556278859b28b9254e1c986ee928f186caf4493b8b320bb245cc2df1b412286038806d015d20f62648af4906f00dc5594813865e435a403c127015d1f861ce80ae8fbb07b405747d99e2a0c9475e46e7808e1b9a3e9c16116c11f2e05f80ae8f7709441b895b28e8b02bc4ec86e6831306240f14001800228d231dc0010c751c060008a2a8d43000435046eb80021baa373c0012ad51b8e0008e2e8dbf0004742469d80021a7230bc0012a0d17860008c528b9f000465f42278002089a2e5c0011de1172600097748b8f0004b3b45c580021b9a2c9c0010dc5164600092008acf0004bd241a180020682294c0011e81143e00092ba89cb000496444e380024a1a257c001275110be0009230884b000493944038002261a0a1c00102850f7e000896e855300049d5429980024a52142c001199d09ee0008952849300044b5424780021d12121c001252d03ae000924081a300048ff40c980021f82057c001049102ae00081ed2ad50036006800501a1020e6d0933c80c3177c240405d8bca17842408009086501561bb856680730dbc318400f9b2613146b8400b90ce2034a7f4001801e000428a800b00ba0cec057400b801e000428880831cd600fc3dd812f00aa108c20185cf015601740078001048e186c005870104f603ac02d84151166201cb7a94eb0072032475c8e310726081c2d983de8017020c123800b00aa39ac6d988b3117a209c45a880d050a37e4914880908a600fc3dd812f08065bd412180610d92018ca938dc90552201a142c80900aa186c0418e6b007e376202ac05d0b92172c14293110b22138c030800b04f6015414c824727aa1184a3288b3116a061c914880d29ca12bc207c33f29150a66007851100010a160418e4d06763d6213dc0831bf20cec6e2424781063cf419d8e4884870a6402e423d859a5bd20eac5b507c102ae04181d51e320cd40558e6a83ab0cdc0ea4235806a3a7a0eac33b0156390a02ec05d01063bec19d80ab1c7d04c601182bc815f0a7c057411580224fe2075cdf91e7a11547ac405d801e0004041851500b902ae00785150001020e007851300010176197883c80730b147ce400f8072146c0988039029a01740078187010602ac7058efb064a0cdc11e8eba8157))) (q (ReplayFast.packedGroup 6 0x50479b4ffd8d5619027efd2f909391d7e3ed87cd0ebd3f4e862832322e93e8e99e86ee9f3b5a6c3728ed7828a050476b830e9f371fe43af4f9597722ef42648bba8d0b579c1b88f8e8d031a043424f8fae46598c5ea84c317d9064e0a881929f1719e452c4229845227f27c4c45121c53e1e218860f2a193e16a9894990d6a0c02382c705049120f657b883d15dd3e06343868316b53dee0218f7a9efb0e74a7783149ef700ec01f90369ef31c5c0b595ce9eef1f5c3e886f113513dcea5a84a0931b263425349b5972230b44da8c489a1b13542668d0c987330e458484cb18913dc64d484be9ecf1fc47b34f6f9852272a7b6cf6d066a0c748594f6da2fe0c8c86a4f69a26a0c8c8534c358b9a30d2534c45d14d12ace2298ab2906f117c41b4f6786ee5852202c37708091ede07887b697f30f045fc4f639c2e302a750c45b1d4137161208dc49573595455c498f8c2a263a4e7c7f1139d27ce35c89f28ca303ec3284f1f8dda3c7a7b0c25324893d760bd93649eb70bd400b4f59812a023c04d801700593d5e2e093f69c6b095c71a44858df612124bcc3c712f11b3616686cc9ea70cd419b90c89e9b3c4c63d4f49a91a368421281fd093926364c684a09e8f425c191910a98270bd400b8c129e8b166c25341e7849a079a7a1c35d2c6a253a6ffcdff04de0d627a0cbb702a230626dacdb51a7d0d0e625834317dd382eb428bbb1a7e307c69981e71a79272eb1a89ca9c0b0dc45e54ad395a60d94b404bb597de2ed47058bf097670ddc1b68bb295973814565495192a20dc41b28bac9e7b0d941b88ba69e7718d431b856102fa14fc27a8a0c9e6f05140574f35a32e11448cc4e139c26346a606cc0d1861375e6eb8d64997f32fc6b34e2b81e2275c7154f338e1625b26efc5fb0d0e38940644c1392da377a606cc1318660ee4606407782fa14cc03b4f2f98e20dcc6444e2b8ff61eac2898e2a9e5b583c5d0837118f53cae1bb8c929e530c243024f27973a329c1bb8c7699c7338c0644f25972e322464587b118e12e8e5d18b9c9817302cb128c7c97472e545d195f917013c8e12b8725878a1c92790d5e1061930ae5fe8c8b190a57e4638402798560cd40134f1f872e0c3a414c8290c093c7606c80df00593c662b08507298925ae1f0896b07b13c4e60483cb195d3c3e3fd89eb1e171f443d54f0988ae4072783c26301c604a2605c3c50786302a782c7f107e525de4bb958525fd27de4fb83e09e073b741af4f018c265cfc34b421da53e08745fd4eff8a26129a77ed67d26ce25b277dd64f13d53be66028a0519393bde6458c7117fa28146414a5594aa0f6277ac6d324b64062718c26326a238c22adc55b133230cc2c28d609de309ac0944eef81e2083c108804713b13bae0e685789dd35c5c16096ec9dcf146c6fd4ee587da253c01680af028a0d82622d6e5260914a60718263254e5b949a881290a523112771c0e31dc34d446bc4edf82d6215a76ec9bf2dc93b669a185608e531ca43204ed787d602ba768c7072f093b3616582c522a53b163e687df0da53b0e316958f29c93b0616282cb21fd3ae675c846308be46a274bce971fbd3afe16282cb2bad3af689c82c523413aee3e395169d733fbc22e8ff49d6f010c6f84eb1858a0b3482d4ea18c1e3a82757c2c505963f521deca7103860ef2753c51708f13a8601a92ea9d3f00d45324ae7a0f20b245734e9d9d3a47c4231901a9d3b115c22c90269d37117c74a4e978582401274ac61b1e7d3a4ea3180849d0b05f44a78e249cff19fc05884ab29f21b22738d14705824682735d1050582448a732c077039939861628fd69cbb404422c91e29cab0b147ec4e5388a20e12728c51f094539367578dfa9c931a1c0644e43859a410a71fcfa5059a3fda71dc2c920e138e616582cd20cd38de16691aa9c6314441054a6d800229b405747e187da060c3f092629c5f5c3416682c520a5389631a872e877b389469083bd19e938ae3fd87a69c4b0f241d78d0899b7336c5e58ba706da2eda70bc3c1079a0f3c6124e139aca335cb838c2c9c230c141ec4cdba9e20dac1bb8cda9c170ee45d6438d854e0e326ffcc2906b937e605f95749be7129c2cb95509bc70e4c18785fb1cf137861b38cec8b8b164c2e245358a6a37426efc68b0c0937761198241035d270e05f82bc8e831fb43a047a181c2036c4e143a987521dec3d04ddb8c3a164c3864dd7874230b2622c0fb132130d661a85890b0631123bfc77b0efe0062564cac91fed37461f580c919f7090c67d4dc78f9e371a6e6d1ab1fee11548d84add95ba17826e5d16d295e47ea6e4ca6328ed30762c48c1c9b8f1a2c6144dc58282271a3c0c7812b2514d629a85609ae318b431591148acf35c42b34dbf838e02bc0a083a89633006c58c4db9800211320f3c15103cd36de24588769b6b1bec69e4db384b251426c8cd210df6347a65fcd03197e335a6c7c41908f1362e25a86e29aff00042254d7984c6082a6bbc5550aae0e022eac79d0ba935c63e7839706b925be1ec830712dd34b60008446970f2e1c8634d0bab3a350267fc14b005925464a88bba99f71dec3024ce399d21ca43024a4d949a34f2670d1890646437a29ac5350a492a8e5518d4499a30974a284ccf9da2021a565cccb159634f265fc3b91ac913ce12c8aea830b1bc40a184f30309) (q (ReplayFast.packedGroup 6 0xbd400b81d504c2092c1eb8dd10e1e0f843bb82f1046608b433586430afe0ea4257860518261224246802f250214ac717402f83aa098412583e107ae1ddc33086570c861b3c33582f10da20bd400b8dd10e1e15fc119822d075212bc6098605091a1224248867103461e1435e80e71c9a00bc2e58451058a105c562832f2145172e0ea818705ea1af42e5852ba4be2d741b98dd70a56457a2e5c88d24d2519420b91188aff075413083e11b423b2a125c2f5002e1b3c368822d0cc2195c1258c0b03aa09843358e2b0b962b1c6378f2f2ae215fc56a45cb85ea005c36786d1045a198432b824b181607541308233046219ac57381d70316172c97f89e99ce2195c36782f50a8e112c25f89e898170aa48f3457fab924d842bf8c2884970bc432b866103aa0984118824b0cd61b44367864305ea005c6d088770942075ca46849d089237443878513141e0e246158c0b15a930aebb094f324be0dccac54c0b8596114672e845108be406a563cc2b18162b1a939c0e501ba245a90ac15d12e206ba8ffc19b1e97171c9f3413f8f02368409f4f0f872a0d62730c6d30d521aac1144acf901a52ea0eac1d505452ade2d68f0e83ab19a40ea4a5184b65ae24ebc2f5002e2b3a1d0c9d72509075632b866103aa200c2d385d9046608bc116824b20ae127405c85410a9e4e6c32182f5002e1af40eb927301ce112c01786cf05e25e842e28da114a220a490a84e50ce212341ac870f2a6e14943798c030f0a0e84ad38f2d1c0a2adc72e832f08be11447df4ab7882e398403f8ab706e6131c5eb4ab7898e2ee21d0cab707422b247a589011fdd0e866388bfd0742322255bc88d24d2105c88c8ac9218e51940a88f412d9a30c253fcab7058a29fa38fc71f23fd3cf679e8bb706ce331a956c513042107560ea82a2955b2ab459e52a5abb247043c691b891cf1fac47352a39aa22d642658d668f070e7c3c152a1980a2bf42658bfe9d2f3abc74b529b92ce3684252528f83024a6a0eac66903a9274e12e89d2a4f3145424e4e05a51e0dcc7024b9b973a2e845c084ad1735105e93c8416a5370424b5a4e65846e08e47324e49a926392473c528fad76347a940c38508be2a0a0eac1d5251e0bd49404e4dab0e4ba4b37801b03ae40740a78e4ca5032afc792525f921e346a792cb331596134466d41d583aa0a8a29ad7292379075629a8f25094e4f1c0ea4f258a6a1b443678643251e38e417886610cae38ac2508da11e49323e33c853b858a240229ad28f0d9e1b4417886610cae4a0417a96bd0a76158429380c7002e1af4ab38dfb0a6a1e144eb84e519c633a460985370ce2323c7bac4890711323e4469269006e117c20888b310123dd492f453585ea559c00b95a51bb614d41ec453b8ac20bd400b9493291a36846e8853b0a6e2b7425c9673191e1272940c6570cc21b443678643251e4a6c7388e2b1e4b3c945638c0b250231ba94dc6570cc20bc436886cf251e0bd400b948d1b4237442b0853b0a6e12e46d0948d2926127428985b504da075c371839d241149ae9358414a52f2c54590837715c94a3694b928d17754a5e1ba83711a794a563bb83d6a5230bc46d0432186420ce4856528f8cd60a8a946c37317dd4a1e0ac81ed000200b28b9c32322e5170e20a85c314d54a0617a80171ba21f3c68a5279a4d604b293bc5871b3d49ce118822f0a2a4624142526f82a25182934d6df23553af62da849c9ce339c41658ebc9eeb184c7ba8412a4bf5d0c88c525da5da192a929c7030e1618128ccc4612de939fe89c919b222239fc8cc524f9ff20cec7dc524586620c5c7f55243a2e60c948d64a358c2a28d413b457f889615fc037848910ed490633c8900a4775d5c2bf47838d0e1e0a918d70320dd18f6bcf863ca45f3cdc188522d90064d7a163d0a1206a0b1c86b5227adea465a912cebb26c1487e33c86cca4374f1c1f052158c0a389434052138c6e35fa15ac2b505d91ebe35c87af02165dea5cccb9d17322e7a906c6c70c9d4786614835e8c7b572422291e10c7a0d7a902d4fd2403556c43a51f18d7247c28ffc721089547c608582eca3cf4e8c302518195f246045f74e519ca212828e9c0c90c761cba8e7cc2906b5455e3068613237938ee3488bf69c7338e471d9156a3871a446b3518981721272519c6910fce28ca8c2c59b12e946062658bd6a2f7122424e517588324f1a068c11d01a145c68e0833b064a431c90e9176a2d302dc8b0c2e32cd9457e1e092faa2b33cdc1895157a0ce0b348d05155a8ba084c47b45e78bce3684a045153935212e28a8d6f707f25a646d4510ba21634841e88c18a29f0c8c8bd514d859242228a3d6e90f7a562a899d6fd23b515ce25384a10ae6269288ad07f059a47a2885c3c5078630ca6a1cd430b0634d2882cd211a36160c68c50ff9f1e05444da50b1abce0f0c4da4df39be6128283cc323221940ee81d8bba9b5736ac83c8b79099a361283cc4c909aa2d92573d73d15cd41c61cd83d8a0d7479c1929184a0c3202404c4de59bca1b4a0c7d731031d41761a78395015d41668fe82cd2115415e2d384a69adf1f946b75055887212243025053899631ca81dcaeb09962ee281bd23d262140be65284c3192137ae41e84d51bd540760fd81f1015d371e3eb8dc6a01f17a498a500986261aec2e54dab96fa36ac2658d889e6f) (ReplayFast.packedGroup 6 0x16dc6bb83d707da19ac75d86d324b60a7414990af0d5636e423c43438caa197a015c0170cd60a7414982f11d763b146bb847900560f841ec90af0b6a213466180dd0a4a12740fd894f085e00046c5402b8a8619ac14e82f108f20d8c01585250bce2ad2015c4230a9e15542ab85430b02166c2da96851ec6221c6d980c703ae37943f184851c1600ac45488a711da250c49c8bf12c320d0a242d29f0ba234dc94f8485184a12b469c4a2394463b0c7664db3a6c633466d08ae698fb0b1482f48879b66221c63b8c7b19a231f22f3d5370bce1bba9d1c2e117c54e7e21584f31775452e5a18b450b062d2a829c2250235307660e9686843b087463b93cb180936c6162914a97571c545d54dadad4a56226d1cca91b622c8a692c5831b452cfe59f958d09aa34926cbd05316292fc66d68d9728d22fc2443c62f194e2e7464b888719514c76598937516d113ce12e84f2a563005c016931d01cd271e95889c69b6736cc58e539983de058a829d05318ed4e5e58d8b1d0b062c8a395c0b30219089e3958226a7231bbca2b4e879d0e2e0a5d4cba917714cc68cf919720ce44443168a6899ff276467f521184b64cc408d4641819219042c64db3a53e2bac5a48db316954766908832923b14e3e86a90a11f7640d43078930a2fb434c191917ca71b183c4c4531d93b2052a7becf5300be4822614c465271929166148a44815708ec0554db386ea36ca637d4431ea527ce05f8f7c87773d6c1dd416182c231ba394c6b50e510ad63f5931c8207040c15a4683821627ca175c68305d5297e1398a5e93cf279c00b4a9b802e0bd454d4345868a005a0c2c23f03093cee2fc8f3a95c30fac57046018c1a180203bc01100ed29d600b8a749bbf1a0c6ef538d8c6e5a9a50ac66d142923162c388c48b2309bc2c84a8b88be2a2a055c22d01551e461e287909eaf0f9c7ab538b88be59ea76fc36b1dbd4e266548c9d0b0e30129bfd1610261487635c8da7887636da623cda7189631442c18c469c533d4c36d920898733d4c90e920898530ddcb82443b88764af2214ce29291210a458e4b03987230a426a8b02a6f74d940f081df20652c0e61c8b0318514de65658b3309aa5682608c3cd17f20ed4608536baac608fc6835367852647c417b4cfda2c203220b0c3c1076a0f3c67e415982c20564016526b831658ea6d3d26b0b1216146d349e393c60bda9b2d0b9233a0774833535fa6be0f341e18c76a6bf30141e08c1ea69b57ac63c5349827a487472e830ca677135457e453d8a7a02ba098c13101914cd614382f685d70bacb0b533385d20bda996c3792ee14ca62db820ca62b0a5414b95eca3b30cc48ec4f53a60e3d4c54047db8f8e1f6a987c08f051a05fc0f4530b84ba5872908d21123394c1e19783290662436218dc31b2d114c16147835ea603196c14782a2a5df05b4b1352ed88f2528415152eb9e6e0c3249bc7bd126d4ba612287df10ed4b9e8ee8463200d4b76869833b23b14b6621c86b509714b4e43b84bb0d6a112a968ca11259f26a443b52c9ab0a082a963cf4f08c63eda323c71502da191c298433d867a21da962c33d097d4b0e0fc81ef05313e2622e8f88a5830054ae152bf86a20e5c06452bd942212fa95dd0cb0676472a61ac4cf18694ae638b816b2b994ac61f5830c9b6f00b45088db6967f2cfc5a34ec9a1ba0c8c8c34d2d9d9234b2851d0a308ba117c8144e658b2e39942bd52878462176293cc9af1dc949de0fb9286967f2cfc5a2406f80de0432050c0a101a92ce659c8b7699df33bc9ba8d96a4d749dc6d64b3996f22cc41dc8b38a4bb1fbc39e5215867e0e0281bd03708f1484e7af94e4a3cf08e41188208a15f08dc1ca8360879734746b583cb185d33c67698ddd19e1428e809846323d52cfe26484d5167d14fe6b58d6709923542220c5610a0e110429f4d25899a349241ec83d17a613345f6508797ee16245c74f758b122dfa508c105142133c613b96f510ca471c88e969d1ff527263e389c8960713245814ce799ce33c438d8d988e5310fc3944ed7866e0cd4aff458f8c5a163a72ec6ed1a2939364a783609c57076c8434ddd8c36186430791ea9baf2d646b584cd1aa13756b3294689b8b5bd48e24ce3838a15e2615cf37138d30a661c8b07099a30da3edc7cf0fae1f6c6714c139dae0c422e7c15d25e10756935869682631a1c1cf81310b9d00be017855903a9302ea168ad589a21242563cd6506e6346a526cc2d0996309a4f4c0590c5a49724ebc4d10b951f2e0598a86805f00bc15144fb9a1e13ec302431b8f960ccc18d90ae8f97436418c91828b9731dc653836d18c115fe02080371f7514ae4ad87a6892329341b2837319d911463fd89d6882f30a49b0402f83aa154c01743a9922e4bc2125c0bb0f9500be01781d505ea005c90a81d50cd600bc12586cf05ea0ea441c82f508a10ea60d792f512f637740bc9213097e0e22125c1d5005e0bd400b92150496129c25092911baa2b9a125c1d50d9e19ac01786d105ea005c0eb824b08a206bc97a97711b8a198432b841707520f5a228d3e7017249e220bd77112f627a2125c02f0da21b3c0ea82f529264bdc0d7977102f2377c1788966805f1b4432b86cf0cc20bd400b81d504c2092c1eb866b005e0f843bb82f1046608b42bf83a9095e18147ba8c12805f1b4432b86cf0cc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34a42648d4082af1f44320414b817e3cdc1ce8b92828f02fc1ce896322b1025e79b86ba8007025c00180e300064d44adc4003828e048c001405facb63b92001c00307da099c0db817706f229dc0af81571336051c2e38997135e0004184828d25fe017c0e7839d0a3614544bb8f9113921f5c2ab863d00a615642a980c70296061c19e8489082e181c7b181cb0ab6094a0e5c2f5021e31ac54885751946133c0e54a919d2e2a4416291c88007051c09180028f430b04165915c8aeb31dc77c8ca8888f0e8c5fe83c318e1094e88f91c528ca40020cdc707141d000e00180f104a6057c0ab899b04ce146c0d385590aae051c17a84470aea155c2ac8ad30336069c2a382a304f24d5440880af0362146c28a81a7029a15642a9855701e2031c63791d9039e1df42ad96312589111e00182530a36069c2ac85570a8e052c17a84470aeb17b461c444785464d547984253828e000c07882530f410e8e1e083cd1831094e133814b028e000c2a385570aa615640cf83a3018e37ec1b1818705ea0a7c08e82ef14ba0a4c2238f6304a64bac1ce81cf1dee15d4677887f8d8e3b32129c1b1182a073c65f8c0d02de094c6b68d21191635ac66e8cbb1a125ae4363887e982b156c8be85131569111e60a8447042616aa60acc152d4652347b685750d8e321c6828cd9142f0bec50b4c15a606283c6d08a0d8a2612721d1c0c71bf6171c17a829f023a0bbc52e97171ec60e8c60b84cf18290e8e7988777038e2834b4d83a329ee32f46124a0d9dae5c5a001c1470246155c00141cba5f6342a001c147023a319c1eb83eb0aa6055c0af814d0396052c17a8559150e141c0cd85150a36511c0d880b52ce22b7c0e7899700a6000a2f3c5e71fce11747f245e788c6117c8c34003823a0f841eb877707061e141d580c705ea043c69b8a0d25fa1e9433786f10fc6181c0018ad322e2179c638967917f9179e44694eb2dbd000e17a85e715922b146cf829b0cf2248c496887910de0abc00182768bcf1244267924508be41ac2f383732b39367e564888d08be5b7a69bc2ef023a031c17a82a329423cc4569877d1cee12fa633c1470246072c2ac8557028e0bd4a2387a08397051c08e81470246072c0a380b7016a031c0a589f71c66185a548c03724e24abc040477d8efa5a64b6c41cb834e151c1eb83eb0aa60dfc0a3814b030e155c0cf861707ae073c1d580c7053e0a4c07081cb0bf2007c2258f31152a2a444ef958314dd072eb8e83d7038e073cb3883e1021e00b407e85b3093a271c0e58b37129a02247db4c45a3d2118c80849c79c02111235dd22f0d76271a0a3c097028d260e15c85f32b0d051e6338267028e057c0ab8d371305051e0a38c4498cf025c9a84147812e069c0a343b798ce0edc5fd4d958b0a320a6c5d2530c4535ee9aa82ed23e25a32696d351254e34b2677cd69185e58b46b14339a3b643dc19c91fc8aeb472480294652245085e1778da0828f085c078827304e24d444fb40f3828e03ca223c23b047215d20e5c23b07ae0f843cd81c703961c0c385879f005a26a422345759e6e5a6a223d1d301f903ce060857501e5085e14f83790ab2154c2ab854706c64adc0a582f505de33bc2238f31094e16042d9859b1ec65b644da95e72b5e085a677c2670296014400e8982829733bc0718267029633bc04b8ced82ba33b42888b6099df025c6774d398a8e54c2677ccef009a099c0a58ced046e34dc06d89169a6f09c413989f701e133be133814b2dca33b21edd45d07b533b628c81ae99d72fc4541845b135933969aa82a298a33c4c1e483c718a1052e04b814b01c6052c0ae8e308f2b0b0c162879499bf18644b24c479fd20c94815414b834e052a3bed5e72cf226d232ad45d25be0af43be857689e733ac10ac4c519bd052e17a8557053e140c0d6819f0ab2154c2a3851106c6145c133837905de052c08e8497042a2ad43d68f631cc64b7427992e9110e33942ad8c4725ce30d437d8ca91d7e3a5a279cf632db226d4af38ce52d32574c2ad88a9155e4b9c61a88ed08461bec6774215823a0bd41d583e107ae39dc97e83eb0eee517443b80c914ba1f8cb3896d9136a579c7a78fb72ba6118c4568217121217ba0a5c51704ce0bd495392b502524d44696814b156a42c4b6c89b52bce2abcb4c95d3115a242467285ef042d052e9a883e1249a0eac07482f50842052c17c96d9136a579cb4c82512ba622b448485ef09e65b644da95e72d32574c45689090bde085c45488ed042a115c67593751b2517be2f79649099e130c6bd414b829627dc138899a842f335c7098d551ac605c432a42158caa191410b821f19da08546ca4ce5a7f65042612c5f308892fc67589714965b0f844f9c3d70b661ddcbc24887815e3cdc4f947a799464e2232ac7a71a7a367c6258cc11b0655040da86548f4f5a643228d5b185a32dc68d8d4b036a574c32ac2512955179eb478c4c886b2114476935b086a51a2279d6b919ca562a215c42b09e51216215939f04aa2d12217c71716590d0e11f814b142107fe7ba8b76805719ac14e84791aee3b1401585150aae005c0ff813d069e129c025963b03ee171c93b41ff8cd6188c14e84791aee0a4c32f8ebb0056141c28a8543002e1bc41b0823702fe15ec253849d20aa02e4707402b802e150c2ab802b0ff60d0c3d387a503fe) (q (ReplayFast.packedGroup 6 0x2e0654987a495fb18f4a6249d5a82e0bac064496387860f0403e47af8f5e0bda382c7c90472070c4b14169853e05a2351c4632b21170617a802a8ad7330c06e894e886f09e4408826f0e090e2e4ea8b3c837b4a242a1903680fb01f45c0800315fa155c2a98bfd09a230120b4c297005d04d6152827905ad01f603e8c0502d201f421b40ad84ae1c541bb926080fb153c5fe807d0aa2302203ec541180254bc5fd407b86ee1fb438a86a301da09541f4816d0b825a44a1588a9115a229442288ed045624440ca944f015a15ac09a838b00f601f40de4169980e4cec17a8c0702d22fec6358c0900aa150c6004c6b85ea15540b44437980a0bd457e84d117fa10dc2ab8b80886f2ff417a92a1180a31bc21b8c6b180131be356866b17f627ac25c848719463d8c97d4c6b85ea2fec6028afd0aaa302461ac4272f0130ae6b1862f1a39305e00182f52bce3e3cb6c89b52d3237b2609c2bb13ed3046165973a97f338dc8344ba3a82e33f22ffc5ff004a124a157c679055d2e662508b939b4238ba557ce5313591a6e63c800305ea1a6c631421580060bd47c795e706d6085451d96f2842b000c17a8f8f06d65bc410a8cd693cf29f453784cf13cd2a5ea5891a695231f247854a67a9023392375c0c906a21baa511c03b04ed27ce5ab80cd18612726b0b887691b3321c58b84d51909235e032810c868708e41a148cb87ce0f8c663487f8a82111207ccd4b01f232da405d2df09491e56891920523911df629c85608ef731cc2648c788e33401c8e5846123b91bbe99183e08987232c6a341cf80be073c258c515074f146425341cf81c6017c068c00301a106de078815883271a1c15d40cb94ce40d202fc29f036e283c0db805f019616e477040cb80be06dc8ba805f036e4c8c0654167867645b2065c3d70eee0eac17782932dca0d8c00182f50196059c4da8169032630644ef929f0b02129c73b9785039e10841c083050ac24a3c6db4169874e2ff20b3c00307ae0eac9a882f502ce064c0b495e7176e34747a0934b2e6a58ba0b4c77700060bd494f85810b0a128cbc28da117e215844aa8d5d178a1b1c0a887952151059e0b38d7d269631aa0b3c4cf098631e4648929f26961c62065c0cb185a064c60240cb80065a141d58f9f0dde064c68d8003178e054417a8d63152e043c1f888a9115a211442a88d702ce12a426c956d15222364065816883274b1caaa869e82cf000c17a810f1f1e07440c9956d1d5a032c10f8167282a16042518c1708f632dc6a5880b09611bbe1eb83831f3e000c17a810f190a31dc5ce8ca5258e1fd46f681512aaa118c87b90a71f1640e22cbd6b31c69073e97e97852a9103f67cf80fd059a43ea0dbc05f05260bbc0db8c6f1ec6073c2278db3083233c419f8d7683a3000c17a90fe839f06dc02f81d118de3d8c1778363039e15d66d0880e839f000c17a8ae7271e2e8c0e78151180a0e9e2678c0683a3153c0db805f05de154455a8ef104d631bc7b196e500060e041a881d115ce36842f082eb09460e7c2e980c883a309ac63796e50006203c2a08da11a5a4e3c55781cfaaae2e5a0dbc05f18220f8207eca5b211a422c8288b931f65017e071805e80ef1ecc0e1948c80bf017c07e807706f61fe408e81252c6230ac55a407781fa03c402f8003052604740928381036e3cdc1a78a5d0b8e0384016821d03a2073c18383a700ee16aa1d3c4ff0b55087624d87ac83a30744377859d0a4906de001838101e226fc1b085b3139103f602f89f300be000c14982ef023a04941eb838120ba000c1c08dbb07ae1ddc99185610b66106497e849d1b4258fa04bc0b71979017e7b183e1191a09cc063836305ea036c070805f06f61d6c3a6829305de0474092937f18263cdc97580970ef600b4a0483a7046e07a42a880fd2e2e31ac5fc887f1cc503f67b180c70936398c96e8ca9186a06dc2ba405f81c2036c7b183e1191a09cc063836300060bd41c0920f067e0d3c1a88a5d05de047409281b1028e051493c805f0b2e20143be844f08ca07a407e8ddd20120c1c0e784ff0a4a16047318a2304391df600182f51db24a3c87f877c8b2f051c06d8f63018e2e64b8b8597039e0bd4731854f1951288e74b887f1445165e0a286ef03a2165c2924b9981b63d8c06382f5092e126c2328e63264a4b743e287c9060232540e78b9919533bdc43f8bf897334b9c0db8789173213146564c95828a1bbcb554c8d87c22ad221ecd1b078e30b207ec43d01f906de0db8e9698df098c6374c5198a235141e98c2298df4d441044c6b982a32146ca8bfc98cf340465a96db1a8d309626784c31ae5305e2518da10d3d3056642929f18e130462da8ee08d3f2a0c2318bf0843b15d434f821c981b30342318457202d30368f7845920412ffe5ff84631e112ffe8f9845920512fe668e8c2f1aba28146b54b99992a31cc5ff8a0519192e4e3638a64956330d42ad4a918fea38d23c0c34f0f0129de6dd81830f03051c057408381061e0207ec17d01f90ede5fc8c11076d266e3b68380932f000c17a8b988f0712bc3c180c890170ffc02d880a92ef1e5c4d287a492c7270c176473f8c76112a0afc15f1a791aee02c8fec8c83191439f46078c121b1c55894ba867b0bd440c82ef12cd099e30d92b284a709bc03a802c8397450c16291b8836f3afc23191da82bf) (ReplayFast.packedGroup 6 0x154c1c045a58b7600ba22dc5a70ac10a163b385a483d308e4118820a80c322fc404805b095601842194163a6aa47c4bbc8d7a805708ec025802b0316116c0b1402b93c608ec0fb81ed002e03740ac88a1009649dc28a820127720f7c0ae851b0a32141c0f4802f0056127464887ff0eba496c63986d283d308ec0fb81ed002e03740ac88a1009649dc28a820127720f7c28d85190a0e1274142847903d227fc639893b05ed31ce3e89255203107a611d81f703da005c06e815911420f7c100804b03d2369c90e817f2c664d243328f76850b146428a849d13c608ec0fb801701ba0564025927704024ee428d8507192a4a24a2992bd18e636843e882851a2a05fc7908f770cc6188a64ac51513c608ec0fb81ed002e03740ac88a104024ee41ef815d0ac24a3c94449e3847607dc0f6801701ba0564450804b24ee145410093b907be146428385510a9e4d149ec87c50f92495495e89e3103248aa4f1c9e30545324678c838093c7057400b89e3135d31ce00b823b046208fc059810902b23d2a637c17f06b1310e59f8dab079210a25dacb332b4213545da83751bc125fe22f8f008fb322cc45e88b52452209c4bf47a984061eb211dc5150a32031c719823b0a3614640638e330faa1f343d483eb02c21f6260ec2a102d2530a11dd493047608044fb48e991d23e325edd2a5234646743c491a0974f0bd47c795e7042a2f6a4ead23529c9270e74185b11a65105e1478416841339e44e18208897702ec4ea42eb89720bac25d4b1985be0a8a542d59b094129f611b823b15b929e662191128a7b14f406446bb8d7644424edcff9064a3f82256c0f107562a1453c8a7d095a276a062c1430189292e52582cd05964112525d1230592413a4c9c24d04a22e521f3c3e707c6316a4c4d1ab0d8e46a24b4c03b059a39bc70a493da35e1b248da481f80763e1a1aac26f1e6e0d54525802c8fd3261c97147cb983a5d1a3dac00305ea3e52081c6051302040a365cb1904950fd63b487e90b065e6c9b443bf9a4234646b78c18855b008c00982b1127508163da935483431874a7641378c5a183c01a80590c9a247c17b882524fd017e156910f0f96464c0d08feb08c6016402f9065022e32f4945405f8f96464c0d08feb026e061c02f90b7055a443c31684631922460c30782050c96248443794a30596465209bc7cb23260ab4887862d03423fac2318235104e2484a68919480bf1f2c8c982ad221e18b40d08feb08c6017c30783bf046a207c4139229124253f409b864a877f0ab488781a11fd601643e5919308c6183c19791790c5a262402f8187040a192cac8891905a248a417b941b067e0e043ff91950da60b14b1991368343017c3e591930342117422b918b231a012419081a5035a3252190c06b08d2027a0d0c32120ca017c14e81a086431f2c8c982ad221e18b430782050c9624844378e1523290c0e239809e840b1f2c8c986c72329017e18187cb2326017c8c68457055a443c0318003021e183c76a811f0246049c832829d22f248241978321216e1b2402386e701d64e648c7820524ca44dc4c980c30e010c0e3e5919300be463422b82ad221e018c087862d0c1e3fac01a808514ca0c0c40f88270d9648a4490941b29aa05c41b483f480bf0efc02f918a877f043c156910f0f96464c22e83bf1d2a3faa1dfc7cb23260ab4887862d08ba000c307812320ca387445a880d053a4b6c8bc837506d211b443d8ba680bf000c3e5919300be118c7f5844f021e0ab4091829d05de41948bc83bf174a21ee72b835a877f1f2c8c9860f077e3684932913680bf000c156851900be11a414e91791c0a25a479e405fa16e3b54197805f22f1136e78b84da9057045c74d47cb855a443c1508feb00b21f2c76a882b2316186c22f94eb0eca045c0c39065191a0a7c904482b8a321f2e85b832f053e45e236ec2d11b4106860228ed522f248241979577216e559c0a780b303410ab6156829723250ab63e582df226e0b4430782951fd60a4c8bc82ef050e1b748328c730586288c432886710f2203415685df08c619343988c6e8dbb1f2c149917905be44dc19790b70dba0b0441591828dbb0a547f5829322f20cbc85b82790dba4822415ced51922080422dc1a31279002e30794a308b6002a3e5c7cb20ca32f414a8feb0f96419443d82972326528c43688bb2ba220aa43dc7cb20ca0a5443d482ba31a0a5c8c9860f0f6a4d542278465105532f616691949953034493547cb8f960a4c9044ca38e463e6a3e5ced51946000c65482010096053c55387ca99530a4c64acc9522f1328e14991791922325619790b699233b54646c20101a2559a49ec00323fd1b7602582010756528c4328879117e323407392f7017244dc8c79497295e24f436e92ca991b080476a80d098e702a4053918f117244da637c117147921ee08b8fea905738748c54807823e201a324ce150d9a219c2ef8648877f012403585450ab23e1404f429b814e21ec415892725ae03541df829a8d370bd434d40c181823722190c62d1192202440e891905060da4218431f86420c7c8644c0b98162b4a0aac15529d131ae89e82c5236130263bb95bc980f4b241084c0585160bb2600c28905ed26be4d7838097fb440416291268ee30bdc17282a2841f1e945c087730ee200620dbc20f038206da5fdc65d0701))) (q (ReplayFast.packedGroup 6 0x2a6428b850307560bdc6f289eb0fc60784a16823507e622a445688ed1286242498e930d22e210bc22a82c5162d10bea1686250bea45c422a82c51642278c217957c88ab44fc8a085e3229107860f08ad515a507869ae845509a2078222acc771b6a0d9e8b88283858a452211acb152296072a0f0c25d023620c448388ab0ba222c48824157858a429a08cc33b23d503f635a8877046203f4401934082230f847a940fd8d6a0c0491e82f680c316d454c405d8d6a17cc6d089c880730984676400b88da54c42a59288800b001400584a1000a438402e806110f200e2030c367007343ec07e90f91f8e00e416282cb215643646778b1900c103f687d800521c232fc07e84131166202400590eb022211ac08c90e68223399c00290e1197e43ec01c823d207a0b1485580b722c20b2c86c85a10d3a017414f88192192340473c40fd800a010c8704039800a438465f96f4801700148708cbf001643e414f96f5219243ec16286308017002c07e80391f8d03f600290e100ba11b443c400ba1ce002c7e390fb000a438465f96f5058a33c4855823511724272005c00521c2017400540d580b200dc30993d508c218b44598df129d61d946d292290d8a0954b2894e48153115465e952680c3523468090c8807343ec00290e101fa1184b7a82c5117242aa005c36710f10016005847100160a847e38005092e40f408b849521ea43ec01c8e6700c2439c61484b30d3a122c51582cd24ca034c85581e1282e4362002c00b007201848738c2909520a847e390eb000a40f401881170151001601c90eb0016187c3ac874b00c2439c61484a90c6e044424d90fb21ea140c2a290ef290248ec2b2954f0036007c4d488d511a21b54437881509da001487d8e67145609dc7a982c5174642aa030c00b05423f1c02d845901aa43ac03084ab207a126c87d90f50a0643bcaa788cd118204663648b2281ab002c1508fc7092e40f408b90fb08b2016c08c40398222432406a800b05423f1c30f805d0cde58a431b863921ce427402d845921f600e424b903d022e0466bd3882110ce385201cd0e721d612e436484ab119200e46a74111853e002a06ac00b053e017400582a112f6000c30f85530ab223e494440a99ed643ea005c0a9207a126c87a811121d643e406a90fb0d8e002c7e3804900ba399c20f850321de159408c8a9b1aba3bac2bb806b00d21f3c3e281568233044487580a9207a126c87a90ef0aca03540058fc7009243e422b90e700d604642bc8eeb0aee08e4b2a87d12441046687c845721ce02a481e90fb0d8e002c7e3804900ba048c1908b710aa613446ce41118152125c81e40d580160d9c7e340a9a1f602a4875803b21f2183c16692592a2102a687d80a9092a43d2054d0f90d8e002c7e382cd0076012470a884b0d9a2194436886921ce19e433a86732452239441688e1124e01ac23490ab0d3209c40618787005a04ac2f285df0a0643bc50e84eb09da12a429385870b0615a426e935501aa044408c909d00123d5c141400b801643ea030c0a90062045c030957e801743e4304800b207a00c402e8463022e1b1c54790e708ca33921ffc4631245002e87c800b0d8e43ea005d0f9001633bc864807921f60b1416590ab21b22c64680948c801743e402e800b08c6321a005c00b08ca439a005c00b21f1017687d805d1f8e14ec870816921f211841ff823d20790ffe29d805d02d243e47e380fd0526432417883ff215652347a98d01862e0e4c02f453b8a7640f41ff90ab21f61af41788da1140643aa29dd0fb05ea0ffc855804d092e43ac33b80b722c201747e386bd12020b2c86c838f2aee0bc415d948d0be60e4c29d90f91d761b4c07e920305263d0c148453ba1f60bd41ff90ab009a125c875867700ba3f1c35e890105964364178948d072602dc07382bb0bf6505c00b8e67053e0a5c33484e521923a142e7835917490ffe87d867900ba3f1c35e853a80bb0bd41ff805d21c10ffe35e8cbf07fd33f616694b087ff0a841ff90f899e333bc14f90f899df0a4c07e4879997e0a8487c8879024640f487d8ce58d8e0b346434cbf88be11747e382a121f1248e30786c7248e1b3243cc2a121f20174870845d21f61b1c1ffceb71245017615090f90c1e21e487383ff0c56115c65f903d092e43ec8758677297612ac02e8918997f0a8487c90e7109643ea491c295213921e643c903d00920c84035801706ce399c4918a63130e32fc2a392d31a7132fe15090f925be43ec85586c7243d248e81e892300920c841b384a3096a54c487d854b059a0e22491c2a121f2125487d90eb0d8e280a43cc049064201ac00b8367054243e47338497093643ec87581a9033a171c07389d90aa6298c106887921560b14a5f8389124612a445f94ae90f301ac1709313291a17cc1c98df725610d9e1b3847321c10d9e1b390fa8c633d4c18b90ab12c2017a1b3c44f053a0a5484e823508da439a157c92310f20aba11ad0c90086186c20a88b324525bd4318823d058a3d4c18b833f207a42ac6f1805e81fb118c84e80590c8601e411a903d022e03f4945423588c64274316860f00b2399c87d86c729a21a8c48c891f12420b44914882510de0a0c11a94a3067e061c1b382c5219242ac1c096330d4e2b5a65ec875192b22ec4a24c91862e017a591c2972139278e2688b228ebb) (q (ReplayFast.packedGroup 6 0x3eec2bf8a8b11a212a484a979f1566433210bc2f501fa435c3638c87058e085c25040fd81fa432a3e6c8d92b8e2c7a07ec45f01fa1ee61508fba8f171cdc85c46db852e425236cc5432621073e01e81ce8d330dc4638464d809e1b6a1f7c3ef05920b348ef43efa11a0b2c83d41af811a06ba1f6c07f108e20cc829941887d70ddcb66438d8d5a1a647514245809e012c253424181365b9211dc89f090e5462119c2371e1d04de0468093130d00f6120803d0a32145c09b83eb04660f640b08f151c820ccc76d4233807a145c3ea87cd0f4904de09b8517007904de1f583ef026e08cc7cc82cd058a38b4a468eb4846708cc14e8df484673e641198f932946219c40688110c5a534209bc23b046604dc14e8de9006a3e34474838d048a09da1c6c23307d60fbc16682c51c425234754424590d2249c11d8233048249f47bf4137853a04dc12286d8826f118c09b4349979e3ab209bc23b006a204402c862d07da0cec1928337026e1cc41c081870006021ca6188270d7a2aaa09bc81100b218b49c6803506c61e2c1f583ef13aa193409b891f0d7a20945329591010e09540b5819110822114448889911520d241f887b9071a33d236cc33b1b8108ee119860f294d08ce11d82a1254e08cc120c511007908cea6182330f9a176412282a1047609041f583ef0d7a128ca5a829f0cd25dac4e48ef31b9e38bc9208e90848b146401e423b920e00f412287df0f16125c43b86d9047609041f5823307de0a7cbb58a15291a0e244e48e91058a3bca4e4c78b07da3c92483c03d048a1f7c24b887705421b6411d8f07053e000c17a878b07da08544da8f8f02a238f247cca4517522f5a3c5c41900791d7e59a96b916fd094612896c31d0d1b6601e87cd0466529217fc08d012600b217ec06b04450a6e52c82ff000d00f647c878b007a37a414d8e5b1d8e0a7476783171dd90a6e01e88f906763e4c78d83231d9d00f601e829d05361e2c17e8cfd1bdd0a6e01e878b1bf608ec14e8dbc807b00f436c803d05fa33f4779403d902218b417e803d00060a6c6fd823b1dce0cc4716460d8c1a4f7a01ec8f907da2e943af803d07d61c1c1ec488b899e3cf23c5c78b1c663b9c6fd823b1c5a0c94703478b85fa20ac40846d99bf608ec704429ba9861af4534403d807a0a6c1668906853737ec11d8e0d0596389a01ec811053618b417e83fd007a38cc7738dfb0086544411d886510d238b47068e071c4e249c3c586d9298e39cc70c403d85fa00f414d951110da22ec306888a853723e417e83eb07de3c347c688e90c26010c165827710d2249c6e18f931dce031c14d8f731d51271602c810f2715241e1648f1091f30a8447c92a7183923e6063823b1bf5238616582c1215120c6418971291ab10649444209884a0822468c4611be1233646681df03ba41da466ce2b23a9230620c85c088875c64231844290f34b7c6d088f718b1212e22f894490630b2c6d846bb9fda1aec66f91a290430dec78f8ad68fd3256c3d5410381e21fa2012c025020512ee12284ba902b08e453e443b87d636fa00fc01f0875121604d8f84815708e405544038476100a0c9c19326d90c86024832082ab05cc0aa4169854205a2215c4850b9a10aa3eec09b1e0d194604d86508fb7012c07387bb83ee08ec3ee4787847632a23b2c25f0b9a5a14001930a830b09040c2474f8006282a2e1c6090b851b1694e915083ab184c0ea443b802210ea34cc637247514ae078852a8d0b1ed481d46758d5a1984369463d84624e1450846318a52047c00792210fa2488a2fad6f520d117961da93688ad31ddc2db83d511fd14fe9548b5084a30934127825115d514ee66d8b3309a65682293c527235e11647fa452788ae118c7f844f38a320a7c7a944c3aca657ca234c1cf0545076e9bd936520da076c86142f38fb627442b04195ab42133c565400f853a003a0c7ccd109410606aef902e801f003c2a28181001e026c001818f0c7a0bcc09184a6831f026c17a96d900063e3c03c95e72d32085412b83f9115221140ca816b09e6130a0c0c1270246003c17a809b00063e3c03c852702ca060427695e708d2095c4da85b51dde2d841d5814d031d149e001809b001e149c02480790a76595403585190a8a289c60b453b8a8a5832279ca3b09e5149e04d800f0e5a085404d82f5001e1c84b6c872d0e1e01e400182f51f1e579c12b9699174e0cec93044ab895614fa261d6f319ad003e007809b09d9003e04d82f5001e000c7c780792bce095c9ad884511524a7403c82f50136000c7c7800f2bce095c9ad8845115226cc03c82f50136000c7c7800f2bce130c12b935b108a22a442088eb02da3604bc3956e8987026c00182f52bce01e47c78257001e4d6c42288a913664a746b1400f801e130a276c00305ea1a1226ec3712bcd003e612800e895727146c484cf1b0911a612b83c32e621eea181c049060511561308a2088873f0c22e8fbc887f1b1c480442f978e2bb426a8bc8846b19dca7a874f117e134c93341e183c21fbc3f88d1a83c335943fb8d1e82b7346c26a8d1c81fb432c22e90d480bb017435a84b908860c0496c880f0ab25ada02ec29d247a017407e80790d6a21dc082823f01d212e421f84430c6e18fc211830125b218942fc85f50be617a48f0880f018e5adca0e8045005a056c2da81c9093a) (ReplayFast.packedGroup 6 0x1f6253ec067281d29de58a8b1d16262c6c74c93808f5308043d44a6d963a000c5ce4a6587120bd46be45938792181a05ac61d0b261812059c0b3016a24aa531c06700ca1eea060c0bd01811da63b48cf694c31a1c34d4887884a21aa038c071051a221a52ed6f51fdd291632f92849483514c17b4a3f8006005c049808d0411093e12788c494771b1c2e14849802e0bdc4c0884894570b9c17b4a27a5be128a50ece3903b7076c03e49758a2e25d24e4c9c90f59285616689dc941743dc166903893c74a1c7b849d58d6e0bda2d4c5a913d526ae4d5800513a30c8c02f49ab864a26aa4e4d2950f4925d63fe85ad0f4a1ddc3d685b107ad1ade35b8c04926b0544006492f8d5a25d2410c05d29323a8a01ec03d104111a601e84688a7b00f429e46cb807a1b2a495c03d1b91031601e80c486ab00f41aa491f807a4b0a483c03d1919030601e80c0849700f41254807807a201a47ec03d1745034601e80d08dd700f4375473f807a1cfa3c0c03d0f0123a601e905c91cb00f453b414b807a052a0a3c03d028d1e0e01e878291a700f497548c9807a4afa443c03d110d228601e937e826300f409841f3807a07ca44fc03d23a521ae01e915890bf00f479b4859807a3e02423c03d20391a0601e8680904f00f46ef481d807a2b7240cc03d14d9175601e85d4902300f46bf45c5807a17123efc03d1bb51f5601e8a868f7300f4531478b807a2b6a3a7c03d18a51d1601e8b5a8e0300f456b46fd807a2282373c03d14b91b8e01e87448db700f43734001807a000231dc03d0c751b5601e87008d4300f4350469d807a1b8a34dc03d0d39185e01e86168bc300f42f0468d807a33a22e4c03d0b91171e01e85c68b2700f42c9450f807a143a272c03d09c912be01e84ae828700f40a143df807a0f7a14cc03d053109ee01e827a849300f41244247807a091a075c03d01d5032601e80c8815f00f40574649836a217a314c03d05ea005c942827b24a5181e3038a9f24bd181e92f84d11f0517e6232849c8b1f2e843228b9e8aff0c5c19790b28af30cbc86e450b86620012275cc87019a30ba26fc2571a21120e082815888ff1f3c67d4451adea47221fec60f0b1d0bae1bb96a0841300f41308a60832708e42bc40fd82da1fdcb134087889617e40164081a0aa4b3a02bd4531b420baa006c3fd21aa0a5c04490cb001a125c84a83fd21aa022486582a11f76016401a90cf00ae113c23390cd0d92232440e882701fa021a02bd0cf07fa435404490cb001a013402b90d70936434c04082c5214202dc92591611d562a6443b820927360bc40c98b5d1d1a114428583470f120012104d2891426099440c82088103022486583fd21aa003424d90d321ae0a847dd80350c2a09dc434892709be4922006c3fd21aa40d43dc90d71c2a21b441690d7126a4284166927b0012185401d9259219e045c00694d710d2249c435892f104a2194472808921960ff486a861f12ca020422c824d219a18dc97c86d50a22145c28190d3000a434437e88d309d61fb419894de87fb11fc86983fd1f7600d486b86150112432c02b86c708c60ffc81a804d0afe528c16290a1092e492c86781d30cee181c48c891f123a22fc41288fd124e1a543c480050a164344746954f0906002449580848c0f0ff47dd857f2946435c1ff9035058a428405b91610112432c23f8497009a015c9258a9910ee118c3638615297611d4866909508325e7a2bfc3fd21ae3eec23f90d30d8e185404490cb10d2219c493880d29a2177c34a84df8f120b1a1ffc3ff274a385223fd0d70d8e0224865847f21ad0ff604490cb21ae1b1c1fe847f892a126c8678a0320690ff686b80892196434c23f9035092e433c33b83fd000a1e2402b8607219a0c840d68f5288ff435c36386150112432c01d82cd04ee21a449388d3058d0ff6044851721950b1e28b8004811302247dd8295058e425486b83fd01aa43521fec0890f710b1e0448fbb08ba0a8486a40d58d8e3ada044c08921aa4f5445a880d08c2435c16382c5214208f481a803700ae035484a82df11ea0bdc35e85c30c9e1e1439886fb1c46001206ad3d5116a203445984610c260ff475b862d01aa10c4346847e858f02248cc90d4811310340b48088842f0b147a84089a1ae117c01b8413117a209c45992292dea08f416290352142022423590cd29ba03f614f82972172216484a4089853e3d4c30e8755052e19bc40c90950c4a259c02c950080af435c30a80fd01363eec01a844f021e085c8659483116a203446d82c721aa1b1c32794d1271602242e184df0fca0dd437d862900ae2902163c10f01fa026c7dd844f042e0b1c865421781fa11c404d8fbb021e435c86a86c71d42119486640fda1ae085c07e8123059a40d207ec21701fa15fc30f90d705de0b3416290352142126c3a78545067915fe7dd800305ea043c86b90d508c61b1c5e4857f1a3a0dc485c457fa1ae18241498e9f2129085e07e90d7042e3eec2bf86c721aa187c14b9095021e435c32490cd08b25be2324c2f5053e18dc33787551ea515fe17a8c8708b2118c86690d5053e0a5c31b861f21721a6cac38a3e842f03f486b82a10246435481a86090d8e145c14e80050f16192207ed0d72196184c07e821705423eec08782971e7e4252163ce950db5085e865810f21ae435436382170246)))) (q (q (ReplayFast.packedGroup 6 0x9418986ed250a0bdc13180fb0dc635e2120c363174a3e4401485b90cae198412082950cd20d7477085b9048a297a334c363174a19841318f912c6a08dc4c8424184c60f542dc835f13960d6c11f824116c2011c012886b0bda11a2330c363174a195c2dc82f7266a558c3e989ca8caf3e4401485b90072195c1af89cb16c2011c1514657807258d42dc828f0cae08dc11789908caf1fecb1a835d004a578c52940298b7203c49db921704223e441af81590b720704a339335002e1fec3d59751276e1dcc0149253051e0d6a146c28d18dd06de13193b901e23c740db8210844306cc15382208a130a740e744338a261702126c24d06ea57ea1a5cefd007227aa031c34b26ea18b423a8063246e10ca27dc6c31221130e6fb85248977284c689447f950e41c43a243ed94c200621d4c5d5041d0e8634c8b96871b403c22643478f9e1c8439f42b99f620b2c7d342a989a23c9a142d47714fa503c03287da82d30bd400b8db6807300e40b441ff806a5c4205ac6ad090e14242998ea28073144405a829f0a320a84334866b05ea005c28181ff15fa00e428b83a1022100e617a8017273600e42b041ff85e21b44367829f0a320a8433086690cae0bd400b81ff05524bd428b83a1050a00e601c92730b9d0aa60ff82f10da21b3c14f85190cc219a4335865705ea005c2b08517273617641d0822d050b0a1415483dd1ea50aa617a801708fe2b82142c82707c2181415482b883ff151c2a082f5002e195c33586610d9e1b4405a82f1053e19a4321851707420bd4792838903fe125c5c941ff85ea0d1c21583890c0e0ad445683c90a2e3c945ed8017157a031c1ec8dd10e1e562ca1883ec816b0bc436886cf052e0a7c28c82a10cc219a4335865705ea005c32185110a0602d428b804d092e39a41d080e7148e0e342808ea327360ea4030876b02fa572429b83ab09764ac46e882f903fe29dc26184d1050a2e7463b8edf18c1130e4fd8b97191231740f084c2850b01fc2688b9c83ff005c523842b002e3c940e5888d09f6452c3af81ff2d9a5ae43c48b2f050a2cc227dc4fb220a07841fc88a511325b8c51e8a5126e528f6662929919a913ee03f84d109f62eecb5c8bac816b144417886d10d9e0a7c28c86610cae0bd400b84a30912368430280b5095e0e847a982f5002e0f6423f941e8b1b28f49c3929683ff160400b81ff16ee2c2c2c18b730b1a4952526cf63145734540b049bf845a20a24d4d477008a5adcabb890b0531269e9b786048a170cbc285496d93b21a72038c06d00e113ee5f78bf7210e160c27d8be891ab38e47388849816e50723f4c151078600321abc7811f39040e383800307020d3c33a8357023a049428b829f053a040a375cec11cd5040e001834f0dca21ac212885f2c76043c01280e10b66040c02986eb00fa2a7cb8e89652dea3fec80681df1f791baeb8e88311dd253ac74b437d830235f21abc125023a051c37340258dca56143d1879f0f3600941ab8003264a0df42e481830dce19d628b93c68b933b442b0437d86ae0094372958504e60df44df86e686fb1e8c1be8471094d0df63d1835701363a9c23284a6804b00943d1932a804b1b94aa195850dce00921abc517004a1e8c2534227971e0dcc5c140258dca0b9c0c583110f3e1e6c12182f7044e4cd41ab941d0e1600921abc37d0dca0b9c0c5831104864cd41c982f723e21e7c3cd82270f4609cc379870b0e0e494c4d380250d662a1c46493e7046225ec38785d904a20d5c2d2d45506e62cfa1abd45524c22cfa121c37d0f3e09cc1ab8a8704861aac92944e5949a2c021abc2e70f361e7c1be81d703163aec3728311072609cc30e86cf09ca23241ab8dc7092e16921bec6e505ce062c18942e78dca1bcc2d8870700520f54189830f004600740bd82e70b92211c24b837d150e1c3c1ab86752f1a4a242d88557085616c420e8b3f06e6498233ac1691d75172601483d505ce4b7c372831300460c3ca0087a31d161e7c3cd8c070462172454386eb06ae0bb417b896d054227aa2e4c6e504e6129c80c862113510b9e01486e507aa0c4c187801d00461e7c3cd82e706a21bac47e837d0b921c2c42445c98dca09cc799437d85d21fa499942e78dca00a41ea830f062605ec00e80230f3e0df442385c9150e0d7c46a82e7266619d408645c980520f54372831300460c3c0bd837d108e1154139870b1b8d115617082b686fb00a437283d506260054187817b003a008ca0087a30f3e1e6c383827308aa129431088d506fa0d5c6e392c1056e0bc42e482a292db145c01748d58dca09cc543835f12da28aa014c70b00511fa6356810c805323543fd85b718123a242db88d50ff63024a008eab0dca09cc9db87e912da00a498248d58b6e2a3c17b8a91092e48f42d888d49557356c2f28d029523127417b80e501ba2a4438385b10dca09cc55593bb05c24be45398ab30a0a27fa559d4530df210e42b04aab8dca500496f830f1532341a54fc443066a5c5a547c51b0421290617a801712d926064948a4081ff0b4407f8980951708e48f387a3041521769798eab153228fa090c12110b908ae090822a92bb04844ae4911824224421f6cd6516ee0fb45f74a878f3e1e6c06448d984c2082c5b08239147e4bd2290c7770a41083e3fc820e8f9b1f3446c84d109a632923ecc0590c5a) (q (ReplayFast.packedGroup 6 0x26aa0e4c79716ad06e600b9289090e0afc0e485e9083e127c21087d1244615dc0eb81b88843121c9109767047224ca0e4c487039216fc96884210939087e278869483cb21dc3e89356832324144818845109e064410f81e495673bf44f54a91a556341a547c517039d2a2e05b967485730ae416682c92009008e01180b712750d2e17a801706952a261b8837317ed29f601883352341022619783290111298e022884917d6298c0f64a779a3a134469d4a61ab3e0dc41b98bf294ab1f1c9a24a5184ca4b82368c3f726721b42225cb8f06e2308a0ccc19914f9017608484b500ba112a523c9c907c128f61f088ce947318843728a40946f359c3178d20944f144c4fe4221910a2264110424f8fce093a510c72313951abe35786ad2c09285656588f909925682008c01b0022242c09195770531282623080370c26530443a434189a20d041b884cf142527760808f9101220a5461e89cb09164b4a1a0c44f068201f426785cd14260f1494f858313ba2822509cc7905ea2c52504cc9f05ea2c6a4eec3450c622c7c1dd838880a30394028468796421344653417b8d0e05ea21bc15117350d1e3fc9355068e10dcbd149918eb20c743a58e4892cb1fc43f68c7892a309942d7820c92471bcc0e7491d8bda4c62489c00d065e4d92467c5190a2e0a747a947b3801e4a220f6c0f125ee02dc0f681f714be00b43d982e101d5222e2449152911351048ee48738a320032435c00d065e5b0242dd133107b0b2c8a64837801a0b2c87b482f8596437a415c1c912251dce31b8772904f484c9ea44178c6e105a090c12111120b6a405c52300191f7e0bb95428fbb000c17b42ad80460ab418947d38cda328a3cbd4491ad10cb63b28407183d0cae196832b000915762ae92888eff37ac41e477388d6561a0f7c1ef03f202ba3afc5f30bd6105a390c4d517391c6e5b092f08a1f1a6c28784168ddb1fe43cb46e394aa0842368c7f10fd636ba161ca1513ba0b0c85446cf97e635a403f8b7a8d330cec8394695a6a215ea2ecc7c50bb1036606c894f108d19fe09181ce8cfb0c3472e83108cdf11cc059466ba18e0cec8e04337866a0cdc00245c384c62882259ce15274a248a23ec2cd0ca111661988c9088a731447a64417807219ba200d0a5058a43ca1c7c03905ed0c763bf869a858f2eac5d8871b17c1091e439885a82f70e7c15e40f788a637c2053d2832a2100c605390bb006240cc07b8497217d03de05390bb146e029c85d82c7048e430c2b284e108f6029c85d817b0c3e1bcc23890c70f120c741c78a47007219bc107855101ed0e3e07880171eb628041508ee316590c760189033014e42ec3128416848f029c28890ba82f7029c85d8247218e029c85d80312066125c85f86770936430c86293950d8e3ee4151843f1202427c1658b19291a42e41c9817b2976081485e417b88c618243638919123a202423e8e0309525e7c85e4031814e42ec0188fb902f6091e14a8401212505ee2e18031814e42ec0bd90c50c3e431c01890bf0c2a0b3401c86511262113c22c909f217a18dc97c81a10cde30a43ac84b3095e26aa018d0c70062547a0bdc3ff218d029e123831d014e40cc206817b071d091e0539033081a431c0bd90c5059642e412385c385423ee218ecfb908be5bd2053c66b1f720c7484f80a70c360b0c41b431d8cd63ee408b845f0b8643142068e952906091c84988bd217218e441782c9063a0cdc50490ad000a2a2485f466b871e170e86385c307fe3ee22e1c40d052a42ec06a909282f7431c85d845d0d8e182432180d52906424c45e88b710de249c10b909f052a3ee42e1817a88fb19dc46e88cf124e135c23e85830d291006862862d218e1b1c28185172182001420b903300760b3451a84011472430a20bc49b092e430c2f190be81ab117406a44138006005c2f485f3082d0e3e15090c4834300e40d04247848e42ec01b8413071e431a334c3931355104e22f90ba871f42ec209823d117a40cc437817a848f0a5c84990bb048e20ac8194247a176010c863838f058a427c2e18669048d170e22f8613109622d440680790086431415186c711ea170c32785eb0bf619f2123d0c72176010c1c782c5213e02dc8b0861d048e2a1c31a86e11fbd091e2d0824700724c643ef8b110bd919a685d8613040e212c45e886f02f61e8c1f0417ba17652dc162817b213d0e3ea5b886d1176117c209417b9ea626ac00ac3931cf202dc6f185fb08aa0c4cac2886b002a05ec373838e887f19fc162843e8cc3142c927465788d60682328c1170c2a288c4b2886d001248ca1adc01b2a4909161ba8d28848325444458bae805316e401487070ff20d8c5c08797054209040718e75048a17fc2514245805216e43838363041d090600b820e80530d8c5d285b90052039406e80e3002e253c12087c70fae4edc97e802506b20a5c36993348483039406e80e30b72272c7a18297266a0b9c52241c19252003a014c3630b722e9401483d503821f5c97e802504820a1c1ac823f16c2148c4058d0684832e940e085b925fa16c4396824105ee098c2b087dd279a2a2a120c0391d7507061b18ba50b7258d41a58363174a07042dc802907aa0bdc99a835b004a39dc513936a838309041b18ba50052070411781830b6219442b041c18382008c0098f912c6a0f542dc835d2ac6) (ReplayFast.packedGroup 6 0xa160d282848d7f18cc798844f066a0cbc55d9701035a26a208ac223034a045231ed0db08ae4372319cf31089e0bd414e863d0f663cc414e85510c6518f649487d71e62048cb808003089e015c55789dd094e289c4fd46339e62048c82b800305ea5c040ca8003089e15845f28f308bcb2cccad084cd11f115a62b484d109a62fb22b4caf7099e2bd22afc0650a5f0b3463e4491a582503c48f891480cb019428c849080cb157c032852f0ad2088c2484569854247f40878569211a47b4133845d24ca5bd48b783ef024e047c14e91c10a16116436d839300520f622b4c0650a5e11bc2afc1a5035a293a032c0650923001414e832f238101960328067034a14648f6855f092252c22afc06500ce006c09187da8a5f0a748e0852f065e0012297c47301362b52248c36707dd0ee630a971e87670de41bd856086df000c17a8bbd02a230821b3c1ef022907160e292fd276e17dc1d586f300061f5c38785610a6e24a400182f51f1e5b64af382571d1d07160e285130f9e000c5d2872d0bee17221a2cd6906ee34721a0c2f50006381453084cf25190c6e0018ba4838b16cc97e40ab98f20d9c65281c50fde0d045cf825901563264a9783772f02321c4548419128610d43219792838b32ac63c8367194a0d045cf81c506e218ba0e2c34507560dbc63c83670b020ee464f81c528ce124465683b318da0c6c9fd44918ff21c1c98443b986de0d9c6528c790fee02ac64c8341173e05b42c18cad005215541a487cd029a58e21a2c36f06ce329463c87f707c602ac64c8341173e09640b692fb07ee16044568345193e160c6568569005231b41a4937d0376053403c822b1dc6044c58f434586ce0dbc1a286310aaa1f321b7c367194a31e43fb80ab19320d045cf816d2c4e01f21b3c36706822e7c0558c9918f254bc2a88caa86d3168c99f43418aa60d02040c0811ee10d0600185570f9902ae0558547173d02ae2a1836918f20d0404d80ab068a14a21a0c541194a15146559781115221140558c87068201e461e8e4518c50da66438b1f0a82134465243419cea0602094c36f257102ae2a08ca500fa02ac6569695068232ac2aa8c8681571504652807d02a2061c63c837112c618bc2c08585193e1dd44aa84f107ae15eca89800d045a08e405584870db604a421443678a9e321a18dd34708510c2ea9b805f93560cc402f402380460c6a17dcbf31c762e820bcd35911e64d3a0b9c59b284905c63aa81a1201e18d43198a8682ab02dc47e40618aa6055404e8d1b00062d140b980610542134c77d8a7680c305cc2af85531b6a31dc0b88003002e28bc0aa8045011a276404e87b9035a02cc016815d04c2154c030940b139a0c14185849106cd05ce0b882f90aa605540468a2f008a157c69e82610006005c37982e70dca5a943ef85c7005a502c1828ccb0922151c38b873d2ee634ba0b8c155053a157c2a981711b6a057402f8155013a0234517815d008a000c0ce80b30a0a4ac20b8c55318ee055404e8d1b145e157c69e815d285e0a74150829519f24bfc665849105f63f4c3228d3b170e0bc4162948d226105562a98c77145e055415285530abe34f4130815d265a332c38b80c706d212440b8829f02e650bc67c92df291a0bec1da960b05e234cc69d96990bca1f0ca26889d0d7e250c859833b0e7505ce0a58de3265105c62a9855f04c20574996815506d2124469e8ccb0e2e4bc40b981791a5e05c4a17969b057d05c667c83b502e10da62a985471a5e34fc5178155016e157c69e826102ba4cb46658717018e0da4abe8d3f079e34f437d8369054a24fc4a0889111024ff416783230d22001469d8e232a4905562a3855307724eec69f815d11a225ec130932d04720d8c2af8d3d19961c5cabe893f112225244778003002e34bc9fe873905f213840aa863d0aae181a1dcc55318ee154c0ae88d112f6157c69e8261265a332c67c83b91a7e0d8c38b83b502e2151c697417199f205c4b418897112623bc44d852f280e13844e148d18aa609840ae932d199628bc001801701ba03949398c7714e6211c4688cf9076a285a295c52b040e294a4b6c01712d9157e0018553168a157c68d8adb0abe154c00187ff0072496c30346538e0e4a143298a4495b7134c69d4a2f8aa62b7456d83d519f228bc6998b1106c60eac1bc8ccb0a8e501c697889d112a5a0a56dc55316222b6c1bc8cca95b7154c69f8adb162633e256dc55307722b6a589c1c32b7123660ae88d8962305742da88d895bb0574b1b4adb8ab234f256bc51707dd2b5628a802b094d2b2e316923f0c1919fe015851b0cfd28ae27c8380926727f44714903a38e44747fd883b8c5a20ea468c42511a521de3c48bfe909f2d646b384d51ad51a062fd8e250d01205622e8df08fa7368484247d18a2e401a3cbc3ab14551bb616596fc86570dbc7bc421786f61f4a0b4c6ad02d106be30a821682eb05d40d7431f806e2342011c32b063d004e00980228d5f1c1c37644558176115232bc025180518de31b865683ff010c0ff42eb84ae0baa34ac22d1029052e11c814a828f08e40a3401f803a007a055c04b015519a64ba96d08bd30bd4357441386f2104a2dfcf351cfd061611781848aef11b469c44219f2e2cb218cc4592485002e001800a829708b40a54147845a051a15fc6691ea5017e002805f0632))) (q (ReplayFast.packedGroup 6 0xa542e781b7090e442c4998c188a970bd44868b3c816b381456983632b92060c01c82f50a9607844868d1b121e1ab432f89eb052a173c60c871b221602d4499d3d11a311c6e17a871a921b381400187b3121a0dcc0e4490d9c0a2b4c1b180391d764d8414a8e0515a605dc1b185cf0cbe000c3d98f2f06e63594a198c3113e61ab432491851abd21ae01c97aa8f67154c702476b979213345e1471b955a31c236cd25b121d1b5e0ae871a81df03b40778cb28ad315a430c402f88da119401785938db25e7a0e3d2c1038e1ee220bc46d019214dc20b45698b260e22261ce112819120e2a08d5880a316d417a80170ed6120c0b48159097e1be42618050885f15a421746198dae4a8a2c4c86b06520cd401844e58a32017a26ec6330aa2139426e858905ea3d6c95185b31565162694484ab0ff21c1c2d9849d094e036c4bb44e58aa218cc27287b310fa4a2429489b489cb154431982f509ca16d425385b51eb61ffc06e873b093a238cabd8ef529ce290226ec5510ab218cc2c487570a3613747ad873a89bb3e3c0a884dd006116262a285510ab2162430c96630d7a1f9caf395f925de355230cc6bd09ba598a2c4c5510b120d8c4998d631ec2243445793591a3916262ac85510a8a18644b28589185615444b5c2f50c0d25962a88d1a8c33074c3f595f9178e35540b6857106910ee630c83b89293346c5a98d652d8e35524a0c1b304551a063408bba927f10840cd49299ec6070c0b0491d856223f248ad5c91946158247cc2a5059d23ce8e18c848d971b2c47e48ef810a073a470c00305ea2f1c68d8cb71ac6352c9de89b291bb353c4fc8d1691a31fd44b28c7a9193099c042971c90f3057401448238246298a1ddc3bb25f1115609e9555072607e422a878106191dee25a80568eab1664474473d810a3a9a37fc943139d06de06381171505064e1bb81870e62359c31781b70b02064c2ad466f8cde5072359c37317ad1a060a88c1e8bc3260c2f04639859a18de5c3832f062e42d231ac039054501c60f68a6300e20a8a30ec46b00ad04c6171813088971a243594227844e0dd422545d983de01cc0ac44e7842228721f5c0ab09921dec7958996871f1bfc124430984b6097c58e41a185964042042c085007218dc0d09453071d076e470800c834306842a781a1007202143aa86f30c8651542ab8b3f08560fac3bf41a18a0a145c01c86370eaa18740d0875f2c52144c31c81db0612514c253849d0026124c21b89ff05d910de11c82310bb215ea184c085071d076e0d086350a0a00e431b87550a36021400b861d2c5217b49448f7109ce08c411f899482e3015c4ff413f9f7a0c8c7f2408582e20c2438185050a2e144c991829f05ea18dc00187550c3a04fc04294c50ac245d407080db03b64edc14b89ca83b7187432b83d713ee0a5c11941718a36144c1508ee2827f04fc3af82ef253504fe32d8fde810b145c28980030a360a7c3aa8ba505ea18dc1508085089e37340b888c92e7a076a042c5050a2e144c14f83090eaa000c5d2851b00624c8c042807d152e077c0ee873d07ae517421b408586121c0c28285170a260a7c150875500062e9436e851b006200cc991968505ea18dc087861d0c8639c47178c6b05de0eac0b8865707ae1e7c06380db00b6127432d8543027e021434084931046181425488dd095a292426c8ac30c0719244f74309853e0bd431b82a100061d5430e85170a261c3448e8c030c06113c294849d094e0f8405c887901c23d8c184873d174a39c2464c0db01c2145c17a86370c3a1d54b148929034218e450085130ebe0a84001811d093a3cec24993250a0a1f14732489d8076547236ec5171fde00e4a588947111a22cc31b92291fe20a5c2898fcd2a4e1b7424e41f3908e07cc3d647638dfe2a1a37ac84511da250c352c44126b6016c3f583e32f2651a405687150c1653fc31586f51232203440488610ec6246c352895c8adb0e041ec88c91b7515960bc856d0aca4e4a44dc46321e1120e084848303d1225e5a98b590b062d42449c05907f90ece6dd83b2909f1d6c402465381c616bc32987d98a361422329c29d1dc114863ec894488cf0f84132884e882f01ac39f43d1933a335a1a3c3d112690a2e30f8467082d05d60ae826102ea286404987b6851316c438387f90ca64a242dc852105ee5e3435c945305160a2414b8293068d194e00b85b70ca501ee1d8807a91230dc4ab6484f8b6a082c9a996369093259cb19875f0da51f7e2dd965e85070a0c8e047c38246212239ed571244d12e624b84b88e771ffc730471d8b06274a378c41902e519767d69023243e3f6a220c2571baa3d921ddc71d0de1064e6b395d507762d6442784cb1aa2121c0c9931a87770bd411d84aa836f34846b39781114a2264454837704b2061c3f787310ac210b466e865d036e0eec2b081830956213c080896a836f061c2b0872d0306359c690862f0b021cec6b584ab09aa2d64b1c8441036d1cee6b383bb85ea2d642658d51077635843b582f92ec64a646848305198605a232ecd212f0222a412c87ef085a337439681830cba0d7239cc017033a06a4049808d0bc2261c56087b88c7b113c1c446339e620a74b808f310c660cbc0d2863c8c6718cc798844f06520cbc55d84910c791b6eadd80aa8d7f113c3198f31050a1afc31ecf890c79) (q (ReplayFast.packedGroup 6 0xaec17b8745132d0d5e1ab9169016e185416882df22421a1428e81fd238e062ca0e969b17a2400c1fc8f5f10951a161ab86850a2e471a342c40d128e22cc914849d25be0e7c3a283f92d360e04130818a87f3549c8e6833f060a09f470d8059200507b602581ec86230cbc8cf410587f200e41888e470126023433780c105ea0bc475d89eb071252840b48105016a275c2c6410585ea01740c5803900ba1af41f08a3d1ec64cc202ec105007202741958311020a027402e84c10cde55c2260c32b020a02741fcc29509810cae08282f5013a19bc060838900ba041404e86ad00722634374405d820a0bd4049808d00ba005c42e405d818200e4082809d0cde0bd41c486ad24b61f8c049801700f2031c7348917147e03a402e8b17242231c209cc51300bd04161fc805108ee3aec2368473089e1af409c84a90d5a199ca2984bf00ae041404a829513962e945cc8e7118d649a410080310082225c53d88b320c2445a09cc0c105ea269c195813906e20dcc8c041398d0a1e141fc805108e61a74178896d173204e42da87df1d551a761fc805108e60bd400b808f012a0bc44ec8b990d3a1cac0fd88208d0b0cac4d383f900a211b417a8685151216d4426802b2cbe1f7c7a98e710a0a05c23efd65f08ee197c17a801707b207ec00887df05e258146d0843a90433d24738468588ee0bd400b856a8657014423b80c105ea005c195856b13290cae060868505ea269c21580790f0a2084b52832b251a36d446b925117ca222a195c07905ea030402889a710421a141fc84771d7611cc04a829505e226ac26595a717321bec06e832b13962ca24d5c24517321bec06e832b139633224d3c55500a126566958b4b099634fa1fcc0510aaa014423b82f5002e0fe42b5c9eb0b723bf21fcc9a700a211dc75d80c105ea005c14a83f906be15ac42643f99b4610ac33d8d970fe23cb41fc88a912861bec4ca49a79e5a030417a842b00a211dc75d865f08da11cc03c86ad24b612fc02b8ea3259a488c4f587e3046208fc2448f59052a0d7c7fe89a70a8626ac5ca8c7b24a231d24d5c3f9115222b44a18909132a2c846538caf0e3a32824d3c2f5002e1bcc31189a72815265697289cf0a86317a4c6cea300721ab431984b9092a23624c1c19d147d03de7bd80f692db19bc1788f5901ba2e6246bc42b0d0a20840948cca912f455c98b488b9a5e2d042658d2290bb2764adc482196922c9c69e46bfa0c60b348c8466f8cde0afc06082f50d7e302a39cc2f10e6f368455e466f8ab201422afc7370abd17a62f4866f119d1afe14a8039244a0142337c2f50bd219bc028804500220bc417a95770d7e17a424b8547104117a614a803900a2489417a85e90cfb02cca0e45e9808a00e415f805105ea17a40089577040e0bc435f86ad0cfa1ba647180b48d7f098417a801724e61a7233ec0450d7e18a613082f5002e49cc24e80af096a25b22f4c05104c218a417a828500720afc060858905ea19f442f85e911c6302a314c2f5008a492c05b95250d123af215fc039057e1fec32f8ebb0da6138e35585b30c510afe15f804505ea138cabb8051018e030400b80790dd21ee405980e905e20bfc07382bb11ae17a4103925b03964fd43f1805d220a484444b405d80ba12e2030c4d12422018225cc4b90d7d1ba635485fb0bd617cc15f804505ea01440468017033a06a405980e705e225b4244888b0a8e5d62271c051057e0bd414288d50b6a217215fce2f057e014417a82f100ae1ce215fc2bf1c5d0c4672388e2857f014418882bf2932203c2f984b50f7237e471c43119a72014215fc54700a30bd402882850961084e28b89f480a30bd414a898301824b044c689a9132a1584ae483ab28ee0afc71789ab00be0c3418882130dd2565cacc85250b02305431e86ad09c601441f049ab85ea26a44cec51326550afe178803922c2549415b82bf132f27ac7114995957e2e924c6c98305ea0a5496080c10b123d4c55f969a93070bd401c80170e7503de07b8bf092f71174918486b870a11745f8445b939228f207bc6bd070a26b407b8246818300e42a7845b10060bd4bd5922d0da61aa49cd80c1008a2a9c0eb872b0f725ada060c2f5131a0304250445b8832154c9cd880305ea5664a3b8321007221ac03481d71d761b4c7fe85a30d52150417a801708b6107c40789bf273925de074850092cb0bd48c4814e929352dc43489272dea06bcb76493385ea005c55946e1904619fc151407183ee01c202ec54700b9195e51c862111c6195a2d1c7ff290d127e50494fc874f1b8454383d883cb168c0f2849f091e24cc92a8c730f8a0e9c01c86d2874f168c4a483a7042125262d189331a1e127c247894924aa1f143e794e7094e23f400b841f0a3218140f489d49293168c1d38a1e9267168c28184a6893f168c6718503093d07962d1848719c6079424f850d03d1243e20f8a40910f1604303892f22091ece12d8d5913ca1bec39287bd0e2e5db46ac83c50c121b1c6ab8ec305e23d5465a43e99292359a090c3e902411dae05a96928e371dac576454b9c0a154c5634413816a3814001890d0b9a056c59e41b795a602d42e68e050006546c393828706c64bfc0bb8261110e042c2d240b59e5e152c3d981e115a638142098177016a00e417a8363121a181c75d8d1b0d5a5d9c9b089eb1172) (ReplayFast.packedGroup 6 0x35746179745036a25e405543459a3a0d246b1821f068a5d146438a8d25f50d160078a9b0a5105be2d98d6b02de000c5e48d1d0b6a0d120b7c21f1aba16d461781b50692358c5aa85b31ad6321c27583d302dd0d262a88d69078630bc68e8553179215041d88d5684b3095c1f58f64843f096420283491ad60f2c10f434987ee101412c85411aae16543ba89750aa623fc223834887ef09642a08d5707560fdc6b589750aa615441a4cbc902da34746b4876b2cfe02b417583490de622a40a6964b0b550fde1d58259043f154c10f82590a82355c2a883f6880b0f0c12c43f79ad21f945e48255153a34743b5977707d722a445786f4878716c46b5855317920fac68e4259880a087e5aa8d1d04b235ac991821e84b32d540018bc9001e2a6c2948344843f2a6c68e821f0c620f0c617421f9a3a358c54d8631185e000c5e482590fee0fdc4568855115221143ba859d001e224407e80c7043e355a202c10f0b3606e21a2c2570fd61e141e583f7115a242461784050f0a095c3f583cb068a0fda202cf611ac50fae6438257056a0d16454894311da21144578a9d0a82355c2a88d69068a1a9216ac08505450a3e16582c92101098e00782a2846b003c15182f5021e0df40c0866d0d76085600182f507d63c9a0f0c2ef2941071600182f5038a08520e6c1c1235507162aa8a148383003c0878ff71e7e4462094c58b264d049e29181ce8247003c54740eb801e23ba04dc00f00064bb479e408781c2021a048c5330b55022e4c9807c810f217c129400f853a003a034c6c71029003e034808b012204a404d800f0202049c0e681c10602122c09180eb0a8a021a075c0eb10be017a091c129013601a40e681c11c96048c150875103890736091806905421f5c3e489fd038b521c77f41298aa201a6091812900d2415a094c123025201a49e34195908a21544484129801e01a404d82a100f2000c0ca863300ae048c7028561187a38bc0944195813601e400182f5024607140ca8235025207346b48bc91a3a33646b5816b07920b520e6c2a1024648c404d88cb03c2000c2b082f5100a0bbc093800f02021b0c0e68bc71a362a5465b8d651ace335c4d987172eba22944888d030ec21d9c4de8d5b0a7a5cbc9bb41cd8542048c91886c30136232c0f0807900061df44039761051e07341318edf1a3d073604580910136331c5218cdd0c5e26ec0e68998851f022c048809b00060bd44dc8bb713760734558862e84c71c5c0458091013601e47228edf108229bc6908911137a07343b4412983c22e5c6388c89190a322c62e82590c5e04a43c68ede846b026c0ca806905420bd413182350155098e918845d17f108d6267809b032a01e400184df0809065600182f5032a38120e2c09b0006047e61e856080d301a413182350246047c00182f5032a000c024809b0a2207142b085030a2e0a8448a8afd2c6a0a3c407841f0912122c794406984c6048c024809b00060bd440284850a2e1584ae485190a2209bc03485c308b512161318235023e000c17a819484c74c8c09185190a221b8c51e4235823e026c0018e04823f048c08f82ef05ea08d405587371c5d08d611a807904c619f413582ef09be115c3638e2f1c7246c440e8da10a72121226fc64518f6000c17a858f136622a442282570c8a01e426f935b18ca30f464d423580f2098c17782a105ea043c83792310156131401d8517237e46f4308823524ca46d46d091448cfb026c0018561054201e417a867d187a48c405584cf080b318463b8b9d080a329a33ec2f50a2e1464288866b0d8e02ac177869c84c71464091808b0006026c702867d05ea1a141318c87140e31c446889bb0136000c5cb880702ca4df2131c0030092098c04d8e051c5e09c451246858006026c702867d119e1a1417783e10b661a765c984a28d0b000c04d8b9718e232247b38c81052a572476f8c5c8cfb022c09383ab0092026c3db844681bf54d4a7240d981be0362309c0e300060bd42e6817317223e3c068893485fb2c0426a8c2e8113048c33e406d8d8e0d5a01bc06d119e471c01b82fd053a02221abc06d119e0c4430942fd919e0bf2188d1db0d0a0d5c0368ecd10460c440064685853a01b2240c29d00b90d5e0368045119e471c01b8357089e18cc0358853013e06b4044435780da233cb7a91c680db476c80180350c2a120403690770dda0d5c08b8e1501a64964342406d8902125c30a9003006a01b413b8869124e12048e892490a2e14444444481a38e5c5c2404037806e21cc01b851706764772342c00d23a21254466448180da5bd201bd1c709021a1401b90028d0b048c309d077238e33f48ed4037a242016401b845f021e3a4a240c481052a400a240c6130902476a309d1c7052a22e4b8b96f51d9a476a044c089233d120608791c72716016c8e680090c26212c45988bf00f2474433b848109525e7c28ec59308f10fe6197800c80db01b47664357a3b641dc70a886d117618541ab8519238e212c14e900286af0d5c8cf42fd889e0bf431943578662146c8ee406d8dda02dc1ab804b0cfe467c18b833122fe477452f8147243205fc37392f70fb60b9c989806d1442388a1abc6ed001a3db4197833b028e467c8ee86e506ae55343734357865e467c19d91dd06ae4c4c34488591c460b9c5458eca86af45a405b83570d4e))))) (q (q (q (ReplayFast.packedGroup 6 0x140c4c241cd801e2b240e6421f87ca25020eac84707ae1ddc1f041938d621ad41144177965613346694133ab9227c42b0407780c605ba038c07100ee01c41988132826b000c0db864c825b0cec0064077853e3fb2038c0711f4e00ec0bb82b900ee40141ab860f026a49641788da11ffd01c60bb812d00ee01c48b480ed0cfe238c006833b200e18841918c031fc501de0388357025a401436380ab057219fc006833b0fa101c67f6819306ae05dc09690050d8e0a8c58c88b91ffe19dc3668fa7009a2a2c03b807107f1064e1ab8177025a401436382f501560d5c80286c7057204740c982930a2e11a20c9c125016e013400182f501e23fb417782a312ce52342f98591130e0e741468bae825b40147fd80432e2e05dc1ab86c701aa54847e788b5116e0b7c406892703260ae44b38671025a1e141498fed241a0cc43988e23200d064e7fd97172de905de1ab8fd502ee3fecb8b8043200a3a5c363867903a905de8028fd51d5e19e40bb83570c1e1b1c34b892d10de56c44054177a00e0cec43941358c1e528c5118fa682670214803411ba3820c948bb40ef8a5e17c2076c5b3069502d60bb84c10b9d018e178821f048602d401c82f50d7a03bc1d582dd115222944538943110a24e409a865f04be018c0c3939b0236064c07682a7022604cc16b4113844a044c42b42d7870e1ec479187bd0e261c44349868f05b6192c51693e282670eac162856e82370b6409a406384be00e432f82f5043e090c05a83ab05ba2294442939b00c62c9458b80ed16b21fec1fd925b13425b6c5a640ed96a61bec4ab953b0a7e2d3a031d39b04be00e432f821f048602d40318bc709962f0c356922313d62f14b69819280c7090c12d939b04be00e475d82f5043e02d41d582dd115a20cc4548943112a23b435e8a9b02ba098416b82d925460f6465d8a370952070c0768581041625c406394450a8e046c9c387b319ba5b14099860b00c50b6601c86bd153615aa16bd39b05ae1e1417a821f0a8e0fa216bc2430f0a0f640e1826102ba096c12f82f5043e02d41d582dd115a20cc35e8a9b253e160410580c724e61b7c074811b0a8e5b1c3d9425f843e0eac20e83d9043e10746b682f516ae090c05a82dd115a24249cd94331aca0da438e8d5e826b03bc07ac0390cbe3aec1f084e313d503be12180ef07820f0a077c391043e02d401c86bd06ae04d40778e71053a19fc1498e97001a1bac019860f069103be17a821f048602d416e88a711022294442813500720d5c1c880c7054a36844b3867101ea0b3c30480ef164a4e9c5a6897704860bd401c821f016a0b744528885164a4e9c5a697ab16a6097c453888116ae262c1ab82cf0c121af416b82db0c5a11d43de891910c21bdc93040ef854a0bd410f8243016a0b744528885115a20cc01c8357018e1af412d80ef01da046c1e582d681df259cb1980c705b203a404b80ee85b3090c10f8cb90fe200e41ab80b50d7a4844ac889eb0526388c65d86fb224903d61c889672c660a9417a821f048602d416e88a5110a04d401c83570d7a17a41518fed0c1e00d413c80f5197227ac7119559197503d616b82d901da03d431394b885bb3c141f8825b16ad04d601c83570722031c10f8243016a0bd458b8c8918aa096c3f88f6501da2294908888500f20b741518135075d0b7601c83570d7a183ca51883b10ce0b7440686270c950ebe35e91a1227219e421f897f2336125c8cb4391843e090c05a86bd075e2b9c1c883c320ce468490f913887875d8c1e8844687230ebc573824307220f0cbb183d1875a0fec63443c384860bd41d78ae7162e096c10f80b519123d94452888518aa03b401c86bd06ae183c1e88a2310ce203432584750c4e0b721c8c3af15ce00e422383570d7a183c1e88a230076219c1c8880d248e0f0a1d7c0390d7a36841a2844706ae0ebc30783d100760e4470a8e1f07850f4601c83570c1e087c35e829d05263e9c82283cb806a0d221e1c6bd0d990ebe223821f016a1af483391a11406466a1c8c03906ae087c35e829d05264014891834993d23b0c0c39214868b36844db42a784860bd458b87eb043e02d401c881b115a242432f939b162e3214532871d2446320a0c9cd6d03262f3212ec25d04aa0a9c68d424385ea2cf41a2824304aa0a9e2a98bb684870d1417882a7043e090c6c88d1f1a421f9417a939b18e25d8c60c83e1155a23142d393fb1a310d1610f82431a42347c17a8b3d016a00e468d825d2ec6197c4439450854f090c690821f28f20d1468d8cf51b2200e41788cb118e20a9c1fa8d190b3625ac32f892e868b090c6908cf500725eac1788d17196231c44f0939b1831090e17a87fb00720d1417a87fb05e2087c01c85b10cd216a455b93210486212411689f6868b1b6468d421f85ea15441a4837f08560dec1b18345043e00e43ff925b0c320f44471947d0d5615143ab88a9088a551c26e8743121d0d2601c86bd15361cea1a2c0390ffe496c4b5421f85ea0a2438389b1033506ee6d089f6836f003c294416f868a2d5468e816f0692358c1e583c30512321c17b81b7253a229444c84cb1a9a042c35c81bb07a634120ddc21f1aba0ebc3b781bb07220a94683940719b10f4ea1783d505ce1eb21e5c3491ac6087c6ae8d6b0b06347464383c925f50f0e1a28b550692358c68e87f7043e) (q (ReplayFast.packedGroup 6 0xb3c15283e12812340c4f082ef196d016e2cd82f510fa06dc4da95e700063e3c7a284a3091e0f843f48ae70a1a195201ac00f006a13bc00c810f088e016c03881cf11de0a4c1ab86c70c1e448c79f85172391016e00784ef00320f849a881cf05de040c3d181bb094500d600c8363001e000c063803501e2279c4dc8a9507564a7473a88a9115a06544ef403581c600d43f9805b1832026c2c2806d1a31026e00c8003176e3064b4280c706c617447a0819080b7006401a836300b618bc036c4870b0208ec281849c80b700641b1803505ea18bc558803500320d8c31785810202003c02d86f9039e145c8bd925280b7000c2e485610eee0f5c0cd4035818e00641b1800f00062f1c68d8e7504ae26cc3fa8c85185a10f445688a510aa226401a8d5b036a15c40f140358952043c26c88df11f632140078e75185a346c0018bc704ae158c9a38cb703d6160499f8d03274204a200cc019006a01b400182f5251a2984264805b012e1acc3da409786e2091202dc035003204cc0018ba500b6003c73a83d701a2199404b827104de09cc11989f6812f025c04d87270189034602d800f1cea0f5c1f08035000600645d2813326025bbc151809b0bd6106c6c5409b801e3b7498782ef012e17ec9058dfe803301b401a80190aaa026a00cca31036e00640078a311dba1efc02d803500da0f842768025042d00660078a311dba016c73a87bf14621c8c1f083d70ff21d8c183856719461ac400c405b80b603c40db405b81b2034402d80350432000c2aa8f2d001e03c476e835d2ac63e4420c818f01c2036c01681450dcd0366068805b006a01b427681330e46393c07886630cb209241c7963081a300d4036809b006a000c2aa8ba4812f0404040405b806a01b404b80d900b619b404dc00305ea090202dc0d90e62025c02d84a9001e3d8c038803506ae0bbc23180d10d8e026c28c881281b3025c18d8034812f016c1778101001e3d8c03880f1006a000c06c81330e463e4409a809706ae118c1d081931dba0c043df8205024904d601a81330e4603c414b80c4826701b41a040d980b60404078800f01b2199476e80810bf60a5c8f040d99ec600d42aa82f5000629841ab86c7065e0cc4006851b23bd034608784db0c9d016e7b1803500da016c06880d90aaa13b2092c0f1031e04d41fc40d9801e01c41ab846300da000c10a8e0505de36cc001878707f1034603680f100060bd41778297010a034411a928d14c2132426788dd260e38a4238804b031d034639180c4812f1c8c07880c480b700d403681c4806b00d402d800f26a20bbc28c85110a2e00c46bc8699012e077434e807c812f0cec8dd405b80b6025c01a80d101b2145c27240d9823a000c00782f5288e01b42b0804d1e0e036c0be86e7072a0f5a068c097001e04747838420812f00d404b85190a22139a04bc0f1006a145c0db8519043a089202dc419006b016c0688035012e46ac93482ef010a0b2ca4691970726490a04bc04301a2016c01a80d9023a043c09282ef052e021446481c10266368404b8415116620240c0938b138a014c88d8403039b0cec0184181801e3f347f986c908d63fc2099c00f111a271487e40d9801e113c06c845f012e223206cc44f24d2025e177827122d2523418e833c806b016c068806d001e0bd405580d91592133c2628181010a0404071826700fa52c47f782ef006a09dc63b809710ca21a456288bf124e05cca57898f02f2327206cc05b001e2974b7a810f052e232453c405b801e0bd475c805b01565bd44c4405b81a2003c08e812505de0a8cb8e8eb9021e04cc0e6888d24d253ac029805b18d6078400796ef01b218fc07080db0b22261c1eb41cd801e047409282ef05465bbc34a88f5103a1bf42f98edd052104ce0e6800f023a04941778eb91ce2481c04b948d026601da0e6c00f023a04941778eb905ea01b41d58e71054a025ca4681332bce23841e380e3172104ce00782ef05464bb43f0931481a30bbc5cc800f01a23ae40ef96f52355034600782ef2dca01b400182f5021e0a5c04282671da6073411480ab01a2113c2678181026629b463b8c5709de128424383e718c2095cb7b807d08f6368464e816b115a2b140bc81b504564ed416990428453003c5fc8e3f138a390a102c0e1024a0d5207dc151120e00c2045d469279e2702043c33b235901b604580fb04d60bbc08e806d0a9e5e7c10284bd010d01b62a785a70bee022c14b855101f6003c00182f50452149c53080e31d3a0f847b1806c8453169c2fb808b052e03ec13780772ec606dc001878707c20d5c363881283bf003c17a80ab0d8e41bc3288ff481f74d0c2e985512646022c1378003094e128c45c81b70a320f845738f2d09cd03460078a5d0ca217d2045c00f01160bd42a893430a9e1f1ca23831b018b003c781408b801e0a8c32180fb0aa24c8c135800f00060bd42a785412686169c07080e301b602143af85ed288e1f8c3e387c50f920bbc4b389cb023a08a413381cd01a214940188143018a13fc0299185048602ac54b808b00fa077c61c83dd01060be4131825f172a0b1cac5426399261314644425f89ee316cb7d8c5e81a3038c0684243801e043cb6f938b111908a604280e32646146437782259ec62a0207dc551001e5cb4778935101f6098c2a793430b4e1d7c3e29057101e) (ReplayFast.packedGroup 6 0xc9b34389800610aa1c3c00322950d0e007834286fb000c9584159801e05621b7c003167d0da6001933286bb003c8e7435580064de21a5c00325810d2600187c0868f003c95e43418006375a19ec00f14210c76001877e8317000c0c5431b80064a5a188c00f24e50c06007925285ef000c96a41d78006075a17ac0031b550bbe0018b0285bb003c7b742db801e20a20a7c003029d0b66001838885af000c53a42d3801e1b52163c003080d0a9e00184288523003c2dd428180061c2213bc003050109ce001978c84e3000cad3426f800655da136c00328ed09ae0018b5e84c7000c736425f80064a22124c003286d091600193e68487000c68942418006515211dc00f07bd08d600192f68467003c4ad422b8006492a114c00f129d0896007891681cf000c073410d80060432110c00305ed0876001826c8433000c57b4217800625f204fc003013d00b6007802c842b000c58e420580062b920f5c0031641079e0018ae883c7003c30241e180062c3a0efc00316c907460018b62839f000c57741c580062bea0e0c00316ed06ee0018b3c836f000c5ac419580062bb20c9c003165506460018b16831f000c5a8418180062d4a0bec00316d1057e0018b6a82ab000c5ba414580062d1a09ac003166104ce0018b2e8253000c5b3412780062d5a092c00315e9048e0018af0823b000c57c410f80062cd2081c00316fd04060018afe81fb000c58440f980062b8a078c003161503ae0018b0681c7000c5bd40e180062df206fc00315d5036e0018b4081b3000c5a240d180062d2204dc0031609020e0018b0c80db000c5bc405b80062db201bc003169500d60018b6e8033000c579401780062d0a007c0170007000c00780e31cea06dc40781e50bfd000e00c800f039e016c001803707ae0a4c0368035215e295c1c04035801e00640e7805b006e0f8408183d70f460bbc0418003006a5a1437980c706c61c3c3a4809b095a498450d8ac30c062b4204dc01900b600dc001800f039e1d241c0829307c2040c036823728b204741eb80e1130e26bc92984230032016c01b8003001e073c3a483810e5a0a4c1f0810300da08dca2c87d70e1e0bbc34a879b006a5a141d586f3018e0d8c17a868b092e1224222809b01a203643629261115222b45f981951899036600c8003001e073c3a483810e5a00d41b182f50f6a057c698836f28c1034600c800f00b61f5c01b82ef00da1a540e783e10f361a2c24b848900061d241c0872d006a0d8c17a84c901a21ed40af8d2324de306a068c0190006003c0e7874907021cb438780352d0a1bcc1b192611aea30ec07e8bd68137006400787d7006e0bbc0368695039e0f843cd868b091211ec001874907021cb438780352d0a1bcc1b182f501361b1493088ad198239646c1409b801e00640e786f3006a0d8c17a87b502be34bcb4c864680db0bbc0078019039e00dc02d83e10f3e040c06d80e113ee1b9c609827102aa01b40be85f30bf621643974037806e1f6400c40378032003c47781cf00060bbc14987570136144c24e8da107020cfc06c803701a103660078019039e3d8c1db81032605034600c805b001e23bc08780710622003401980df223a031637596f480db01b400c405b81363bfc0624035a646153c1f0805b006a3d8c01b409b8246006201ac2f5006a05ba036c0b711fa0d4c3734037801e01c4231803680b703ac00c4035803200d404d805b00da30cc6908003179a003c06881cf0a361fa2068c0350136016c1f040c58a12006204dc653003101b603680350aa200641b1809b01a25bdc45688a3018a2a846448d5f036e1a441e485651861031600c836301360344b7b88a9128622941f1806d006a15043f380c5190632043b3871509f65e4a068c00304ae2e144dc81b6818b0f24348801906c6451c00c8363079255044548943115e1a441f1806d006a15043f386c3018a1d9c473873312b9031600c8363001e03146a9409b80da00d42a88003176e29bc68f8d19036e079c60c406d806a016c00c80030136038c0368bb7183219fc1f0834680db00d404d80e30032016c88580c70aa20d8c0019541115222b4422885500da2f2cab68c3080db00641b180350136038c02d910b2a8222944428e7d0a82169c0688c8100da51741778c6681a300641b180350136038c02d910b2a8222a44a187e7001e031649192e48137169c0078ef11e8a140c21b406d8032003c28281ce80b74c8c01ac01906c6000c17a80351f1e579c12b87f52dee22b4484805b0992026c255806d184e03146a389c100aa352435796d8818b0bd404d84ab00da309c00c95e706c6003c2a28ad90c5e17bc2c0895509e23334a89935105ea579c1be83c707ae125c309409b85ea0064af3887d06c606dcafc8c2680b70bd401a837d006a00641b182f52bce000c7c782572dee229402d809b006a016c00c806d087a0bd44da83632bce000c7c782572dee22b442a887d018e038406d80c502fa1b9c0d881d103c5031617a806d136a579c0018f8f1aaa24fc1d88d648137003c9a8801900da10f417a89b506c6073c177810301f232dc4708221054a52b4681406d8032003c07185b91ba6049c771405b806a00641b182f52bce000c7c782572dee229c44088ad114623cc17a95e709560f246a580031f1e095c43e81b7136a15946ad805b018e))) (q (ReplayFast.packedGroup 6 0x21a44338927101a491c34b4307889e12cc8348823227619e49c181bf234904161308105060d07a630a889c820b0d741bf84730a2e0a848df86c70722115c24b8495236641cc8dd8321037e041446c803103ba154c0f4439188e601da1aec4730a2e0a841bf91bf0d8e0d748d9845700ed0d7628b8519006246dc239835d20e6233c059803f054246fc024806b0642140c08281a9033a0db40058283247a0df41c985e086bb19dc150835d237d0dfe28c81cc860f145c28c866a84c30c1c130803086db1824a65426184c23fbc19d85171ff10d7636386cc860f098428c8fee84c33fdc183826100e20b2ca58426184c20fd444694b0860f33f47d24261881a00c41838e3f05962234038826105be52341c983231fc1098615182610cc10c1ea588fee850f1ae408582871a0e48f427482730896030c7ae8f59060e199458c430783c60c1c1ae434d8202307c26884cb09aa306460d80d718410d2638387f913910d1e54383a8865b258c9a6432b813a0412188c2a10b450c36288843286070ddc220425d84b60972130c29f0db9082e032902a837f01ac24241ad8e9211fa099d24513b504a622780610252154c099849704be48f43ee4133835a16d40948517053e0574130820b038606fc9638379061904a614f85b5035a067c22780610aa6057412f8f31094e127454f84b5108d03a694f84d1142501862da80358072154c4998035075624a4514403582ba1af413083030ab20f640e1820b00ee0bc4240832b0a2e125c01a8bff1d4610ac37d84ba806b057418183d904c2070c10586bd00ee0bc41958497267a0c4424085590a2e0de442380e901ca171c063836303a6061c211800100de00b4254925b02561f8c281837d139a151c4088625065a00d4019846302a620d445f833b1b9500d60ae826107b2070c10580c706c6018401b80350676409201ac38709ba0fcc01a88a90b0623b4094937502650cb60ae8005065a3f147e080610f1200da196c463113643dc87485e321d90cae0ae82610416039431980010c510c0e0ae8a991d5628fc1ab830300e10c7e3c0834d05d90c0e35e846300ed07a61a484cf03d10bae26a8b8a858f0b1c3b284df0659077e26a81b681c3077c07084c71b11077e26984c503bd07e628d85888347068c0fc821c84af36bc6928da8817f02fc1e841e989a203f20adc15b037504d61c88c88816b2f6c7a98e711c72080c11a403580da0f3c01a80d90ab21fac1f981c111521bec09a40358ab200d403683cf03821bec05a4035806a15640e04035806a01b41e786fb0fca468c06c83f3115204d64a18379026900d60f48035010a095c2ac8e231ce238e447a82a284af01741fb403583d201b41e780d90fd60fcc453893906fe0364379806d04ae03ac40b80350b360de48aa842884af0364379806d079e167c130815d006a1e4c2c0820d03860de421441e98de601b41e781e901b21fac1f985591152250c1bc81c101b204d64e7813483d31564379806d079e070405ac7e501b20f841f980b511521bfc09a418d88da514a0b4cfa31055044642381d681af155c06b410f9cd2533a06bc0390d5a106406b89eb00b610cc28985b50221035e356801f01ae02542368303053a0cac1a3818b094d035e06b884d01ae043c24e80d7021e0bc46d08479096a5c740e9865f0d5a27ac02d8667003e1af422780e502d204ac0f481fb1a2a0584038800d06ae0634796922705260e04228833f1d86252488e418d8d7a20c418f84090dd606341498e7083d310eca05410f80b611949368ea3092e07a206bc4190d5a27acbd580d7021e197c35e84a7125e45ec7348b890f9654941f08f6306e220c474b83571ce20a4c18f86ea821f1bc43d340d781ae0bc420c86ad13d6129c8bd896707c23a9206bc6ad13d6113c99b8e6907860f847b18dc480b7106428a802b094d00de0878103075600dc02d81c505d622a412b87f10859016e271894b11e2043c1b681030aa601b42ab81b701ae115c9ba854700b5138e087836d02060eac457803711620bac036855303890db6081836d006d137e12d80ea889b211c35b8aa9089905de19f948e8007000c0bb438b80060e2a1e9c00307a50bf600182fc83db000c0f644dd80064e5a26dc0030b1910be001842e89b3000c2b444c1800619ea25ec0030ab9071e00181c68977000c30c44ad8006368a255c0030e350c260018308801f003c2ec4491801e33fa0e4c0030391123e0018bb480df000c03744858006214a17fc00f05fd11a6001863c8513000c144445b801e14aa223c0030921111600185e48373000c0dc41158006045221fc0030db510f600185a4886f000c621442b800650ca214c003167110860018a8a883b003c4c8441b80061a1a196c0030659101e001853a880b000c6cb43fb80061b3a1fbc00311a90a16001828487eb000c5f543f1800612ea1f6c00313510ea600783a885cf000c17343eb801e0fb21f4c0031815066600181988167000c05943e7801e278a107c00f041d0826007820887cb000c3e64081801e0202128c00304a10f8e0018606826f003c09b42f3801e0bca1efc003266900ae001802a87a3000c49542238006088a181c00306050f2e001940e8787000cb3a43b780061dc21d7c00f1c990c8600183208743000c60041bd800606f21cac0030f5d0e4600189f2871f) (q (ReplayFast.packedGroup 6 0x1b4c02e8469268a001c22b84630cbe075c3a786330112145c0158bff06763efa02ec6ab000e1af403b845708c600e404b805d22d23a5c05084492cde01cc08840a19caa3a7202ec039012e1aa400386bd00ee115c231805d00c5025e14e866e80c73a741668faa80bb1aac723844906b62a0a028c271251a132c04b86b3177100be06b802e80771af403b80510cde0a5426d936113ad001e00380a100720174031908901460dac8b589310a2e0ee2003c0a10832001c06080630146067401d847b00a20cac75182d88147018c01d847b0942018c39c40a180c600ec23d84a080c7018c07a80070072017405091bc80c700e402e8007237a018c050c32906ad018e01c805d000e46f410080a280c355541c9887907b1017601c86bd000e00ec03083571406185402e832f0662018c93a892d10de52dc050908b2072148c83f40a186620cbc01c80a1000a145c86e40638d7a00e4003803b00ba0cc418b832f00c20d5c50182c500c644d40ce90a722da009472f406380c6282c845873520c5018e1fa8015216501760308357140641bc02e82c5228a00541fa8fd280bb19dc30a92751202017449640618cee18541659275120224b4194805d90de52dc04c403b800e00e401d835700c60174030803900760d5c00386bd25220ca4837921f2289017602e803900760d5c07680a5252202e432f87970489029601c803b06ae001c031405d807200ec1ab8061000e0174031c3292369018601c803b06ae001c19491bc8077001c01c803b237a47e4948916b00c2125c75d819d21120cbc87b806324ca148c1dc4063800e00e48de8117204e030414a8311014a106403140a5889e13440cc835f0b95018601c803b000e46f403080a3865e43da030c039007647a48fc9291014a0674a58403b80721af4030929100ba00ec052819d014606bc33c892d0d9a21bca5b907e814b12644b240a3a52200e4a58915a8077017494880390d7a125424b8ebb033a028c33c916720b600ec51a852322d9028e178800700721af4366906f04120a541888f2d26c255c202ed2910c2a001c01c86bd0146125424b805d0cf21b34837832f207101760ce80070072459c853905b03ba01f4069805d022e3f72051d291000e00e435e80a5058a028a052c615014606bc496886f296e0dfa051d145065e429a030c007007246d4030832f21d1018601c806123ee028428f84a080c300e403090e90b02128c050c0ed1cbd01860038039065e46d2003c0390d7a04bc003849705e20a4c14e80a123f2407c33f90e9066a0d5c0308c8f22c5028605086770072001c14e86bd01460d5c1658335120219fc7e140a3814200e409780070526197c17880ed0d7a19fc03083d9283e0e0c05286570145029616281af01620aba051c167214d018675d804d084202dcb19821f11c60ebc1c0841900c1028601c80070cfe43dc01c812f0a2e0cec8fe400782a64dc413d82b70076054c09780390d7a001c8fb91f9146a385436691fb10da19c433c8523105a458c17890e905760774050400784f6054c01c86bd05e23684149829d06d6045c0f08217000e185470a86cd12d224c406988650bbe19cc05280a322ce440c0ec922902425c6c0b5941a800f00ec8b5912d24ca01642ee83b90536001c52c919102560e0c5e842b780720674166929123f109ee01c829d04f6421417882091b42067213dd37102a71444097c039057e03b409781530a2a144cad2833882a70afc01c812f072203b4178865f093a0a7405c8da1204e45ac22f80632dea035c23c82c1020a0d5c1ec83e103f607c421d80e5000200b2097c12f29620e42097c2bf00720b2c16283570cfe04bc85382f104f504be15f803905960d5c33f82c50722010c07682f104f60f64ad283e103a6037407281c303f6251c19d8f69117a45b41cb8757107e388c282857b22ca04bc0a98187291e23a43b6833d09262a1213dc2bf0b4202dc33f80ed0072259cb3682b7072609ec7a74391857e03b401c91e907220b2c162835722b60bc48b485a1291a259c1c99187064a09ec8f54391857e00e4b8e8391125a21bcad8867f21b90e4601c91e92e3a1af47a8927522b64a448f2437fab62437215fc2bf09410dae01c86bd204e487c7ee42bf85e236840ce82bf296200e435e91e9243e456a15fc29d05e2082213dc7451c45087eb03827b1399082601c86bd21123ebc48086790cee1f4c82d41eb83363d8a0d9c2cd1f5d067601c8bf0831346a48de823d20dd05be0d98189043d000e0b7838b06d6000a046c3ab011a29c2082c0bd00dd026600582a104c1002e0828261013208ac005819d00d611bc5fc419d845646a4319819c811b099499083bd0419002e11591a9011a024c005819d80ee1b1c8d5400b84560afc319800b033a46ac5fc9269059602248cb82090ef62a1204cc261020a08ac04c806300a20cac319409984c2041411583e5020a46a404c80ab0c8a134c2a881ea8133098408291a90456230c04c805300d646941bf88651012246c254835c86ff288cad89069050a00c204cc105235209841158553052a444c461846f20d2207c511886510122e5c1ae81910952095404c8de70a8232021aec0ab087e0c1e63f84cd032108ae8d491ab089e230c2599069008a0c1c93482cb104608ac8cb8031150a25848b943078d8e113c18380312b62) (ReplayFast.packedGroup 6 0x514c35c810b090e108c1968d6d060610b46ac8cdd09f2060c3968d07028e02bc2eb8782865b077c2a88d6683bf077c03b42fd89a6133c0e0400785fa30b2001c00700050cae003835c84af001c12b415b800e056a143c007050d0c9e003838a85fb001c17e431d800e10ba18dc00709790c5e003857c8623001c25541c9800e0722186c007091d0c26003884e85f7001c22241b9800e06e217ac00705f502ae00380aa85e3001c21e42ef800e10da16cc0070da10afe0038a608577001c20342b7800e0fea157c00707e10aa60038980854f001c1f2429b800e0f7a13dc007076d09de00383a0837b001c0de4273800e0e52135c007071d098e00385ec84bf001c1b74249800e0da2122c0070659090e00383548483001c18e4221800e350a10fc00705e9086600382ee842f001cad04215800e0a9a108c00704e5083600396988413001c13541ed800e098a0f5c00704bd07a6003824883c7001c12141e1800e09020eec00704410766003880483af001c10c41af800e349a0d0c0071b0d06760038d8082ff001c5ea416b800e2fca0b3c0071b25057e0038c4882ab001c5f64153800e35ca0a2c00702bd04be00381548257001c0a240fd800e03f2090c0071a81043e0038d3a821b001c5ef4109800e2e32082c0071a69038e00380e281ef001c5f340f5800e2b32076c0071b5103a60038bbc81c3001c69840d7800e3102069c007189d03160038c4c8183001c5fa40bd800e366a058c0071b1902960038341000e0382051c007128623b4673925d0a623662050c26527fd025e0038419085d01be114835880cb015caa840278a36009a031c72d0f0636ea02ec51b255900ee1d581ea80730d443c14035817a0432017d041064640b2003c03501ae03b402e8007005e03042408295013a11cc3e194cf08da02e42aa83e11ec601442df402f80ba00e401a80d70c6a018c28e400780ba00d422780070d7a00bc01d829508e611b403780970c5629a404c86bd000e18ac534832f09660cc486f851b00c9025e00380970966478a04bc0070d7a29a4316823d225501be01a802f007611b42398295000e01bc824908301aa41f2037c039006a00bc01d84732e3a113c00386bd29fe128401a802f007611b423982f11b4224844378039052a001c25385151ef603dca88402f807200d403c8d8f00ba00bc01a405d80ba025c051405d812e017403780a5053a00ec1498035089e001c35e860f07020cfc761912307fe411204bc05d00de029401c829d00760a4c01a80ed05e20e0433f833f0162028404b40b1889e001c35e860f001a3b0c19d91250a2e388c88e89670189029601a85550149029e1d583811ec624a40b08a4d04ca0e94a148780814b00d4460803901da00d41d5865f05e20c3428d8f63149a388c4b382108143035c1ec83e103f60e040508d8f020a23a2051c0ed07c2213401a40a1ab4a17e46c7409780ba00e414e829300de00d406b80ed1d760e045fd8dbb02fe10642e0838d08f101be2ab803480c7106401a403b806a106401a805d0a9e00ea02ec555006900ee01a805d007600e423c80d7089e001c35e8eb70b263f4201dc05d006a00e423c971d01ae113c07680070d7a5bd401d8eb7059601c41f080630b263f22031c2f11b422a1202ec039006a5c7406b844f01da001c35e901100763f5c1788da12016001c01a844f202212cc7d480b7007211e407685f904ee07fc1b681a100e22a141f0403b858a12b42608405061206bc4f289250e26533201ac2f1000e00e435e807708ba118c02e97ab0d5a238c031803b006a3ea46228a030d9a402c33c8da12dd900ee00386bd00ee118c22e80391d760a7401d8098806b018c01c805d2f56001c35e807708c603b4178803500de203c35e84951b42121c3d3865c80df018c00386bd00ee118c1788575150500d6031805d000e1af403b846301da00e432f82f1006a01bc6d085010946147c8f3406f949a01c201ac05d0072197c911806324b61f8c35688e32f56001c35e807708ae118c22e80ed075601bc541841b0b6a128c244809701320a4c01a80a1173a31dc10a83031676325c630872912de107c0f140a189a21374074409786c61b5c154831a80df018c178834480c700e402e86ad11c65eac00386bd00ee118c22e80ed0cbe0bc473484b900de018c24b849b009a0f0c280833d047208c40848097029e0f640508967072617cc1a184f52eb102861ec876d07d2026401a8380812f01c410681ed149901be3568481021d018e02e80390d7a01dc3568e69000e118c22e80ed0cbe0bc462280632e2e06845268da1093a402c13b81ff06d9018e00386bd00ee117401c8c4508c60bc40a781ff0886018c7eb82c5014e06ba031cda1291a0e4c24e85e70a260c9c851405d800e1af403b845708c603b401c805d10060b6425d809700c601bc3198e9d0936145c43b901680df018c00386bd00ee118c02e880305b2025c07684d900e20bc41f080dd01ca07c40fd806f157202ba031c03900ba200c16c809701da136425d83e30ffe10ac3f180070d7a01dc22b846305e22a0c0318da12f3e128c31a858106c60fcc45488a7128624e4b0c405d8d7a01dc01c86d30d56017423480a1014a21fc05140a5853a0302051c00708ae118c17880390d7a3a747d581e90d9a405433c8da11fb1028635e80770072)))) (q (q (ReplayFast.packedGroup 6 0x27b410240298286049408e814903ae1fcc01485b701be0e247b288a91286053c09192e50de6090404b9751094e0204542414f8052050c08e838901be3d9445288990b6e0f4c0f383ad263e006494c82f90502498c51581dc82930c740a1c065038a075c06f83c50aa2047413886fb2a8222a44a1854f0c82065208fc4c50a9e0652083c00b023d03fe2db83d28147002c130409d8b7202949ca4095a9fa016466740658ffa25d42d69321045e08c403284a7012a15042a789750b5a129c24e80b900ca4c8411687fd0a0a1e6c666809d0c76271c2448300813b1ff403289750b5a1274990822d0a0a3334381870b004a16c41f3955113ed02560ea87a480cb15042a785ad12ea1ff424e84a705561eac9d980b9134a0774a2993550421015e5518bb319e5002e239800b0942002c239883900160a74227805700ca5bd4717808f865e0b0a032c057001611cc1c2854f042a06340ee405788e6002c2368f4500c9002e05180b908da0a7402b808f0522533c01580ff013a11dc03c8295012a05c405284990172113c26181dd28a631cc1768107001635c401896f50676218c14187310021041e2aa82fa812b015c05180b908da0a740478291012a533c01580ff1216027423b80790292050c083844f290622d431b805f101a0044398920c820f0774a29800b0aaa0b6a07fc0b9299e126454c80ff0292162207fc0b9299e05c414a81dd28a631cc17640a38056015cb2f829d08da11dc03c844f052a03fc0058d710062010c535833b0d8e028a02bc29d08da11cc23b8079089e015cb2f82950a2a041ca4188b3030a20240a7832f1279053e87486c921c5041e2bc800a80af11cc23b808f053a11b4227829100ae041cb7a802b0af1015e05c8057052a05cc0a7882306ae0ca47384173830a05cc8d7832f21c5061688b832f2131015e05c91e9058a0b2c8ad83571b42015c4ff890b05c2050a0b9d483116648a4a93816585a2077208cc11921b903fe289850a8147144c1054041802207ec05c80e5108e08a47ce8165014a125c2ab8201040e14142a780411eb211b425f81712dba0a740c2971d089e0c34018822b18d64c5c45a8637159e3f4a020c1730a860eac379844f08f2108c0ee80ff04f20b7c1498389174a18dc7e986c701560c5c05181cb008222a415a822081ff0e0416a4011814a125c0f881fb201e150c00884790002495a008c23f014a080410381f1201e039428285430a9e388c05c801108da0df40b880ff096e07a47448f1f03b22b820f4ce111eb1061605581e9020e0dd43908204820f113cb7a822a81ff124ca2e83d8814b03fc28980a481ff06142dc884d092e041c150862301fd041e0fc93bb0b72213473b92fd01ca02e40c281dd044a0a7c14b936b04de24ec083830e844b07e49dd97510b7221341008497030a07ec0f881dd08f200042269391055d02960c285b1042a16c40fc81850a3621341738707010a125c3c2844f05e2010414e870b0149010601892690c6e3f4c0208a3a83f316e41e992de830b077435c82a908ca374c040c0810cca089417381f9285e1e6c96f826b0309089624b86228103077435c82a9087208cc0fc846b010107e60ee86b9055210e4bc1870705ce50bc96f826b152206143cf83a7113d061617381f88103077408581f3045e1ae41548439046602e4040885f1eb2061418f8286830b08bc11b810b0d72234c3c58b19277502060ee86b9055210e422d87c7021607cc11980b9003e03941148225030a020216ec68303b90abe0ee849925fa08fc17283611aee09be3d4805e81ff02e40ee829d052a025404794cf1eb20f4c96f810701fe0bb411f826f0f524bf49b5830f00bd09be17382398056141424841078bf613f424940a58e0601340428479093a077407f80b90a8614142c989ff05da08e4083924d1c1d0236a2981dc809b023420c849703ba48f4195834512ea0294026826f0756145c24d80c7055e0b741b1829d06820f849a282650aa61f143e48343054a0b8440c833d00ee0c9c0ef8311265e26ca1a1c29303ba24ec4cd83d886831d6c3bc8a4685bb00ac1a28551055e023420c849703ba48f4195834512ea029428b849b0aa60fb4151979f05360cf417d81df0cd50abe0468419092e077491e832b068a25d4052804d0a2e146430f8551053e0a5c1a08553055e0f643af805f0df60e4c16e82fb0505023628b84f3092e0d0c04643598f1e1e34105408d8a320d144ba84190936145c46782af06b201dc04683570d8e398a046c08d06550d6605286fb000a0cd49734355a68a25440ee82930e090cf619e8e9c868b106424b81eb068748f40ee434181ba0f8219ecbff0f12303219cc255053e363a196c229108d095639e802b04a90b6e17d8051053629544e5425584aa0774a2982d1083211e413386430cda0a5c16d82610616153c2a18389043e0bbc12f81e10d2236b4b6687150f124bec0b3430ba23246ac05491b085b7106423c866d03ba514c2a7805084ab1064079c1dd28a611e4332865b0b66127405c85430a4a03cc16d848d0615020e07e86910105077e03d869100ed06de0a887f50b2d01ee03d8bcd03be154c6b3407b80f6077c6b383750aa235b203dcd2103be359c2a8807704aa06dc0ef8d67154a35b403d848284ab06dc12a81df1ace01dc65d8d210fea267c45480a5247a) (q (ReplayFast.packedGroup 6 0x1bc0f1807507ba0e4c046887b057625ec04c407580ce0072037c1dd000601d2033c06500750176049804703ba007400181e30076084408591f104d22f8a024c01d00ba011c033804907da584a033c04707da09b4150829d00f20074001809f00d6247c033806f016b2e9404c8639111d019e04f804707da0a7403380b507262e9471740b580d6000c05a4067813e019c02381dd06961664035829d00060d7c3eb82ed072602d613981e2808f011c044c01d00bb154c01d404783ba011c237806b00a7514c0f14047853a38e40238175174a2b9c083826500ba5aa40a39208808f0a74023808900a5023e83a82cd2391022608a8f530a26244a029c1dd15ce0b8414e8e390006089c6118365181e4bfc0a387b8808f258c1e68c2280770bf407684d101c5007600e806503be000c0ee82d100760a840238089021648f4a2980530422122c035910b05ae2942044c04700760a840ee82d1003a019403d81df00ee014c1e481bb099a345a029c00306ae448c467860f15964722023c01d0756011c032877907c1011e01d81dd003a01940ef80770006049c68f825d05b213344538d4f110247c415282cf018e04d42d794530aa60c84253403b8076007403281df00ee011c02983ab0aa2049c68f825d05b213344538d4f121a098408b888111f20b72041c26507b9014e02380850076007403281df01ee00740329760808f000c151803b803a019403d81df00060a7c01d829d204e3f443168431123248a40ee82d12472549c13f83cf00a6406c19f80710aa60f641c088010e3e24742a48162807700ec093801d00ca01ec0ef80771a3e09741e482d9099a229c6a7888104d60a9408b82ce8077154400ec1c9003a0a2401d829d053e07741689763011e0f640ef82750106011c33f80890de60c9405a8a83139a311a05ac003016a273435f80b92219022614e81dd0006022405a82e3035a47f405c912e816b000c5f880b9048d02261058a830ea61d2448e4083839200ec13a801d053a0a2414f81dd05a25d8c047837b03be0c8c19d8083011202e43ab820a8113000c3ab912e81070f640ee919123fa273478f969b17e21d140fd82e92db9011e0018fc521ee02e484d403b8392007414481df007602140698085051201ec0ef9763008e020c07480b4810708044e68e2f066203ba023c459023500ee0e4801d00060a8c0ee828903be000cbb1803b0c6e204c4e680de8077000c0cc828502ba27c42238f3d1c71007600e803b0112267200ec03b053a0a840e480770112007402f8f532aaa020c3638bf0803b077404489fd1526000c0df82230a2a011c0d281990a0e102c00e821d13e224ec14c85190296188c1dd84a481070454069403b810600ec042829f01ce16cc0ef40f7a34203a619891de81cf1454069c50b0cd500ee04181c900060a8c0ee803b05a2023c1f087a301a614547a7955501bf47c40f540d3839200ec0ee82d1011e01dc36383e10f46183c06980b9188e082caaa833b150619fc7e240d3800644bc19d8515213502e60ee82d10c5a3aca041c1c90106077401d82d1011e0d241f0408f8006066c1ab807103be448c218887129f9020e042829f041e077c1f0910b23ae06e42ad4075a3e2078a019c3330585000e001880f006601340018a0c80670a4c019805b80563d4a019c295052e0a4c13b827b00660804423805f0282013e07280dd005900ce019806507c100ce0268295052e0774001923d0379000e14a804f092e000c45c803300ea5dba01ac557005100ce019804f092e0a5cb8e800303fe126445c9271116a203446d80750886100401a8157092e1b1c90680770c02150c2ab8785262a00a4254848706ee088426b40359172000c02781db116a20340198497052e5c7414981ff21ee3f14a9990e50a1618dc01a805a80eb0cbc019c8b90526000c027849703fe0a5c75c803124d2104445a880d04c25c7429a953318d600d47388083006618dc02dc02505360f84020c1fb1f3900d603a82e5096a00d2019c293052e125c75c826111721b1c90680770c021cc42a185570f0a4c540208032809f000c45c808f01a5000e45c8003091600ac573827702b2013c09e813b13ed013e001848b117200ac573827703ba0564a298253009e486a001c2771172016c00180b9009605640734003852a0a5c14d979f01a633ac569800306360c42069c2931c5d031624381ea8183335c26a819280fb077c6458c83032201dc127807c8113002c0444083a9620cec141403380661bcc01480fb0106034c06280d700fe1f94323804d14f65b7a04bc4d5003100a6086802902aa037c07b80ab01f2042418e85b5012e127405280c10b0618bc074410d80520c74120836303ba0a1c2aa821681f3055400c80cd0c9203a206fc02902aa077400c84cb268e05fa014c065018200642a8816b01d21504b63810c8033037c08e8019005203e408f81c5028605e4502847b018e4d8c18e411f80ca049406f811f005203e408e8019036a081473d80c7012e4f1a08fc11d003200a407c85850b0e049403281c4823b075c08e8e7d023e073a08ec2410de20c72014c0290aaa0522014c143029200a400c86f1048100a608e817102461c540a18029038a1bec09281d70ece160c0a7895912125d04102821b079e16f20b8c5430291053e0a18125005207142c18767023a) (ReplayFast.packedGroup 6 0x3c03b87ed00060fcc02b88a903be250c03281f90e820b1c387835f0095001e0078731004e01dc3f6801307560fcc45389390092173426a862f018a063c2c289a3000e07e403d40398c86000c01c81eb23e21ae40858013247a08444b0839b07320ecc3c54039800600e406f40578fda0fcc4548943126e1d02025c0772d720302024c013003a0b8c1708003008e012403283d9139a0f8483882b1073209943c580af06a64e141d74049801e346c0c0825b0092077c392807a8093003c398802700ee1fb41d58d1b07e6229444c82a5009615840248a2b0a220e4c4b081691555012e1d5803706f20f540fc960b19ae340ca038d5a80930b8c170800f0e62000c1c085610e5a01244728a2b150e08744a985fc804f104c2a54013804e061c00e82e105a2003c01c861706f2067c0d581a7028e3db4025812900261914122404b8006012c02681ff00ae01c400680950646442202bc3a3076a0f042128cf48097000c15c8f9f012a292a01cc01d008d009e013885b003a0ae4170804705c6003c39880030072158402581d90702239403181e50439012e0138675141d00e603282d100720584307804529fa21d445d86c1011e145c28c812d07dd00e6007873107020cfc03282e305c2000c159805700720c7c1b082372d52385c0254057801e1cc41c0833f00ca1f3c1a880a700970114413808f0a2e146455a40458006292a013c01d008e0d8c00787310cfe013402282b30096015c03280270e1e1f3c1a883a5014e2ad47b681c300e200343798251229e49842308f40804f0b8400e8047008a012c02b8065009a19fc06382e3001e1cc40018039063e2ad447b83610de6144c80782372b0e02841d280271c2e094403e876100ee01ec3c883be8073019411785d717f64a4c01c405785c60b8400787310006158451588e50e5a0e7c10e80c903fa0f4c184404b803a011ca45800e808b003c398801d008e0e0405b82bd0bf617ac02682e1003a011c33f800f0e62000c02280650ac228ac4728183043a0b9c0f94045801e1cc438681611cc60d5c03892bb08c2077a00ec29d003a011414281a500ad01161708045038e007414e8589073a1ee402b8e1b0095015e00787311c72216c7028645057d012e00e829d1ea6015c025851328a6554428286548097145c5064045803a015c14e82e125be0af42fd804b0b1201143dc834b0625012e1428e50808b007414e81470b11007602b82e1003a011402592df057a17ec4c1829d001e1cc41f6834b020e0c54109805f123e0f2a025c045003a015ca0b829d00f20b8c170800f0e62070c1c981c707aa1ee402581d9020e111c20b8637016a077a022c01d00ae0a742a9826507da0d2c02281c30726111c09c82d2808b00742a9834b07da099402b92df008a08ec3cc40458aa60fb40fa84a2803b0a7417182e107c2555456f811507ae019402f87b905662a1c38582f2801f00742a8800e803b00742ac800e803b003c02e804500b6107400e82dd0411016e0ee801d0d720822022c05d0542016c14f800f0cc607740228a830eb21d2c171850f068e41c202ec1dd008a003c001806700ba0a8c136806b05c6505c03786a100bd01be022800f139a0a24aaa406b83ba007400191f10411017600e805d04d60822033c05b008a003c0018907088e2a0c151875b0e9a068c1bd85450d950176007804503ba0b8c02e90710e010176007804503ba0b8c0d687f9051227243ce870080b701e40ee8045000607ac8f886b904220e6c007800300b61c04151405b8d36003a029c06d0d2204ba025c3ed01660bfa023c00305450116007801d008e012c1428045053a16247a98085016601343a887470c66014c0ee806b02c61534237404b808e000c0254047801e0074573805b0572118c023885a80b72b9c007801d053a015c023916100b606fc28c863280b716247a9817b0d41015e05d80be80a7000c51088a08097012c16a805a80970774026800f003a0a7c3ab875b0e9a0dec77481310cfe2ad2023c085053e1d640ee920905c612bc1f5403b85c2012c11a403783ba0b8456f8616802701c41ab8461034e003419d801315ae023a009c33b009a062c38c969b229d003e044801d002601d4007803700fe03441e48102806f2efc1e48bf6801f007400982b700ea00dc007803b06ae021414f80f6807700742318013803a019c023800f03ba078c35c810b00e2114c01d826100260bd41b881210d223512025c1f70f7601cc201401384c201c40ee800305720b540098f5304061eec025902304520d6402b403b801e011c0f1803b00e2114c15c81dd000647c433f923d0d120d52007c1dd001e014a024c1dd08aa28aa01dc03b0039006e0d99026801f0074007801b0a8200ea00dc04d0ac2019428c8466801f077403782e100360a7c023801d00ba158403280492b0e0f841ec900f139a2cdc158800e8093158403281dd00de0b8400d8049282e020c3e3873f02220d9c233408380ca27345fd405d83ba01bc17082e3003614cc29c85370a82017454385d50a4a2fec0f7955480bb0774171800303b215b2024c0650562020c12540378d220bd403f81028037011c00182a3051607743af801b008e007415d826115920adc348803b09a6019401b401b800657240b18a67003654541464047803a000c03c829d0542011c024805d07da))) (q (ReplayFast.packedGroup 6 0x1b8419a882e806f00640018023059600dc1d581dd05a20b04902916b0dc20cd441b40378756000c37586e1066a426a011c1dd05a20eac16480031496002c15c883d29fa48a448c8875104a231c2278a5b2b223044ae092011bb20a3c232908280330eac2ab81dd001611ac238829f28a609541778df315cd005e00b8018803f027400dc00703b9002600d80ff002e00242668013003e07740038023006e5e0ca298423006a312c1818c3e804706dc61b401b802e007c4d988ad10aa1fd40c3838903ba001c00d81131a1a027410c800902de257a00dc0032f15004e00b84d5030e006c0ee80070a86004c09080e103ba001c20c825f0fde061c1c481dd000e000c8f8861d247a4d1c0828435120a17444e0834d014a0882009c01703ba001c001803b003e4a7431788a9115a132c20c88ed1212004c8f8810b247a514c34484e908464d1c01c802b004605b4213852d04ae138418085aa804702c42c2871d01ae029405e401f830e006e1b1802703b9005e0ee8007002e04bc09587f70aaa038cbc08377115223b44a1854301c6002c0a294692f261064a2f401783ba001c2aa80170382006c00b80d906ee26cc45488ed0fea07740038543078205f41d88973015a513c075814d0de613842db94568037005c06c80531e4601b200bc1dd000e15540258371253a229c44088a912860774003854322be16041e08017030e000c00d805523e2187435c923d28a6084420c82a5003e0294061803902b2013c66180c700460b3c1c086910d8e0c14b3381028037150c00d405583da01540f0404b830e0774003855504e20774003855501a2012c06d801702021fcc0c383890006097c20c91f10c3a584c91e9347086a02041c396428097077401dc543000d005e00b81d3078e00ec0048363036d005e3f981dd000e15542a180d101b6097ca2993470846022c00b403b83ba001c26480370aaa150c0e8805503d900d601081dd000e00d408785550a8603b41d88166806b0d8c0108187058e00240ee8007006a15542a18d3d1a5e08340b68681049a214442194e1108216040d881b50de636d447587ad1a66513c27083da806b0d8c0108009036d0086163800903ba001c025836300ae155c0ee8007006a0084001803b23e20a941678bbb2f0615545ee8bef0e2a1b1cac5405783ba001c01a809703ba155c003404b83ba001c01a80370076155c04b403b8aae00642668bd2806f0774003800b000647c430e8b188043220c4559339004213542ab8bba8043155c00c400980120774003854f0aae00a400c80cd05d5006e07e810101e2015404d4009806e07740038009019a006c01d8c1f02be15542a182f7187e05b4056833b004100ee00d8009019a00dc06381dd000e10641a68039ab4618ba004c1dd000e1064004401b83ba153c0034009818e0774003800b1da600dc01d971d00060a8c0c3844f05a2002400d8039082a22cc45a9229101a0b347e884310c5a103c13f4039859a4042004c0c703ba001c0058ed3006e00ec22782d10006002488a953f08fa449a004c1dd05a2001c227800b018e00e401b803b2e3a000c4a285db29d622cc02280092452033c166912d2aaa0544886804b00a30c9428d912e8077031c0ee8007089e0b44001829f08d611c404280a317f2099c11e830a806f061c0ee80070016000c1b182a30cda00dc13840398006091c54185db070900de0ee800706c6000c151866d019a089a019c6c72b2100b60018794804f001c02882870485008e016804d00064b7c7ae81d90b8a227c1cd839f1d5608e4011401d8d2200a407a816701da0964087401382a606bc0ce8c350341001e013804d003a0a7401980130056001c01b8b37002a00e453f803b01220f8201dc01d004e0134019829d000e004c0158037166e005453f80390a663ce201bc0270066004c00e800f0e6200dc1c0803b05c202dc00a8a2b0ac201941f080e5065900ee0078731003a00dc1c0829d0066004c013804d000e000c8f88a7f0072060c27c802507c2403cb378846806f00740198013000e000c0948553006e037a00ec0270066004c026800700060a8c1f6801d23e215dc3194033804e00ac042800f0e621d7c131829f00be3d4c02d850b039a0a0a013c027053e021402b8e2f01de00ec0194057804e021400787310ebe098c150829f000e0b8402b805b00be04cc28c845f0631016e171800307260ab415e40579c723df49048f5307de0dd41b9839d0df61f545078bc08077009c15080070a324a02013c027000e118c003802708ba015c01d801d20220b347d4402780ae00ec00e8027000d015e01d801300ae258440740578076007400385170a324b1a025c0032aca3f12024d0b5059a40c201dc00f000600ec02482a317e238bc28b855e8093001c14e869e807721ac0034013800e004c01d800f0092191416880030dd637f4418404980263b340098357058245aa01dc013009a2b9a01cc00702c629fa013d11508be006a003c00f0e62009c003803b00ee1b1c0078731004e001c01c832700ca01ec00783c91e0a22a44538943127215ba01dc32700ee003c0f5806503be01ec1e48056800f042c00191f100ee48f4a298211000e06ec0ad84d500ca01ec73e8d191466306413284250ee60122003c00f0e62009c0038643010a0a7c3b9804b07563d4c01d8e388097) (q (ReplayFast.packedGroup 6 0x7741688017000e00047a34017801607fc003844f08c2006c4498f468003000441d4005800a002477f4015800e002c09f4011800e002cadb400f800e002c7e58fb4801b001c00581968013145c00240018002006a002c293053e0034004867f0772001c007800b03fe3edc7a78005129a2cdc1928521212100360268009853e0a4c0098007001e002c7db8f4f000a0c948488049258e20ea003c00d009a001c28b800c800f001c006801d0016146419b80cb00e20d5c1ff8e62800f004c0ee800d000e0004004400783ba001c153806508cd00262328008801b00340088085053e007a004c54f001100460ee8011052600940068015089e5bd400b83350026008200ac00d054e019400a96f52ec6005a00ac0130029009600080068023003400582a30006004c00840218016425c86e883b1f79005e0058902802b00340058a9e8023002c013826100620cd48cb835708c2489a006c013002a005c00880251aee003477f4011802e0054010801b0eae004415340219dfe005200bc015010a002c023801700425bd200bc015002e021400582d5004a0f8413d829b0081005e00a8085004200a40158001002e02aa015c015010a008403b8017005315e40c44021802a02140058eb9065e110a00cc44f00410056014802b002a09ac00c8033005a00ba019c07700360c1a00cc02900560054135844f003100ae019802b006b00b400d96f4806700ac005845f0cc100a6019844f005a00a2019c01b296200a60148033005f113c0178001052600d441d829f023100ce014801b053e00ca01ad1290676425a019c0290232002c0ff802f052600d419d8033225100d61498119005e425c00581ff006701640b283fc805f002c7de833b202500b600096f48057142c0e68e808053142c01880d3067600a404340178d8e46ac19790de801f0cec4e8400b8016003c1428295053a01e41508017004e00c404c8a7d007e0cd41ab80692221005e00783ed0aa6005a010c01b2961003e009829d001e009c71c8020801f003c01585130352077404988d907ae0f849d18137004a52b2007c00f00363cb4010402b80f2142c069803101320cec014ccfd20e5008603c8020804f0ca41fc40238afe3f4a010d4b10131007e0098f52803b11c4007828b03ba001ca29832a8033006c195400f8aa21cc400782a6802f006c1534013805612c2008c0650eba00361a783d907c2077418280e50b32211a004d45304290006005800300020034026802b00120b54151846b01e500262aa8001003e155c03280170012004401483cd05d50046000801f00120194009935e8013019400f8021003e0194009803502be002460f400d88324f1c000c55703ba0b44005844f00320004336846b08e2021414f86650cb6514c12a8267001a004401181dd05c612846f980c325f2009c0ec821f0482004c2b9868d0039008e0018247070a02a44d6401180160004235829f0aae095433681dd1c7e153c013400d84ce0774168800301a600340388e3f15060184922400d861600440068331225d004619891ec801b02a419891f48003106400680010016570400182a300320774168844f004600bc0168010805f002c0ee82d100320004006802300060a8c541802f04160cec7e28455188d00be28d89cd2b6d00b6b8e81dd05a200bca7e802d10ea3254840402f8006091c017909b139a41e2017c003048e1154028910c805b077416881172a7d008e1ab802d00e100360008003001600640ee82d1089e0134b8e802306ae01c48e4800d2245008e005800303ba000415185570cfe00bc84d833b064644bc1f083d9221a008ca47402f8016013400182a30cfe07fc22781dd05a20004b8e8557005e47a481390f700b20cec65e91fd02ee09f2017c1dd05a218b40179011082a183445987312a0a0e02017c67f03ba0b44a7e80b910ea1cc445d894519c20f841ec838100470c140fd80e50ea9003665e94fc8003008c000800300160b3430a800d005e00cc8238fa1209a119428b904920a252ec48c88091c060c948258961208100ce0ee8001059a1854006800b05a2113c01b8fa90066445201bc00d0c2a0b34011800b03ba0b44227846500221b1c35184752b963eaa017c1dd05a2000c005844f17e22a0c0198246801b0b1430a80230002000c00582a303ba0b44227804d005e00348ad80331fad00be33f804d00062ff44e68f468047000400c8003059a008c822804d2239008e005801900e20d5c30781dd05a2113c019400d83ba00dc1f040018046000c00c81dd05a20b341628001001a004424f903f139a410401783250a364142008cbf1139a1afc19183251416146c82c400d86ae127c02240018046000c00582a300320774168800106ae127c76086e1001a0cec892875722d200642ab80030646523c71191090a9e39e41cf835106120322000c02307c2000c00582a303ba113c01b826b03e207ec30d8945116a203445992290cfe0b14206855705a20ce45428001089a092401c9103211e483419d87310022441a01cc05901aa09f47b4833f007a0e02011c00300160a8c00c81dd00e2010c162802307c200dc5ec80691f9100de07280dd03e245a42d082e1065a1e2a011c043059a000c0058faf00d23e8200cc00300160eac00c8023006e3a5c37082cb066a3f1201bc0190046013400180370f42) (ReplayFast.packedGroup 2 0x80030026001c02f80850045000e00980010016190c1518007000602ac36386368003001414f8009052619fc000800d001e004406a80148003001433f8009053e001c0008ec9006a001c00c8ec8800300140ee82d1001219fc1498017006a0a4c00480050cfe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40954 : (runProg 6 (evenMask 217) (s40954,get4 s40954 0) p40954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h40 h82 h84 h86 h88 h96 h102 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s40954 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3296 127),Z6835,(R u1 Z3 1)⟩,⟨Z714,(R Z4267 u86 86),Z714,Z714⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5082 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),Z6040,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3528,(R Z6999 u118 118),(R Z162 u20 20)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z4542 u96 96),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R Z1894 u38 38),(R Z5376 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2738 113),Z6280,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3758,Z7297,(R u79 Z335 79)⟩,⟨Z1247,Z4758,Z1247,Z1247⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5666,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u106 Z2994 106),Z6496,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z556 79),Z3998,(R Z7586 u118 118),(R u79 Z556 79)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z4905 u86 86),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2348,Z5832,Z2348,Z2348⟩,⟨(R u127 Z3166 127),Z6691,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3352,Z6878,(R u65 Z27 65)⟩,⟨(R u15 Z732 15),(R Z4312 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5145 u96 96),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2575 113),Z6090,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z194,Z3595,Z7071,Z194⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4582,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z5410 u86 86),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u63 Z2814 63),Z6316,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z390,Z3800,Z7350,Z390⟩,⟨(R u26 Z1295 26),(R Z4797 u86 86),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u106 Z2181 106),(R Z5716 u96 96),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3050 127),Z6538,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z602,Z4042,(R Z7641 u118 118),Z602⟩,⟨Z1494,(R Z4950 u86 86),Z1494,Z1494⟩,⟨(R u102 Z2382 102),Z5865,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3219,Z6715,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3432,Z6919,(R u1 Z44 1)⟩,⟨(R u79 Z752 79),(R Z4428 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1809,Z5180,Z1809,Z1809⟩,⟨Z2645,Z6126,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z238 65),Z3644,Z7112,(R u65 Z238 65)⟩,⟨(R u18 Z1081 18),Z4698,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2029,Z5504,Z2029,Z2029⟩,⟨(R u40 Z2862 40),Z6410,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u65 Z446 65),Z3859,Z7428,(R u65 Z446 65)⟩,⟨Z1343,(R Z4853 u96 96),Z1343,Z1343⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5750 u96 96),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R Z3096 u44 44),Z6572,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z646 79),Z4100,(R Z7687 u118 118),(R u79 Z646 79)⟩,⟨(R u26 Z1511 26),(R Z5011 u96 96),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5958,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3244 63),Z6744,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3465,Z6960,(R u1 Z103 1)⟩,⟨(R u79 Z785 79),Z4476,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1834,(R Z5348 u86 86),Z1834,Z1834⟩,⟨(R u84 Z2686 84),(R Z6162 u118 118),(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R u102 Z286 102),Z3694,Z7136,(R u102 Z286 102)⟩,⟨(R u88 Z1158 88),Z4732,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2083,Z5629,Z2083,Z2083⟩,⟨(R u113 Z2940 113),Z6456,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u106 Z503 106),Z3882,(R Z7459 u118 118),(R u106 Z503 106)⟩,⟨Z1393,Z4880,Z1393,Z1393⟩,⟨(R u108 Z2293 108),Z5782,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3124,Z6619,Z3124,Z3124⟩⟩,⟨⟨Z691,Z4152,Z7738,Z691⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),Z5045,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2515 49),Z6007,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),Z6806,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3318,Z6839,(R u1 Z8 1)⟩,⟨Z718,(R Z4276 u86 86),Z718,Z718⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5086 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),Z6054,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3540,(R Z7034 u118 118),(R Z167 u20 20)⟩,⟨(R u84 Z949 84),(R Z4550 u96 96),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u102 Z1900 102),(R Z5380 u86 86),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2745 113),Z6290,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3762,Z7321,(R u79 Z344 79)⟩,⟨Z1277,Z4765,Z1277,Z1277⟩,⟨(R u106 Z2169 106),Z5671,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z3005 106),Z6519,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z567,Z4010,(R Z7595 u118 118),Z567⟩,⟨Z1465,Z4916,Z1465,Z1465⟩,⟨Z2364,Z5836,Z2364,Z2364⟩,⟨Z3194,Z6699,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3372,Z6882,(R u65 Z31 65)⟩,⟨(R u15 Z739 15),(R Z4328 u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1782,Z5151,Z1782,Z1782⟩,⟨(R u49 Z2596 49),(R Z6095 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3616,(R Z7080 u118 118),(R u1 Z201 1)⟩,⟨Z1026,Z4634,Z1026,Z1026⟩,⟨Z1977,(R Z5414 u86 86),Z1977,Z1977⟩,⟨(R u127 Z2834 127),Z6338,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3814,Z7361,(R Z401 u104 104)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R Z4827 u96 96),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2203,(R Z5730 u96 96),Z2203,Z2203⟩,⟨(R u127 Z3061 127),Z6555,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4050,Z7649,(R u108 Z609 108)⟩,⟨Z1499,Z4983,Z1499,Z1499⟩,⟨(R u106 Z2386 106),Z5869,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3226,Z6721,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3439,Z6923,(R u65 Z65 65)⟩,⟨(R u79 Z757 79),Z4446,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1814,Z5187,Z1814,Z1814⟩,⟨(R Z2669 u20 20),Z6132,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z250,Z3651,Z7117,Z250⟩,⟨(R u18 Z1093 18),Z4708,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u40 Z2038 40),(R Z5600 u96 96),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u40 Z2873 40),Z6416,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u65 Z452 65),Z3863,Z7433,(R u65 Z452 65)⟩,⟨Z1364,(R Z4857 u96 96),Z1364,Z1364⟩,⟨(R u108 Z2274 108),Z5763,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3101,Z6588,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z657 79),Z4116,(R Z7695 u118 118),(R u79 Z657 79)⟩,⟨Z1515,Z5018,Z1515,Z1515⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5970,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),Z6764,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,Z6972,(R u65 Z117 65)⟩,⟨(R u79 Z791 79),Z4502,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1848,(R Z5353 u86 86),Z1848,Z1848⟩,⟨(R u84 Z2691 84),Z6167,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨Z300,Z3703,Z7149,Z300⟩,⟨(R u88 Z1165 88),Z4739,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2105 u42 42),Z5643,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2953 113),Z6472,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z517 15),Z3886,(R Z7484 u118 118),(R u15 Z517 15)⟩,⟨(R u26 Z1398 26),Z4890,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2302,Z5786,Z2302,Z2302⟩,⟨(R u63 Z3128 63),(R Z6624 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z695,Z4174,(R Z7766 u118 118),Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5049,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),Z6018,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),(R Z6816 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3322,(R Z6846 u118 118),(R u65 Z19 65)⟩,⟨Z722,(R Z4294 u86 86),Z722,Z722⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5127 u96 96),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2546 49),Z6063,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3572,Z7055,(R u84 Z179 84)⟩,⟨Z969,Z4570,Z969,Z969⟩,⟨(R u102 Z1907 102),(R Z5394 u86 86),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2768,Z6302,Z2768,Z2768⟩⟩,⟨⟨(R u40 Z357 40),Z3767,Z7332,(R u40 Z357 40)⟩,⟨(R Z1285 u90 90),(R Z4786 u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5694,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u63 Z3019 63),(R Z6526 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4020,(R Z7630 u118 118),(R Z588 u44 44)⟩,⟨Z1471,Z4920,Z1471,Z1471⟩,⟨(R (R Z2373 u38 38) u42 42),Z5856,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3199,(R Z6704 u118 118),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3395,Z6888,(R u1 Z36 1)⟩,⟨(R u79 Z744 79),Z4338,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1787,Z5155,Z1787,Z1787⟩,⟨(R u49 Z2610 49),Z6100,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3620,Z7097,(R u1 Z213 1)⟩,⟨Z1063,Z4648,Z1063,Z1063⟩,⟨Z2003,(R Z5454 u96 96),Z2003,Z2003⟩,⟨(R u127 Z2846 127),(R Z6343 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z421 1),Z3826,Z7411,(R u1 Z421 1)⟩,⟨(R u26 (R u18 Z1303 18) 26),Z4834,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R Z2214 u44 44),(R Z5740 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3071,Z6560,Z3071,Z3071⟩⟩,⟨⟨Z618,Z4070,(R Z7658 u118 118),Z618⟩,⟨Z1503,Z4989,Z1503,Z1503⟩,⟨Z2390,Z5882,Z2390,Z2390⟩,⟨(R u63 Z3232 63),(R Z6729 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3454,Z6931,(R Z87 u82 82)⟩,⟨(R u15 Z761 15),Z4458,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1819 40),Z5192,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2673 u20 20),Z6140,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R Z270 u38 38),Z3666,Z7122,(R Z270 u38 38)⟩,⟨Z1129,Z4714,Z1129,Z1129⟩,⟨(R u40 Z2048 40),(R Z5607 u96 96),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u88 Z2903 88),Z6440,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u26 Z471 26),Z3873,Z7440,(R u26 Z471 26)⟩,⟨Z1371,Z4863,Z1371,Z1371⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5767,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3109 108),(R Z6594 u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z669,(R Z4126 u86 86),Z7709,Z669⟩,⟨(R u26 Z1519 26),Z5031,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2477 u44 44),Z5984,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3254 127),(R Z6777 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,(R Z6980 u118 118),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4516 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 Z1858 108),(R (R Z5363 u86 86) u96 96),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2700,Z6244,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z314 15),Z3724,Z7167,(R u15 Z314 15)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4745,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u106 Z2110 106),Z5650,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2961,Z6484,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z531 15),Z3959,Z7567,(R u15 Z531 15)⟩,⟨(R u26 Z1406 26),Z4895,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2326,Z5824,Z2326,Z2326⟩,⟨(R u127 Z3151 127),Z6660,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z705,Z4184,(R Z7794 u118 118),Z705⟩,⟨(R Z1627 u24 24),Z5053,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2529 113),(R Z6023 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3271 63),Z6820,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,Z6853,(R u65 Z23 65)⟩,⟨(R u15 Z728 15),(R Z4304 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5138 u96 96),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6070,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩⟩,⟨⟨Z185,Z3589,Z7065,Z185⟩,⟨(R u84 Z1004 84),Z4576,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1959 102),(R Z5405 u86 86),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2777 u38 38),Z6310,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u40 Z368 40),Z3793,(R Z7341 u118 118),(R u40 Z368 40)⟩,⟨(R u26 Z1291 26),(R Z4791 u86 86),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5712 u96 96),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3035 63),Z6532,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z593,Z4034,Z7634,Z593⟩,⟨Z1481,(R Z4944 u86 86),Z1481,Z1481⟩,⟨Z2377,Z5860,Z2377,Z2377⟩,⟨Z3203,(R Z6710 u118 118),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3415,Z6898,(R u1 Z40 1)⟩,⟨(R u79 Z748 79),Z4358,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1797,Z5169,Z1797,Z1797⟩,⟨(R u113 Z2624 113),Z6112,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3637,Z7107,(R u65 Z227 65)⟩,⟨(R Z1071 u86 86),Z4688,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2024 u104 104),Z5471,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2852 127),Z6348,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3847,Z7423,(R u65 Z434 65)⟩,⟨(R u26 Z1307 26),Z4845,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u108 Z2224 108),(R Z5746 u96 96),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3092 u44 44),Z6566,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z632 15),Z4082,(R Z7683 u118 118),(R u15 Z632 15)⟩,⟨(R u26 Z1507 26),(R Z5004 u96 96),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u102 Z2394 102),Z5942,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3237 63),Z6736,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,Z6937,(R u1 Z91 1)⟩,⟨(R u15 Z765 15),Z4468,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u40 Z1825 40),(R Z5340 u86 86),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u84 Z2682 84),Z6156,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨Z275,Z3689,Z7127,Z275⟩,⟨(R Z1151 u24 24),Z4722,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 (R Z2052 u38 38) 40),Z5614,(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨(R u49 Z2921 49),Z6448,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u106 Z492 106),Z3878,Z7444,(R u106 Z492 106)⟩,⟨Z1388,Z4867,Z1388,Z1388⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5778,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u108 Z3114 108),Z6600,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z686,Z4142,Z7729,Z686⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z5035,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R Z2504 u104 104),Z5994,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3258 127),Z6784,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z141,Z3517,(R Z6990 u118 118),Z141⟩,⟨Z917,(R Z4534 u96 96),Z917,Z917⟩,⟨(R Z1867 u104 104),(R (R Z5370 u86 86) u96 96),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2707 49),Z6256,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3745,Z7171,(R u15 Z320 15)⟩,⟨Z1235,Z4749,Z1235,Z1235⟩,⟨(R u106 Z2116 106),(R Z5659 u96 96),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2976,Z6491,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z545 79),Z3980,Z7577,(R u79 Z545 79)⟩,⟨(R u84 Z1428 84),Z4900,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2343,Z5828,Z2343,Z2343⟩,⟨(R u127 Z3162 127),(R Z6668 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z709,(R Z4262 u86 86),(R Z7815 u118 118),Z709⟩,⟨(R Z1631 u24 24),(R Z5076 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2533 113),Z6028,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3291 127),Z6828,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3298 127),Z6836,(R u1 Z4 1)⟩,⟨Z715,(R (R Z4270 u86 86) u96 96),Z715,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5083 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),Z6042,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z163,Z3531,(R Z7007 u118 118),Z163⟩,⟨(R (R Z941 u17 17) u20 20),(R Z4544 u96 96),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R Z1896 u38 38),(R Z5377 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2739 113),Z6284,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3759,Z7304,(R u79 Z340 79)⟩,⟨(R Z1261 u17 17),Z4760,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5668,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u106 Z2997 106),Z6500,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z557 79),Z4002,Z7587,(R u79 Z557 79)⟩,⟨Z1447,(R Z4910 u96 96),Z1447,Z1447⟩,⟨Z2351,Z5833,Z2351,Z2351⟩,⟨Z3175,Z6692,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3353,(R Z6879 u118 118),(R u65 Z28 65)⟩,⟨(R u15 Z734 15),Z4318,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1765,(R Z5146 u96 96),Z1765,Z1765⟩,⟨(R (R Z2593 u82 82) u118 118),Z6091,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨(R u1 Z195 1),Z3613,Z7072,(R u1 Z195 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4586,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z5411 u86 86),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u63 Z2815 63),Z6318,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u88 Z391 88),Z3810,(R Z7351 u118 118),(R u88 Z391 88)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z4798 u86 86),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨(R u106 Z2182 106),(R Z5726 u96 96),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3051 127),Z6539,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4044,Z7642,(R u108 Z604 108)⟩,⟨Z1495,(R Z4951 u86 86),Z1495,Z1495⟩,⟨(R u102 Z2383 102),Z5866,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3222,Z6716,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3433,Z6920,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u79 Z753 79),Z4430,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1810,Z5181,Z1810,Z1810⟩,⟨Z2647,Z6128,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z239 65),Z3645,Z7114,(R u65 Z239 65)⟩,⟨(R u18 Z1082 18),Z4702,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u40 Z2035 40),Z5506,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u40 Z2865 40),Z6411,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u65 Z447 65),Z3860,Z7430,(R u65 Z447 65)⟩,⟨Z1349,(R Z4854 u96 96),Z1349,Z1349⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5751 u96 96),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R Z3097 u44 44),Z6579,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z647 79),Z4108,Z7688,(R u79 Z647 79)⟩,⟨(R u26 Z1512 26),Z5013,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5959,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),Z6745,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3467,Z6968,(R u1 Z104 1)⟩,⟨(R u79 Z786 79),Z4482,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 Z1837 40),(R Z5349 u86 86),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u84 Z2688 84),(R Z6163 u118 118),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u102 Z288 102),Z3696,Z7142,(R u102 Z288 102)⟩,⟨(R u88 Z1159 88),Z4733,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2095,Z5630,Z2095,Z2095⟩,⟨(R u113 Z2943 113),Z6460,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z506 u90 90),Z3883,Z7465,(R Z506 u90 90)⟩,⟨Z1394,Z4881,Z1394,Z1394⟩,⟨Z2295,Z5783,Z2295,Z2295⟩,⟨(R u63 Z3125 63),Z6620,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z692,Z4158,(R Z7739 u118 118),Z692⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5046,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2516 49),Z6008,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3264,Z6807,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3319,Z6840,(R u1 Z9 1)⟩,⟨Z719,(R Z4282 u86 86),Z719,Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5087 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),Z6056,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3542,Z7035,(R u84 Z173 84)⟩,⟨(R u84 Z950 84),(R Z4552 u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1901 102),(R Z5381 u86 86),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2750 u118 118),Z6291,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z346 79),Z3763,Z7322,(R u79 Z346 79)⟩,⟨Z1280,Z4766,Z1280,Z1280⟩,⟨(R u106 Z2170 106),Z5681,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3008 106),Z6520,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z576,Z4011,Z7596,Z576⟩,⟨Z1467,Z4917,Z1467,Z1467⟩,⟨(R (R Z2369 u38 38) u42 42),Z5853,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3195,Z6700,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,(R Z6883 u118 118),(R u65 Z32 65)⟩,⟨(R u15 Z741 15),Z4330,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1783,Z5152,Z1783,Z1783⟩,⟨(R u49 Z2597 49),(R Z6096 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3617,Z7081,(R u1 Z206 1)⟩,⟨Z1038,Z4636,Z1038,Z1038⟩,⟨(R u40 Z1978 40),(R Z5415 u86 86),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2837 127),Z6339,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z406,Z3816,(R Z7368 u118 118),Z406⟩,⟨(R u26 Z1300 26),Z4828,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2204,(R Z5731 u96 96),Z2204,Z2204⟩,⟨(R u127 Z3062 127),Z6556,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4058 u86 86),(R Z7650 u118 118),(R u108 Z610 108)⟩,⟨Z1500,Z4985,Z1500,Z1500⟩,⟨(R u106 Z2387 106),Z5870,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R Z3227 u118 118),Z6722,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3445,Z6924,(R u65 Z66 65)⟩,⟨Z758,Z4450,Z758,Z758⟩,⟨Z1815,Z5188,Z1815,Z1815⟩,⟨(R Z2670 u20 20),Z6135,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z255,Z3661,Z7118,Z255⟩,⟨(R u18 Z1094 18),Z4710,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u40 Z2039 40),(R Z5604 u96 96),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u40 Z2876 40),Z6418,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨Z455,Z3864,Z7434,Z455⟩,⟨Z1366,(R Z4858 u96 96),Z1366,Z1366⟩,⟨(R u108 Z2275 108),Z5764,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3105 108),Z6590,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4118,Z7696,(R u79 Z658 79)⟩,⟨Z1516,Z5019,Z1516,Z1516⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5972,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),Z6766,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3493,Z6973,(R u65 Z118 65)⟩,⟨(R u79 Z793 79),Z4506,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u108 Z1852 108),(R Z5359 u86 86),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u84 Z2692 84),Z6168,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R u15 Z302 15),Z3716,Z7151,(R u15 Z302 15)⟩,⟨Z1171,(R Z4740 u96 96),Z1171,Z1171⟩,⟨(R Z2107 u42 42),Z5647,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2955 113),Z6480,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3903,(R Z7486 u118 118),(R u15 Z518 15)⟩,⟨Z1400,Z4891,Z1400,Z1400⟩,⟨Z2314,Z5787,Z2314,Z2314⟩,⟨(R u63 Z3137 63),Z6627,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z697,Z4176,Z7767,Z697⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5050,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),Z6019,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),Z6817,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3323,Z6847,(R u65 Z20 65)⟩,⟨Z723,(R Z4298 u86 86),Z723,Z723⟩,⟨(R Z1735 u38 38),Z5128,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2547 49),Z6064,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3574,Z7056,(R u84 Z181 84)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4572,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1923,(R Z5395 u86 86),Z1923,Z1923⟩,⟨Z2771,Z6304,Z2771,Z2771⟩⟩,⟨⟨(R u40 Z360 40),Z3769,Z7333,(R u40 Z360 40)⟩,⟨(R Z1286 u90 90),(R Z4787 u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5703,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u63 Z3023 63),(R Z6528 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4026,Z7631,(R Z589 u44 44)⟩,⟨Z1478,(R Z4939 u86 86),Z1478,Z1478⟩,⟨(R (R Z2374 u38 38) u42 42),Z5857,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3200,Z6706,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3397,Z6889,(R u1 Z37 1)⟩,⟨(R u79 Z745 79),Z4346,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1788,Z5156,Z1788,Z1788⟩,⟨(R u113 Z2621 113),Z6106,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3632,Z7104,(R u65 Z221 65)⟩,⟨Z1064,Z4678,Z1064,Z1064⟩,⟨Z2015,Z5465,Z2015,Z2015⟩,⟨(R u127 Z2847 127),(R Z6344 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3829,Z7412,(R u1 Z423 1)⟩,⟨(R u26 Z1304 26),Z4836,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u108 Z2217 108),(R Z5743 u96 96),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3073,(R Z6562 u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z621 15),Z4072,Z7659,(R u15 Z621 15)⟩,⟨Z1504,Z4990,Z1504,Z1504⟩,⟨(R u106 (R u102 Z2391 102) 106),Z5890,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3233 63),Z6730,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z88,Z3455,Z6934,Z88⟩,⟨(R u15 Z762 15),Z4460,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1821,(R Z5315 u86 86),Z1821,Z1821⟩,⟨Z2678,Z6147,Z2678,Z2678⟩⟩,⟨⟨(R Z271 u38 38),Z3668,Z7124,(R Z271 u38 38)⟩,⟨Z1141,Z4716,Z1141,Z1141⟩,⟨(R u40 Z2049 40),Z5609,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6442 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R Z481 u42 42),Z3874,Z7441,(R Z481 u42 42)⟩,⟨Z1377,Z4864,Z1377,Z1377⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5774,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3110,(R Z6595 u118 118),Z3110,Z3110⟩⟩,⟨⟨Z671,(R Z4128 u86 86),(R Z7710 u118 118),Z671⟩,⟨Z1520,Z5032,Z1520,Z1520⟩,⟨(R u108 Z2492 108),Z5990,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3255 127),Z6781,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3500,Z6981,(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4522 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 Z1859 108),(R (R Z5365 u86 86) u96 96),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2701 49),Z6246,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3735,(R Z7168 u118 118),(R u15 Z315 15)⟩,⟨(R u88 Z1218 88),Z4746,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2112 106),Z5652,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2965,(R Z6486 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z539 79),Z3974,Z7568,(R u79 Z539 79)⟩,⟨(R u26 Z1407 26),Z4896,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2329,Z5825,Z2329,Z2329⟩,⟨(R u127 Z3152 127),Z6663,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z706,Z4186,Z7795,Z706⟩,⟨(R Z1628 u24 24),Z5054,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2530 113),(R Z6024 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3272 63),Z6821,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3327,(R Z6854 u118 118),(R u65 Z24 65)⟩,⟨(R u15 Z729 15),(R Z4306 u86 86),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u102 Z1750 102),(R Z5140 u96 96),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6079,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3591,(R Z7066 u118 118),(R u84 Z186 84)⟩,⟨(R u84 Z1006 84),Z4578,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u102 Z1968 102),(R Z5406 u86 86),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2778 u38 38),Z6311,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z374 u24 24),Z3794,Z7342,(R Z374 u24 24)⟩,⟨(R u26 Z1292 26),(R Z4794 u86 86),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5713 u96 96),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3037 63),Z6534,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4036,Z7635,(R u108 Z595 108)⟩,⟨Z1482,(R Z4947 u86 86),Z1482,Z1482⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5861,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3210,(R Z6711 u118 118),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3417,(R Z6899 u118 118),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u79 Z749 79),Z4362,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1798,Z5170,Z1798,Z1798⟩,⟨(R u113 Z2632 113),Z6120,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3639,Z7108,(R u65 Z232 65)⟩,⟨(R Z1072 u86 86),Z4692,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2025 u104 104),Z5472,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2855,Z6404,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z437 65),Z3848,Z7424,(R u65 Z437 65)⟩,⟨(R u26 (R u18 Z1308 18) 26),Z4847,(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R u108 Z2225 108),(R Z5747 u96 96),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3093,Z6567,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z634 15),Z4084,Z7684,(R u15 Z634 15)⟩,⟨Z1508,(R Z5008 u96 96),Z1508,Z1508⟩,⟨Z2401,Z5943,Z2401,Z2401⟩,⟨(R u63 Z3238 63),Z6737,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3462,Z6943,(R u1 Z92 1)⟩,⟨(R u15 Z766 15),(R Z4470 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1828,(R (R Z5341 u86 86) u96 96),Z1828,Z1828⟩,⟨(R u84 Z2683 84),Z6158,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u102 Z277 102),Z3690,Z7128,(R u102 Z277 102)⟩,⟨(R Z1153 u24 24),Z4724,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 (R Z2053 u38 38) 40),Z5615,(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R u49 Z2926 49),Z6450,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z496,Z3879,Z7450,Z496⟩,⟨Z1389,Z4877,Z1389,Z1389⟩,⟨(R u108 Z2285 108),Z5779,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u108 Z3116 108),Z6615,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z688,(R Z4146 u96 96),(R Z7730 u118 118),Z688⟩,⟨(R (R Z1549 u90 90) u96 96),Z5042,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2509 49),Z5996,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3259 127),Z6789,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z146,Z3521,Z6991,Z146⟩,⟨Z934,(R Z4536 u96 96),Z934,Z934⟩,⟨Z1871,(R (R Z5371 u86 86) u96 96),Z1871,Z1871⟩,⟨(R u49 Z2712 49),Z6260,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3746,(R Z7172 u118 118),(R u79 Z328 79)⟩,⟨(R u26 Z1236 26),Z4750,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2121,(R Z5660 u96 96),Z2121,Z2121⟩,⟨(R u26 Z2978 26),Z6492,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z550 79),(R Z3986 u86 86),Z7578,(R u79 Z550 79)⟩,⟨(R u84 Z1429 84),Z4901,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2344,Z5829,Z2344,Z2344⟩,⟨(R u127 Z3163 127),Z6671,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z711,(R Z4263 u86 86),Z7816,Z711⟩,⟨Z1659,(R (R Z5077 u86 86) u96 96),Z1659,Z1659⟩,⟨(R u113 Z2534 113),Z6030,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),Z6829,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3316 u96 96),(R Z6837 u118 118),(R u1 Z5 1)⟩,⟨Z716,(R (R Z4272 u86 86) u96 96),Z716,Z716⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5084 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),Z6044,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3536,Z7013,(R Z164 u20 20)⟩,⟨(R Z943 u17 17),(R Z4546 u96 96),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z1897,(R Z5378 u86 86),Z1897,Z1897⟩,⟨(R u113 Z2743 113),(R Z6287 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3760,(R Z7305 u118 118),(R u79 Z341 79)⟩,⟨Z1273,Z4762,Z1273,Z1273⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5669,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3002,Z6504,Z3002,Z3002⟩⟩,⟨⟨Z562,(R Z4006 u96 96),Z7593,Z562⟩,⟨Z1452,Z4911,Z1452,Z1452⟩,⟨Z2352,Z5834,Z2352,Z2352⟩,⟨Z3177,(R Z6695 u118 118),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,Z6880,(R u65 Z29 65)⟩,⟨(R u15 Z735 15),Z4322,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1770,(R Z5147 u96 96),Z1770,Z1770⟩,⟨Z2594,Z6092,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z199 1),Z3614,Z7078,(R u1 Z199 1)⟩,⟨Z1023,Z4587,Z1023,Z1023⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5412 u86 86),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u63 Z2820 63),Z6319,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u88 Z393 88),Z3811,Z7352,(R u88 Z393 88)⟩,⟨(R u26 (R u18 Z1297 18) 26),Z4803,(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨(R u106 Z2187 106),(R Z5728 u96 96),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3056 127),Z6547,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4046,Z7643,(R u108 Z606 108)⟩,⟨Z1496,(R Z4980 u96 96),Z1496,Z1496⟩,⟨Z2384,Z5867,Z2384,Z2384⟩,⟨(R Z3224 u118 118),Z6719,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3434,Z6921,(R u65 Z62 65)⟩,⟨(R u79 Z754 79),Z4432,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1812,Z5184,Z1812,Z1812⟩,⟨Z2664,Z6130,Z2664,Z2664⟩⟩,⟨⟨Z244,Z3647,Z7115,Z244⟩,⟨(R u18 Z1083 18),Z4704,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u40 Z2036 40),Z5588,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2870,Z6412,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z449 65),Z3861,Z7431,(R u65 Z449 65)⟩,⟨Z1355,(R Z4855 u96 96),Z1355,Z1355⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5752 u96 96),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3099,Z6580,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z648 79),Z4112,Z7693,(R u79 Z648 79)⟩,⟨(R u26 Z1513 26),Z5016,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5960,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3248 127),(R Z6746 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3488,Z6970,(R u65 Z115 65)⟩,⟨(R u79 Z788 79),Z4494,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 Z1846 108),(R Z5350 u86 86),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u84 Z2689 84),(R Z6164 u118 118),(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u102 Z291 102),Z3697,(R Z7143 u118 118),(R u102 Z291 102)⟩,⟨(R u88 Z1161 88),(R Z4735 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2096,Z5639,Z2096,Z2096⟩,⟨(R u113 Z2947 113),Z6464,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z512,Z3884,Z7476,Z512⟩,⟨(R u26 Z1395 26),Z4882,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2300,Z5784,Z2300,Z2300⟩,⟨(R u63 Z3126 63),(R Z6622 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z693,Z4170,Z7745,Z693⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5047,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),Z6015,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),Z6808,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3320,Z6844,(R u1 Z12 1)⟩,⟨Z720,(R Z4290 u86 86),Z720,Z720⟩,⟨Z1712,Z5117,Z1712,Z1712⟩,⟨(R u49 Z2544 49),Z6058,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3559,(R Z7036 u118 118),(R u84 Z175 84)⟩,⟨(R u84 Z951 84),Z4558,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u102 Z1905 102),(R Z5392 u86 86),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2757,Z6292,Z2757,Z2757⟩⟩,⟨⟨Z349,Z3764,(R Z7330 u118 118),Z349⟩,⟨(R Z1282 u90 90),Z4767,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2171 106),Z5683,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3013 u90 90),Z6522,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z579,Z4012,Z7604,Z579⟩,⟨Z1469,Z4918,Z1469,Z1469⟩,⟨(R (R Z2370 u38 38) u42 42),Z5854,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3196,(R Z6702 u118 118),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3378,Z6885,(R u65 Z34 65)⟩,⟨(R u79 Z742 79),Z4331,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1785,Z5153,Z1785,Z1785⟩,⟨(R u49 Z2598 49),Z6098,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3618,Z7095,(R u1 Z211 1)⟩,⟨(R Z1046 u17 17),Z4638,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u40 Z1980 40),(R Z5416 u86 86),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u127 Z2840 127),Z6340,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3817,(R Z7395 u118 118),(R u1 Z414 1)⟩,⟨(R u26 Z1301 26),Z4832,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2211 u44 44),(R Z5738 u96 96),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3063 127),Z6558,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4060 u86 86),Z7651,(R u108 Z611 108)⟩,⟨(R u26 Z1501 26),Z4987,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u102 Z2388 102),Z5871,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R Z3228 u118 118),Z6727,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3451,Z6929,(R u65 Z68 65)⟩,⟨(R u15 Z759 15),Z4454,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1817,Z5190,Z1817,Z1817⟩,⟨(R Z2671 u20 20),Z6136,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z261,Z3663,Z7119,Z261⟩,⟨(R u18 Z1095 18),Z4711,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u40 Z2040 40),(R Z5605 u96 96),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z2881 u24 24),Z6436,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z459,Z3866,Z7436,Z459⟩,⟨Z1369,Z4860,Z1369,Z1369⟩,⟨(R u108 Z2278 108),Z5765,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3107 108),Z6591,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4119,Z7702,(R u79 Z659 79)⟩,⟨(R u26 Z1517 26),Z5020,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2454,Z5980,Z2454,Z2454⟩,⟨(R u127 Z3252 127),Z6767,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,Z6978,(R u65 Z126 65)⟩,⟨(R Z810 u96 96),Z4510,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u108 Z1853 108),(R Z5360 u86 86),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u84 Z2693 84),Z6236,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u15 Z308 15),Z3719,Z7160,(R u15 Z308 15)⟩,⟨Z1181,Z4741,Z1181,Z1181⟩,⟨(R Z2108 u42 42),Z5648,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2956 113),Z6482,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z519 15),(R Z3911 u86 86),Z7487,(R u15 Z519 15)⟩,⟨Z1401,Z4893,Z1401,Z1401⟩,⟨Z2318,Z5788,Z2318,Z2318⟩,⟨(R u63 Z3139 63),Z6628,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z702,Z4178,(R Z7768 u118 118),Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5051,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),Z6020,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),Z6818,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3324,Z6848,(R u65 Z21 65)⟩,⟨(R u15 Z726 15),(R Z4300 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1736 u42 42),Z5134,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6066,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3575,Z7057,(R u84 Z183 84)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4574,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u102 Z1955 102),(R Z5396 u86 86),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2774 u38 38),Z6306,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z364,Z3771,Z7334,Z364⟩,⟨Z1287,(R (R Z4788 u86 86) u96 96),Z1287,Z1287⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5705,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u63 Z3024 63),Z6530,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4030,(R Z7632 u118 118),(R Z590 u44 44)⟩,⟨Z1479,(R (R Z4941 u86 86) u96 96),Z1479,Z1479⟩,⟨(R u106 Z2375 106),Z5858,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3201,Z6707,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3412,Z6890,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u79 Z746 79),Z4350,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1789,Z5167,Z1789,Z1789⟩,⟨(R u113 Z2622 113),Z6108,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3633,(R Z7105 u118 118),(R u65 Z225 65)⟩,⟨Z1065,Z4680,Z1065,Z1065⟩,⟨Z2016,Z5467,Z2016,Z2016⟩,⟨(R u127 Z2849 127),Z6346,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3830,Z7420,(R u1 Z424 1)⟩,⟨(R u26 (R u18 Z1305 18) 26),Z4837,(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R u108 Z2218 108),(R Z5744 u96 96),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3082,(R Z6563 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z622 15),(R Z4078 u96 96),Z7664,(R u15 Z622 15)⟩,⟨(R u26 Z1505 26),Z4998,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z5915,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3234 63),Z6732,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3456,Z6935,(R u1 Z89 1)⟩,⟨(R u15 Z763 15),Z4462,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1822,(R Z5317 u86 86),Z1822,Z1822⟩,⟨Z2679,Z6148,Z2679,Z2679⟩⟩,⟨⟨(R Z272 u38 38),Z3670,Z7125,(R Z272 u38 38)⟩,⟨Z1142,Z4718,Z1142,Z1142⟩,⟨(R u40 Z2050 40),Z5612,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2912,Z6446,Z2912,Z2912⟩⟩,⟨⟨Z486,Z3875,(R Z7442 u118 118),Z486⟩,⟨Z1381,Z4865,Z1381,Z1381⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5775,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u108 Z3111 108),(R Z6596 u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z678,Z4130,Z7727,Z678⟩,⟨Z1536,Z5033,Z1536,Z1536⟩,⟨(R u108 Z2493 108),Z5991,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3256 127),Z6782,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3505,Z6982,(R u65 Z130 65)⟩,⟨(R u26 (R u18 Z882 18) 26),(R Z4524 u96 96),(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨Z1860,(R (R Z5367 u86 86) u96 96),Z1860,Z1860⟩,⟨(R u49 Z2705 49),Z6248,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3739,Z7169,(R u15 Z317 15)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4747,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u106 Z2113 106),(R Z5653 u96 96),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2966,(R Z6488 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z543 79),Z3976,Z7575,(R u79 Z543 79)⟩,⟨(R u26 Z1410 26),Z4898,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2339,Z5826,Z2339,Z2339⟩,⟨(R u127 Z3153 127),Z6664,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z707,Z4188,(R Z7796 u118 118),Z707⟩,⟨Z1629,Z5055,Z1629,Z1629⟩,⟨(R u113 Z2531 113),Z6026,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3273 63),Z6826,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,Z6855,(R u65 Z25 65)⟩,⟨(R u15 Z730 15),(R Z4308 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1751 102),(R Z5143 u96 96),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2569 113),Z6087,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3593,Z7067,(R u84 Z187 84)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4579,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z5408 u86 86),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R Z2779 u38 38),Z6312,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u88 Z382 88),Z3795,Z7343,(R u88 Z382 88)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R Z4795 u86 86),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨(R u106 Z2179 106),(R Z5714 u96 96),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3045 127),Z6535,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4038,Z7639,(R u108 Z600 108)⟩,⟨Z1490,(R Z4948 u86 86),Z1490,Z1490⟩,⟨(R u106 Z2380 106),Z5863,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3213,(R Z6712 u118 118),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3418,Z6900,(R u1 Z42 1)⟩,⟨(R u79 Z750 79),Z4366,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1800,Z5178,Z1800,Z1800⟩,⟨(R u113 Z2634 113),Z6122,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3641,Z7109,(R u65 Z233 65)⟩,⟨(R Z1074 u86 86),Z4694,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2027 u104 104),Z5486,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2859,Z6406,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z440 65),Z3854,Z7425,(R u65 Z440 65)⟩,⟨(R u26 Z1311 26),(R Z4849 u96 96),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2235,(R Z5748 u96 96),Z2235,Z2235⟩,⟨(R Z3094 u44 44),Z6568,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z643,Z4092,(R Z7685 u118 118),Z643⟩,⟨Z1509,(R Z5009 u96 96),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5954,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),Z6738,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,(R Z6944 u118 118),(R u1 Z100 1)⟩,⟨(R u15 Z767 15),(R Z4472 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 Z1830 40),(R Z5342 u86 86),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2684,Z6159,Z2684,Z2684⟩⟩,⟨⟨(R u102 Z282 102),Z3691,Z7134,(R u102 Z282 102)⟩,⟨(R Z1154 u24 24),Z4726,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 (R Z2054 u38 38) 40),Z5616,(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨(R u49 Z2929 49),Z6452,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u106 Z498 106),Z3880,(R Z7451 u118 118),(R u106 Z498 106)⟩,⟨Z1390,Z4878,Z1390,Z1390⟩,⟨(R u108 Z2287 108),Z5780,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u108 Z3117 108),Z6616,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z689,(R Z4148 u96 96),Z7731,Z689⟩,⟨(R (R Z1550 u86 86) u96 96),Z5043,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2510 49),Z5998,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),Z6790,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z152,Z3524,Z6992,Z152⟩,⟨(R (R Z938 u17 17) u20 20),(R Z4538 u96 96),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R Z1892 u38 38),(R (R Z5372 u86 86) u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2717 49),Z6264,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3747,Z7295,(R u79 Z331 79)⟩,⟨(R u26 Z1238 26),(R Z4752 u86 86),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2128,(R Z5662 u96 96),Z2128,Z2128⟩,⟨(R Z2986 u42 42),Z6494,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z551 79),(R Z3987 u86 86),Z7584,(R u79 Z551 79)⟩,⟨Z1430,Z4902,Z1430,Z1430⟩,⟨Z2345,Z5830,Z2345,Z2345⟩,⟨(R u127 Z3164 127),Z6672,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z712,(R Z4264 u86 86),(R Z7852 u118 118),Z712⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5078 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),Z6031,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3293 127),Z6830,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3317,Z6838,(R u1 Z7 1)⟩,⟨Z717,(R Z4274 u86 86),Z717,Z717⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5085 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,Z6050,Z2541,Z2541⟩⟩,⟨⟨(R Z165 u20 20),Z3538,Z7031,(R Z165 u20 20)⟩,⟨(R u84 Z948 84),(R Z4548 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1899 102),(R Z5379 u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2744 113),(R Z6288 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3761,Z7306,(R u79 Z343 79)⟩,⟨Z1274,Z4764,Z1274,Z1274⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5670,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u106 Z3003 106),Z6512,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z565,(R Z4008 u96 96),Z7594,Z565⟩,⟨Z1464,Z4913,Z1464,Z1464⟩,⟨Z2358,Z5835,Z2358,Z2358⟩,⟨Z3191,(R Z6696 u118 118),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,(R Z6881 u118 118),(R u65 Z30 65)⟩,⟨(R u15 Z737 15),(R Z4326 u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1773,Z5149,Z1773,Z1773⟩,⟨(R u49 Z2595 49),(R Z6094 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3615,Z7079,(R u1 Z200 1)⟩,⟨Z1025,Z4588,Z1025,Z1025⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z5413 u86 86),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u63 Z2826 63),Z6336,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u88 Z396 88),Z3813,(R Z7360 u118 118),(R u88 Z396 88)⟩,⟨(R u26 Z1298 26),Z4811,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2189,(R Z5729 u96 96),Z2189,Z2189⟩,⟨(R u127 Z3057 127),Z6548,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4048,Z7648,(R u108 Z607 108)⟩,⟨Z1497,Z4981,Z1497,Z1497⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5868,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R Z3225 u118 118),Z6720,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3437,Z6922,(R u65 Z63 65)⟩,⟨(R u79 Z755 79),Z4438,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1813,Z5185,Z1813,Z1813⟩,⟨Z2668,Z6131,Z2668,Z2668⟩⟩,⟨⟨Z247,Z3649,(R Z7116 u118 118),Z247⟩,⟨Z1086,Z4706,Z1086,Z1086⟩,⟨(R u40 Z2037 40),(R Z5598 u96 96),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u40 Z2871 40),Z6414,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u65 Z450 65),Z3862,(R Z7432 u118 118),(R u65 Z450 65)⟩,⟨Z1356,(R Z4856 u96 96),Z1356,Z1356⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5762,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u108 Z3100 108),Z6587,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4114,Z7694,(R u79 Z656 79)⟩,⟨Z1514,Z5017,Z1514,Z1514⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5968,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),Z6747,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,Z6971,(R u65 Z116 65)⟩,⟨(R u79 Z789 79),Z4498,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1847,(R (R Z5352 u86 86) u96 96),Z1847,Z1847⟩,⟨Z2690,Z6166,Z2690,Z2690⟩⟩,⟨⟨(R Z294 u86 86),Z3701,Z7144,(R Z294 u86 86)⟩,⟨(R u88 Z1162 88),Z4738,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2104 u42 42),Z5640,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2952 113),Z6471,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z513 15),Z3885,Z7483,(R u15 Z513 15)⟩,⟨(R u26 Z1397 26),Z4889,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2301,Z5785,Z2301,Z2301⟩,⟨(R u63 Z3127 63),(R Z6623 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z694,Z4172,Z7765,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5048,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6016,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3266 63),Z6815,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3321,Z6845,(R (R u1 Z18 1) u17 17)⟩,⟨Z721,(R Z4292 u86 86),Z721,Z721⟩,⟨(R (R Z1733 u38 38) u42 42),Z5125,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6062,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3566,Z7053,(R u84 Z177 84)⟩,⟨(R u84 Z952 84),Z4560,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1906 102),(R Z5393 u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2762,Z6298,Z2762,Z2762⟩⟩,⟨⟨Z353,Z3765,Z7331,Z353⟩,⟨(R Z1283 u90 90),(R Z4784 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2172 106),Z5685,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3018,Z6524,Z3018,Z3018⟩⟩,⟨⟨Z586,Z4018,Z7611,Z586⟩,⟨Z1470,Z4919,Z1470,Z1470⟩,⟨(R Z2372 u38 38),Z5855,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3197,(R Z6703 u118 118),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z35,Z3380,Z6886,Z35⟩,⟨(R u79 Z743 79),Z4332,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1786,Z5154,Z1786,Z1786⟩,⟨(R u49 Z2606 49),Z6099,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3619,Z7096,(R u1 Z212 1)⟩,⟨(R Z1048 u17 17),Z4640,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u40 Z1983 40),(R Z5417 u86 86),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z2841 127),(R Z6342 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3823,(R Z7397 u118 118),(R u1 Z415 1)⟩,⟨(R u26 (R u18 Z1302 18) 26),Z4833,(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R Z2212 u44 44),(R Z5739 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3068,Z6559,Z3068,Z3068⟩⟩,⟨⟨Z612,Z4062,Z7657,Z612⟩,⟨Z1502,Z4988,Z1502,Z1502⟩,⟨(R u102 Z2389 102),Z5872,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R Z3229 u118 118),Z6728,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3452,(R Z6930 u118 118),(R u65 Z70 65)⟩,⟨(R u15 Z760 15),Z4456,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1818,Z5191,Z1818,Z1818⟩,⟨(R Z2672 u20 20),Z6139,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R Z269 u38 38),Z3665,Z7120,(R Z269 u38 38)⟩,⟨(R Z1100 u24 24),Z4712,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u40 Z2047 40),(R Z5606 u96 96),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u88 Z2892 88),Z6438,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u26 Z462 26),Z3868,Z7438,(R u26 Z462 26)⟩,⟨Z1370,Z4862,Z1370,Z1370⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5766,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3108,Z6592,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z660 79),Z4120,(R Z7703 u118 118),(R u79 Z660 79)⟩,⟨(R u26 Z1518 26),Z5030,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u40 Z2468 40),Z5982,(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u127 Z3253 127),Z6768,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,Z6979,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4514 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1854,(R Z5362 u86 86),Z1854,Z1854⟩,⟨Z2694,Z6242,Z2694,Z2694⟩⟩,⟨⟨(R u15 Z309 15),Z3722,Z7162,(R u15 Z309 15)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4743,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2109,Z5649,Z2109,Z2109⟩,⟨(R u113 Z2958 113),Z6483,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3927,(R Z7488 u118 118),(R u15 Z524 15)⟩,⟨Z1404,Z4894,Z1404,Z1404⟩,⟨Z2319,Z5823,Z2319,Z2319⟩,⟨(R u63 Z3140 63),Z6659,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z703,Z4182,Z7791,Z703⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5052,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),(R Z6022 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3270 63),Z6819,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,Z6852,(R u65 Z22 65)⟩,⟨(R u15 Z727 15),(R Z4302 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5135,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2549 49),Z6068,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3578,Z7058,(R u84 Z184 84)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4575,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u102 Z1957 102),(R Z5404 u86 86),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2776 u38 38),Z6308,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u40 Z366 40),Z3773,Z7340,(R u40 Z366 40)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R Z4789 u86 86),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5709 u96 96),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3025 63),Z6531,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4032,Z7633,(R Z591 u44 44)⟩,⟨Z1480,(R Z4942 u86 86),Z1480,Z1480⟩,⟨(R u102 Z2376 102),Z5859,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3202,Z6708,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3413,Z6891,(R u1 Z39 1)⟩,⟨(R u79 Z747 79),Z4354,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1796,Z5168,Z1796,Z1796⟩,⟨(R u113 Z2623 113),Z6110,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3635,Z7106,(R u65 Z226 65)⟩,⟨(R Z1070 u86 86),Z4684,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2019,Z5469,Z2019,Z2019⟩,⟨(R u127 Z2850 127),Z6347,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3832,Z7422,(R u1 Z426 1)⟩,⟨(R u26 (R u18 Z1306 18) 26),Z4839,(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨(R u108 Z2223 108),(R Z5745 u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3086,(R Z6564 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z630 15),(R Z4080 u96 96),Z7666,(R u15 Z630 15)⟩,⟨(R u26 Z1506 26),(R Z5002 u96 96),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u106 Z2393 106),Z5918,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3235 63),Z6735,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3458,Z6936,(R u1 Z90 1)⟩,⟨(R u15 Z764 15),Z4466,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z1824 40),(R Z5323 u86 86),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u84 Z2680 84),Z6155,(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨(R Z273 u38 38),Z3686,(R Z7126 u118 118),(R Z273 u38 38)⟩,⟨(R Z1150 u24 24),Z4720,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u40 (R Z2051 u38 38) 40),Z5613,(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨(R u49 Z2920 49),Z6447,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u106 Z489 106),Z3876,Z7443,(R u106 Z489 106)⟩,⟨Z1382,Z4866,Z1382,Z1382⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5776,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u108 Z3113 108),Z6599,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z684,Z4138,(R Z7728 u118 118),Z684⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z5034,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u108 Z2499 108),Z5992,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u127 Z3257 127),Z6783,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z139,Z3506,Z6989,Z139⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),(R Z4532 u96 96),(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R u108 Z1864 108),(R (R Z5369 u86 86) u96 96),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2706 49),Z6252,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3743,(R Z7170 u118 118),(R u15 Z318 15)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4748,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 Z2115 106),(R Z5658 u96 96),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u26 Z2969 26),Z6490,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u79 Z544 79),Z3978,(R Z7576 u118 118),(R u79 Z544 79)⟩,⟨Z1413,Z4899,Z1413,Z1413⟩,⟨Z2342,Z5827,Z2342,Z2342⟩,⟨(R u127 Z3154 127),(R Z6667 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z708,(R Z4254 u86 86),Z7812,Z708⟩,⟨(R Z1630 u24 24),Z5056,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2532 113),Z6027,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3274 63),(R Z6827 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,Z6860,(R u65 Z26 65)⟩,⟨(R u15 Z731 15),(R Z4310 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5144 u96 96),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2570 113),Z6088,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z189,Z3594,Z7070,Z189⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4580,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5409 u86 86),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2806,Z6314,Z2806,Z2806⟩⟩,⟨⟨(R u88 Z385 88),Z3799,Z7349,(R u88 Z385 88)⟩,⟨(R u26 Z1294 26),(R Z4796 u86 86),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u106 Z2180 106),(R Z5715 u96 96),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3049 127),Z6536,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4040,Z7640,(R u108 Z601 108)⟩,⟨Z1491,(R Z4949 u86 86),Z1491,Z1491⟩,⟨(R u106 Z2381 106),Z5864,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3216,Z6713,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3420,Z6917,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u79 Z751 79),(R Z4426 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1808,Z5179,Z1808,Z1808⟩,⟨(R u113 Z2636 113),Z6124,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3642,Z7110,(R u65 Z237 65)⟩,⟨Z1075,Z4696,Z1075,Z1075⟩,⟨(R Z2028 u104 104),Z5495,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2860,Z6408,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z441 65),Z3858,Z7426,(R u65 Z441 65)⟩,⟨Z1341,(R Z4851 u96 96),Z1341,Z1341⟩,⟨Z2241,(R Z5749 u96 96),Z2241,Z2241⟩,⟨(R Z3095 u44 44),Z6570,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z645 79),Z4098,Z7686,(R u79 Z645 79)⟩,⟨Z1510,(R Z5010 u96 96),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5956,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3242 63),Z6739,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3464,Z6945,(R u1 Z101 1)⟩,⟨(R u15 Z768 15),Z4474,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u40 Z1831 40),(R Z5346 u86 86),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2685,Z6160,Z2685,Z2685⟩⟩,⟨⟨Z284,Z3692,(R Z7135 u118 118),Z284⟩,⟨(R u88 Z1156 88),Z4730,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 (R Z2056 u38 38) 40),Z5628,(R u40 (R Z2056 u38 38) 40),(R u40 (R Z2056 u38 38) 40)⟩,⟨(R u49 Z2932 49),Z6454,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u106 Z500 106),Z3881,Z7458,(R u106 Z500 106)⟩,⟨Z1392,Z4879,Z1392,Z1392⟩,⟨(R u108 Z2288 108),Z5781,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3119,Z6618,Z3119,Z3119⟩⟩,⟨⟨Z690,Z4150,(R Z7732 u118 118),Z690⟩,⟨(R (R Z1551 u86 86) u90 90),Z5044,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2514 49),Z6000,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3261 127),(R Z6791 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z159,Z3527,Z6998,Z159⟩,⟨(R (R Z939 u17 17) u20 20),(R Z4540 u96 96),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R Z1893 u38 38),(R Z5374 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2719 49),Z6272,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3756,Z7296,(R u79 Z334 79)⟩,⟨(R u26 Z1241 26),(R Z4757 u96 96),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2135,Z5664,Z2135,Z2135⟩,⟨Z2992,Z6495,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z555 79),Z3990,Z7585,(R u79 Z555 79)⟩,⟨(R u84 Z1440 84),Z4903,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2347,Z5831,Z2347,Z2347⟩,⟨(R u127 Z3165 127),Z6690,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z713,(R Z4266 u86 86),Z713,Z713⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5080 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),Z6032,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3295 127),Z6831,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40954 ok40954)
