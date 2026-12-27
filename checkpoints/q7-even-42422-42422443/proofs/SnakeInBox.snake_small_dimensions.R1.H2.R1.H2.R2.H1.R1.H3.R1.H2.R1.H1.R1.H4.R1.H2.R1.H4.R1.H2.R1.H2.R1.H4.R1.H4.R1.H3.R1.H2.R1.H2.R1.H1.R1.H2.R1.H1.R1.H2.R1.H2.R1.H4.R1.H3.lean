import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s35856 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3440993) (lf 882803388063301668) (lf 155655)) (node (lf 100616656707719) (lf 6715398548333900709904) (lf 100616656707719) (lf 100616656707719)) (node (lf 1974479) (lf 963872581281824826) (lf 1974479) (lf 1974479)) (node (lf 16846315731) (lf 134155385634932) (lf 16846315731) (lf 16846315731))) (node (node (lf 9597722763) (lf 89619862126608) (lf 882798992432857130) (lf 9597722763)) (node (lf 1351139264657915916) (lf 1134999473395925016) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 12617996332616565440534) (lf 1004410478170505224) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1153058410315284664) (lf 990866690986606600) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161240211) (lf 1134999476013858856) (lf 1098997068280528946) (lf 14161240211)) (node (lf 101717107957927) (lf 8043600157037493141532) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 122606686879780) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 1062926485121531916) (lf 8658034801) (lf 8658034801))) (node (node (lf 86322065875085) (lf 981901280086278228) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565910645915652) (lf 9150566937645734903848) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121032745) (lf 1004413779524010034) (lf 8121032745) (lf 8121032745)) (node (lf 3522863) (lf 990873288056373268) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597587) (lf 3506545) (lf 990899676335603748) (lf 1597587)) (node (lf 57728185999399) (lf 8855256889685120040976) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410819158163) (lf 8043744303011894837332) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664576213) (lf 7231754255613330292744) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 86321394720901) (lf 116559171977240) (lf 1098976173398310960) (lf 86321394720901)) (node (lf 130853629149350) (lf 1080963973643681816) (lf 130853629149350) (lf 130853629149350)) (node (lf 9076798002144061472918) (lf 76972189581324) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846250203) (lf 9002902895471056437256) (lf 16846250203) (lf 16846250203))) (node (node (lf 116558702747794) (lf 95663954616366) (lf 8707755023276515573828) (lf 116558702747794)) (node (lf 66524279136297) (lf 8043744272225569259548) (lf 66524279136297) (lf 66524279136297)) (node (lf 106994141370981130044981282) (lf 120952655151140) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 9002893890470824935436) (lf 3326211) (lf 3326211))) (node (node (lf 221207) (lf 1135026963804553306) (lf 221207) (lf 221207)) (node (lf 8486466157489704943750) (lf 837765194645454894) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 909834883244310596) (lf 1941613) (lf 1941613)) (node (lf 3440955) (lf 8117450179329202356244) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 120953259130916) (lf 13221666949)) (node (lf 101166412513416) (lf 963849491537641488) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327672045637) (lf 1080981565830070358) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986798647) (lf 8117233999950018412552) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892706439) (lf 878294296783290396) (lf 108858631045168) (lf 13892706439)) (node (lf 3959873587) (lf 1135023662652096536) (lf 3959873587) (lf 3959873587)) (node (lf 138003407855819) (lf 122610043158540) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719085) (lf 8707529812508821061644) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84626873552489231146975240) (lf 107214598307894) (lf 1062968272603676742) (lf 84626873552489231146975240)) (node (lf 12550824107) (lf 7822203205952626606120) (lf 12550824107) (lf 12550824107)) (node (lf 8929278100447367282850) (lf 1004423674323501094) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522841) (lf 9003074034455920082956) (lf 3522841) (lf 3522841))) (node (node (lf 1237135) (lf 819734300642705424) (lf 1237135) (lf 1237135)) (node (lf 13893197963) (lf 981880382721572910) (lf 13893197963) (lf 13893197963)) (node (lf 16175194347) (lf 122610043633734) (lf 16175194347) (lf 16175194347)) (node (lf 3162443) (lf 9003074038853966594068) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1677860873) (lf 756683904920084496) (lf 828755793683021866) (lf 1677860873)) (node (lf 1053937981793255562) (lf 954848888546885656) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 134705007239381) (lf 14967046207) (lf 134705007239381) (lf 134705007239381)) (node (lf 70926621122617) (lf 747672308155727880) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10805715085) (lf 1135014318951071772) (lf 129749620686896) (lf 10805715085)) (node (lf 3825508373) (lf 7822176177757792567324) (lf 3825508373) (lf 3825508373)) (node (lf 68725718556701) (lf 882786897200971796) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138689183988937637950) (lf 765688905688498188) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 1116999922454822970) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 7822347321140702724136) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 122608700391472) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 6567788569145960087572) (lf 3309863) (lf 3309863))) (node (node (lf 319523) (lf 8043483056850111528976) (lf 319523) (lf 319523)) (node (lf 1941645) (lf 8855401025763917086774) (lf 1941645) (lf 1941645)) (node (lf 13577380161132323209264) (lf 1099000918181838922) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3424597) (lf 990885382684229668) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 97863514603556) (lf 1138821)) (node (lf 8486322024707362447522) (lf 7895990169053459496976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16107815056) (lf 9150666026733141884986) (lf 16107815056) (lf 16107815056)) (node (lf 2007157) (lf 1098999263142862940) (lf 2007157) (lf 2007157))) (node (node (lf 11476787339) (lf 1116999919636250640) (lf 9002920928561263624234) (lf 11476787339)) (node (lf 26941189316623) (lf 954858784151683096) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804250415315) (lf 945830694914506760) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056315) (lf 7231925392399170682888) (lf 2056315) (lf 2056315))) (node (node (lf 1946329107) (lf 837765199141748782) (lf 9003074055346641010738) (lf 1946329107)) (node (lf 135802102669479) (lf 7822257242551085383708) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827035) (lf 122607492284452) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 8707664920497642422284) (lf 17249050865) (lf 17249050865))) (node (node (lf 88521223348365) (lf 1117009268907638868) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 1134999473396383784) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 1099000916571226162) (lf 7449960523) (lf 7449960523)) (node (lf 3375413) (lf 6789203541226405904404) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630585349) (lf 3375481) (lf 118760543928356) (lf 4630585349)) (node (lf 57727649128485) (lf 8043618164838932889616) (lf 57727649128485) (lf 57727649128485)) (node (lf 8929206034056162730178) (lf 981901273442500692) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664461525) (lf 8707493781512778776584) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 702640716170477700) (lf 117660831105048) (lf 990893079265738800) (lf 702640716170477700)) (node (lf 3288719401) (lf 102261024309272) (lf 3288719401) (lf 3288719401)) (node (lf 14564376788) (lf 76972189679628) (lf 14564376788) (lf 14564376788)) (node (lf 2072701) (lf 1098997065461956616) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 1116988376039227438) (lf 9002956971651933814852) (lf 1237015)) (node (lf 8120639513) (lf 981870487116922908) (lf 8120639513) (lf 8120639513)) (node (lf 1876163) (lf 129749620613156) (lf 1876163) (lf 1876163)) (node (lf 3375377) (lf 9002902897670079692812) (lf 3375377) (lf 3375377))) (node (node (lf 516119) (lf 136350381572192) (lf 516119) (lf 516119)) (node (lf 7046995977) (lf 927837187193028654) (lf 7046995977) (lf 7046995977)) (node (lf 139104396091627) (lf 118760409915460) (lf 139104396091627) (lf 139104396091627)) (node (lf 3350935) (lf 891794097059708948) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 134148204068900) (lf 9597689991)) (node (lf 101166412513416) (lf 8855419019271705673744) (lf 101166412513416) (lf 101166412513416)) (node (lf 12544308438262509879316) (lf 1080983764853325914) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130775) (lf 747672307484622856) (lf 16712130775) (lf 16712130775))) (node (node (lf 26939175854093) (lf 837759151358033948) (lf 111057654333488) (lf 26939175854093)) (node (lf 133602945163411) (lf 1080983764853276696) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029609626) (lf 122604942589964) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980549853) (lf 76969035464716) (lf 16980549853) (lf 16980549853))) (node (node (lf 10330428900450345598984) (lf 1116999922186387510) (lf 9002956974950468698186) (lf 10330428900450345598984)) (node (lf 16845856939) (lf 8855220874082240544808) (lf 16845856939) (lf 16845856939)) (node (lf 7047258181) (lf 1099000915765919782) (lf 7047258181) (lf 7047258181)) (node (lf 3440925) (lf 801722100888141844) (lf 3440925) (lf 3440925))) (node (node (lf 1318945) (lf 963849490866044944) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 1116988373153349678) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 1062972120894373958) (lf 16040943823) (lf 16040943823)) (node (lf 3293515) (lf 118758396182564) (lf 3293515) (lf 3293515)))) (node (node (node (lf 92918464454789) (lf 878297594512916496) (lf 118758664699946) (lf 92918464454789)) (node (lf 3288686605) (lf 1116978477548142616) (lf 3288686605) (lf 3288686605)) (node (lf 134704738771093) (lf 1004384089891045384) (lf 134704738771093) (lf 134704738771093)) (node (lf 13872528070710259515448) (lf 747672311913824264) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1812111379) (lf 878301994170105896) (lf 8707691962986127622194) (lf 1812111379)) (node (lf 1387139474911428628) (lf 8855193845887406506012) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 12839492372788973043740) (lf 909808494965243924) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105567) (lf 972870987395973132) (lf 2105567) (lf 2105567))) (node (node (lf 12550627467) (lf 963883580894396494) (lf 12550627467) (lf 12550627467)) (node (lf 2105529) (lf 9298086847040151207976) (lf 2105529) (lf 2105529)) (node (lf 6912794663) (lf 14967046192) (lf 6912794663) (lf 6912794663)) (node (lf 3506473) (lf 7231889370199221420052) (lf 3506473) (lf 3506473))) (node (node (lf 1466531) (lf 9297861653864642740240) (lf 1466531) (lf 1466531)) (node (lf 1062970471896088716) (lf 9298140897932261146678) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 140753663541484) (lf 115455701016658) (lf 140753663541484) (lf 140753663541484)) (node (lf 3473751) (lf 97859890708516) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138823) (lf 3342691) (lf 118759604289572) (lf 1138823)) (node (lf 1384489) (lf 9150368766067990708240) (lf 1384489) (lf 1384489)) (node (lf 102157552558725185994768402) (lf 9150539936938691559502) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867093) (lf 134148204068959) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1155085) (lf 92369915805720) (lf 1062942977796407338) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 1080959575597105176) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804250415255) (lf 990866691188293640) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389615675) (lf 9002812823478508863496) (lf 8389615675) (lf 8389615675))) (node (node (lf 5704458261) (lf 954858784151855150) (lf 972892980581646392) (lf 5704458261)) (node (lf 1107986675685277862) (lf 927827291588378652) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1585320401457348640) (lf 108858027065380) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105585) (lf 8117396131735627300876) (lf 2105585) (lf 2105585))) (node (node (lf 10537312397) (lf 117660831187030) (lf 10537312397) (lf 10537312397)) (node (lf 47834057990151) (lf 6863008546213539004462) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846266603) (lf 1004411580903374904) (lf 16846266603) (lf 16846266603)) (node (lf 3359031) (lf 801722104512135188) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3473785) (lf 1062960569982205988) (lf 2483200005)) (node (lf 31339370061833) (lf 9297996761853464100880) (lf 31339370061833) (lf 31339370061833)) (node (lf 8929206034056095482002) (lf 1080980466318442580) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1117027414004498644) (lf 6272559592575707807752) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5301985295) (lf 131952334995480) (lf 891820483057057840) (lf 5301985295)) (node (lf 62125695688745) (lf 113256140750872) (lf 62125695688745) (lf 62125695688745)) (node (lf 16644776148) (lf 882782499154460684) (lf 16644776148) (lf 16644776148)) (node (lf 68727329366109) (lf 666609713080860684) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838921751) (lf 837769597188259894) (lf 1098997069488488516) (lf 5838921751)) (node (lf 136901614297257) (lf 1080949679992864796) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892547) (lf 1004400584578973734) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 945832894541742092) (lf 3490065) (lf 3490065))) (node (node (lf 86441664369572614215221262) (lf 1117024659922944112) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081278475) (lf 8043735274921919152174) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175177957) (lf 1062957271447494724) (lf 16175177957) (lf 16175177957)) (node (lf 3260741) (lf 8117513229723985657876) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 3539327) (lf 801732000116785190) (lf 11208351879)) (node (lf 3154468875) (lf 1116971880478933008) (lf 3154468875) (lf 3154468875)) (node (lf 134704738771155) (lf 9298239996915272777818) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577781975) (lf 828737101985251336) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035172900632860393480) (lf 981874339434151964) (lf 1098993765584617520) (lf 10035172900632860393480)) (node (lf 1089973376418857106) (lf 136347495694360) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725987057755) (lf 1099000914021089292) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056879) (lf 891789696731217932) (lf 1056879) (lf 1056879))) (node (node (lf 3959660571) (lf 954870335869190202) (lf 9003002015344788996178) (lf 3959660571)) (node (lf 138001260109979) (lf 7896026211044618059816) (lf 138001260109979) (lf 138001260109979)) (node (lf 6778560549) (lf 1004413778987139114) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 909808493555646484) (lf 3359007) (lf 3359007))) (node (node (lf 2214797329) (lf 1116971880478343184) (lf 2214797329) (lf 2214797329)) (node (lf 1663117) (lf 9298276001523035996206) (lf 1663117) (lf 1663117)) (node (lf 16040714415) (lf 1004418179181199434) (lf 16040714415) (lf 16040714415)) (node (lf 3457359) (lf 93461709930532) (lf 3457359) (lf 3457359)))) (node (node (node (lf 92368171745412) (lf 837759150552727568) (lf 7453286339975785627690) (lf 92368171745412)) (node (lf 7315218445) (lf 837761893560287256) (lf 7315218445) (lf 7315218445)) (node (lf 134704470204565) (lf 765686709819359240) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775554777) (lf 7305676339897124077576) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5570453523) (lf 963877533915988008) (lf 972886383109128242) (lf 5570453523)) (node (lf 1499191) (lf 6862972507520915324956) (lf 1499191) (lf 1499191)) (node (lf 16980353243) (lf 122610043224084) (lf 16980353243) (lf 16980353243)) (node (lf 2023663) (lf 801717702841729036) (lf 2023663) (lf 2023663))) (node (node (lf 1286173) (lf 113262784675918) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 9150539916047970631720) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 129749620613168) (lf 16577781927) (lf 16577781927)) (node (lf 3440941) (lf 9002776801278559600660) (lf 3440941) (lf 3440941))) (node (node (lf 1368103) (lf 7600815242275805528080) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339945998) (lf 9150666024534118629430) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986896947) (lf 1099000918718709842) (lf 7986896947) (lf 7986896947)) (node (lf 3391835) (lf 111055640854564) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 1098979471933243428) (lf 1204363)) (node (lf 57727112241189) (lf 7822239221555506102288) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410953392339) (lf 1117005965339394126) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389566549) (lf 630578717038575624) (lf 8389566549) (lf 8389566549))) (node (node (lf 9887580933094851559428) (lf 107214597963800) (lf 118759201587248) (lf 9887580933094851559428)) (node (lf 131403384971431) (lf 954863182198259736) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116066455) (lf 1098953083654496264) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599003) (lf 8707745983091911983112) (lf 16980599003) (lf 16980599003))) (node (node (lf 117108525670547) (lf 981880387217866798) (lf 1098997068683182136) (lf 117108525670547)) (node (lf 1515577) (lf 954848889352650780) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 115455096930340) (lf 876647) (lf 876647)) (node (lf 3260675) (lf 7305793435686459179020) (lf 3260675) (lf 3260675))) (node (node (lf 270363) (lf 119859854442586) (lf 270363) (lf 270363)) (node (lf 1035945575865442498) (lf 8855256906177794457646) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943787) (lf 101162049855544) (lf 16040943787) (lf 16040943787)) (node (lf 3506487) (lf 9002839851673342902292) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 120960775323684) (lf 10000343173)) (node (lf 89462576903014139050622984) (lf 954842292282884112) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 51132995624981) (lf 9298239993616737894484) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147495) (lf 7305577260705321746440) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892722831) (lf 136347495456792) (lf 1062957271447273520) (lf 13892722831)) (node (lf 7583703057) (lf 981901273039798296) (lf 7583703057) (lf 7583703057)) (node (lf 51133398212635) (lf 909804096918732812) (lf 51133398212635) (lf 51133398212635)) (node (lf 14020102025498824900700) (lf 7231790286609372577804) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14429642887) (lf 954870335600754742) (lf 1098986069003403332) (lf 14429642887)) (node (lf 11584834533905444192282) (lf 9298239962830412316700) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1925283) (lf 1004411579695415334) (lf 1925283) (lf 1925283)) (node (lf 3408153) (lf 990868890815528972) (lf 3408153) (lf 3408153))) (node (node (lf 1826977) (lf 1135043458626453624) (lf 1826977) (lf 1826977)) (node (lf 12175328519691862294538) (lf 9298113871936450363438) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1957999) (lf 909835982755938374) (lf 1957999) (lf 1957999)) (node (lf 3211591) (lf 1062968269248233492) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13356032135) (lf 89619861536784) (lf 990883184466690086) (lf 13356032135)) (node (lf 102816082649227) (lf 9298275985030361579536) (lf 102816082649227) (lf 102816082649227)) (node (lf 134704470319301) (lf 1135043453861691488) (lf 134704470319301) (lf 134704470319301)) (node (lf 2039929) (lf 990866690986508296) (lf 2039929) (lf 2039929))) (node (node (lf 9731956877) (lf 1080953531236483100) (lf 134154915053616) (lf 9731956877)) (node (lf 7852204083) (lf 1135043453861691416) (lf 7852204083) (lf 7852204083)) (node (lf 68725718605853) (lf 122605479002132) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007711) (lf 1062926485121433612) (lf 1007711) (lf 1007711))) (node (node (lf 6107389979) (lf 107214866743354) (lf 134154915053672) (lf 6107389979)) (node (lf 2072763) (lf 9297978760649094119464) (lf 2072763) (lf 2072763)) (node (lf 134156258156740) (lf 1098971775352168490) (lf 134156258156740) (lf 134156258156740)) (node (lf 3522847) (lf 81370840072212) (lf 3522847) (lf 3522847))) (node (node (lf 1319069) (lf 6715317483540607893520) (lf 1319069) (lf 1319069)) (node (lf 1941701) (lf 8855392018564662329398) (lf 1941701) (lf 1941701)) (node (lf 13577380161132323242088) (lf 111057654505546) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227987) (lf 891806189405683748) (lf 3227987) (lf 3227987)))) (node (node (node (lf 2885787659) (lf 954870333050617872) (lf 972878685990748202) (lf 2885787659)) (node (lf 7315169293) (lf 981877083783626776) (lf 7315169293) (lf 7315169293)) (node (lf 9002984002601856041108) (lf 1004400582565707784) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303956283577) (lf 828737101985349640) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161191059) (lf 1080956280485314600) (lf 8117477217419641045042) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 8855220867485170778140) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832803997) (lf 1062930883168428052) (lf 14832803997) (lf 14832803997)) (node (lf 2105473) (lf 909804095509233676) (lf 2105473) (lf 2105473))) (node (node (lf 10478164982626875818004) (lf 1135020366734786638) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1630403) (lf 9150548923247225389096) (lf 1630403) (lf 1630403)) (node (lf 8121032805) (lf 1004403883919212594) (lf 8121032805) (lf 8121032805)) (node (lf 3408175) (lf 891794094777827348) (lf 3408175) (lf 3408175))) (node (node (lf 88859811120682653817520134) (lf 756683908678221840) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040714439) (lf 8043735281518988918842) (lf 16040714439) (lf 16040714439)) (node (lf 16443662547) (lf 14967046248) (lf 16443662547) (lf 16443662547)) (node (lf 3277149) (lf 6979715108) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 286739) (lf 3473761) (lf 891810587452260388) (lf 286739)) (node (lf 100617059360903) (lf 6862972500923845558288) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695889) (lf 9150566947541339553850) (lf 1695889) (lf 1695889)) (node (lf 16846315699) (lf 120953259155548) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403029131) (lf 107212048171024) (lf 8707746001783609655338) (lf 10403029131)) (node (lf 1351139265060569100) (lf 819750793317302296) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 12618104422856248672278) (lf 1004411577682149384) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1121531563521802424) (lf 74773770403848) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161436819) (lf 1135014319756378152) (lf 8707854092572713254962) (lf 14161436819)) (node (lf 101717107957911) (lf 819740900531290140) (lf 101717107957911) (lf 101717107957911)) (node (lf 778331) (lf 122606955348004) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 1098955282677366796) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361557) (lf 116561319559252) (lf 10537361557) (lf 10537361557)) (node (lf 15369674949) (lf 9298140890235679752232) (lf 15369674949) (lf 15369674949)) (node (lf 108807751488355205487820840) (lf 1004418177570586674) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178801) (lf 81370840170516) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 107759119400996) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 9150404794865009737744) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605361377491) (lf 963886874932985940) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028069) (lf 7305541231908302716936) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731940485) (lf 116553870237720) (lf 882806686598234160) (lf 9731940485)) (node (lf 130853629149326) (lf 1116992771199516696) (lf 130853629149326) (lf 130853629149326)) (node (lf 9076798001593970114710) (lf 122604942032908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 990910674404868104) (lf 16846250171) (lf 16846250171))) (node (node (lf 116558232961156) (lf 107214061436974) (lf 9002902928456405270596) (lf 116558232961156)) (node (lf 66524279136281) (lf 963856088607408156) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892581) (lf 122610311200804) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 972886380558991372) (lf 3350935) (lf 3350935))) (node (node (lf 221199) (lf 1135026965952036954) (lf 221199) (lf 221199)) (node (lf 7047012421) (lf 8855274920576303972398) (lf 7047012421) (lf 7047012421)) (node (lf 8389501035) (lf 1004413780731969604) (lf 8389501035) (lf 8389501035)) (node (lf 3473723) (lf 882786897804951572) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1105927) (lf 3506557) (lf 1062970465587003428) (lf 1105927)) (node (lf 12349415590) (lf 8855401004873196158992) (lf 12349415590) (lf 12349415590)) (node (lf 51132995510293) (lf 1117010363385905238) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 666607518621007880) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 783715955829489692) (lf 1062958370958917680) (lf 13892968591)) (node (lf 3959840787) (lf 1080981565829988376) (lf 3959840787) (lf 3959840787)) (node (lf 9224371956933029675210) (lf 990868890211549196) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050869) (lf 9002677717688710758412) (lf 17249050869) (lf 17249050869))) (node (node (lf 10330320810210796666888) (lf 1080963977066709046) (lf 1098997069622706246) (lf 10330320810210796666888)) (node (lf 12550824091) (lf 7895990182247599030312) (lf 12550824091) (lf 12550824091)) (node (lf 1876069) (lf 91266445205542) (lf 1876069) (lf 1876069)) (node (lf 3244315) (lf 747678904554389524) (lf 3244315) (lf 3244315))) (node (node (lf 1826967) (lf 837748699420622864) (lf 1826967) (lf 1826967)) (node (lf 15772377291) (lf 8855419035764380090414) (lf 15772377291) (lf 15772377291)) (node (lf 16175194343) (lf 990900776048754758) (lf 16175194343) (lf 16175194343)) (node (lf 3195211) (lf 91262686642212) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2751602697) (lf 756694357259911184) (lf 882798990016774186) (lf 2751602697)) (node (lf 1053944578863022218) (lf 981870486713761816) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121510599237781) (lf 630578720997998600) (lf 121510599237781) (lf 121510599237781)) (node (lf 66528306077753) (lf 6789149491433807593480) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10805715081) (lf 783718705078321192) (lf 134148204068912) (lf 10805715081)) (node (lf 7852204069) (lf 7895963154052764991516) (lf 7852204069) (lf 7852204069)) (node (lf 12839492374438441861204) (lf 1004410478975811604) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105595) (lf 6789167508031340363788) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 1135009371618508858) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 927833888658145320) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 108858027065392) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 765693303735009300) (lf 3326247) (lf 3326247))) (node (node (lf 417827) (lf 702640713149677584) (lf 417827) (lf 417827)) (node (lf 15906611397) (lf 981884780768084022) (lf 15906611397) (lf 15906611397)) (node (lf 13577380161132188991536) (lf 122610043732050) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3359063) (lf 93465468026916) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 1062947375842476068) (lf 1204357)) (node (lf 8486285992611741450374) (lf 8043564121643404345360) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728595) (lf 9298276008120105762874) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 1099000919389798492) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11476885643) (lf 1134996725959720976) (lf 9002956957358282653738) (lf 11476885643)) (node (lf 25841409253391) (lf 963865983540641816) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441748119) (lf 1004418174752014344) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389615731) (lf 7305712368694143107080) (lf 8389615731) (lf 8389615731))) (node (node (lf 1946361877) (lf 878304193596047406) (lf 972885284000137272) (lf 1946361877)) (node (lf 135802102669463) (lf 8855274910680699322396) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827031) (lf 122607894986788) (lf 1827031) (lf 1827031)) (node (lf 2105597) (lf 7231952416195958210572) (lf 2105597) (lf 2105597))) (node (node (lf 10805813397) (lf 1135023667417153620) (lf 10805813397) (lf 10805813397)) (node (lf 5839118407) (lf 9150666016837537234984) (lf 5839118407) (lf 5839118407)) (node (lf 8255266891) (lf 882806688410271800) (lf 8255266891) (lf 8255266891)) (node (lf 3391797) (lf 7231925398996240449556) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3408249) (lf 108858631045156) (lf 1409392645)) (node (lf 31338833158153) (lf 837748701971038224) (lf 31338833158153) (lf 31338833158153)) (node (lf 8043744303020015894674) (lf 8855419056655101018196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298276040563618513108) (lf 9002641686692668473352) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1171471) (lf 119859854393368) (lf 101162049536048) (lf 1171471)) (node (lf 3288719377) (lf 1080966172666970136) (lf 3288719377) (lf 3288719377)) (node (lf 136354006221012) (lf 122604942131212) (lf 136354006221012) (lf 136354006221012)) (node (lf 68727732084829) (lf 990866691792273416) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3691192343) (lf 1116999921649516590) (lf 990910678431400004) (lf 3691192343)) (node (lf 66524279021593) (lf 8855419025868775440412) (lf 66524279021593) (lf 66524279021593)) (node (lf 1876131) (lf 129757338239012) (lf 1876131) (lf 1876131)) (node (lf 3408145) (lf 972888579582279692) (lf 3408145) (lf 3408145))) (node (node (lf 778263) (lf 136352529055840) (lf 778263) (lf 778263)) (node (lf 180326886850568) (lf 9150512897748741242926) (lf 180326886850568) (lf 180326886850568)) (node (lf 16175177963) (lf 122610043617348) (lf 16175177963) (lf 16175177963)) (node (lf 3547567) (lf 9002902902068126203924) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 1099008059235991588) (lf 10134560903)) (node (lf 12349415560) (lf 9150566924451595370512) (lf 12349415560) (lf 12349415560)) (node (lf 12544308434414017740820) (lf 1117012562409160794) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712130743) (lf 765686706262540296) (lf 16712130743) (lf 16712130743))) (node (node (lf 26939175854089) (lf 878304192388087836) (lf 1098989367538040880) (lf 26939175854089)) (node (lf 837769598262853778) (lf 1117012562409111576) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956382669815962) (lf 1062926485121916940) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980484317) (lf 801717702841630732) (lf 16980484317) (lf 16980484317))) (node (node (lf 10330428900450345582600) (lf 1135014320695902262) (lf 990910679370924114) (lf 10330428900450345582600)) (node (lf 16845856923) (lf 9150368779262130241576) (lf 16845856923) (lf 16845856923)) (node (lf 7047258149) (lf 93464864096298) (lf 7047258149) (lf 7047258149)) (node (lf 3473693) (lf 828743699055018004) (lf 3473693) (lf 3473693))) (node (node (lf 2214830105) (lf 981863889643962384) (lf 2214830105) (lf 2214830105)) (node (lf 1663173) (lf 1135002771931267118) (lf 1663173) (lf 1663173)) (node (lf 16040943791) (lf 1098987168514957382) (lf 16040943791) (lf 16040943791)) (node (lf 3342667) (lf 990883183660941348) (lf 3342667) (lf 3342667)))) (node (node (node (lf 756683911430455428) (lf 819744752043212816) (lf 93465468076074) (lf 756683911430455428)) (node (lf 7315267627) (lf 1134992876326060056) (lf 7315267627) (lf 7315267627)) (node (lf 134705007206597) (lf 74773166325768) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872496543863466164280) (lf 8707610875103090622472) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5570207763) (lf 837761900606865448) (lf 7305793456577180106802) (lf 5570207763)) (node (lf 1387172460663029796) (lf 9150341751067296202780) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 14832853205) (lf 1004413777510744084) (lf 14832853205) (lf 14832853205)) (node (lf 2056439) (lf 765688909446594572) (lf 2056439) (lf 2056439))) (node (node (lf 14698111115) (lf 963883583041880142) (lf 14698111115) (lf 14698111115)) (node (lf 2105505) (lf 8043735271623384268840) (lf 2105505) (lf 2105505)) (node (lf 16040911047) (lf 122610311200816) (lf 16040911047) (lf 16040911047)) (node (lf 3522857) (lf 972870987932844052) (lf 3522857) (lf 3522857))) (node (node (lf 335909) (lf 6420223621556246741008) (lf 335909) (lf 335909)) (node (lf 1695823) (lf 1080963973644025910) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 1062964968028889170) (lf 1990771) (lf 1990771)) (node (lf 3490135) (lf 101158828245028) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 990893079265738788) (lf 1204359)) (node (lf 26940786663461) (lf 9297942718657935556624) (lf 26940786663461) (lf 26940786663461)) (node (lf 102158438002440724053245970) (lf 963883576398102606) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389599349) (lf 1099008059235991647) (lf 8389599349) (lf 8389599349))) (node (node (lf 15944059559941) (lf 107213658325016) (lf 9003074050948594499626) (lf 15944059559941)) (node (lf 91277957943850287122137102) (lf 1116988373152940056) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 135804116164807) (lf 74773770788872) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255135803) (lf 972878683709046792) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946329093) (lf 954870335063883822) (lf 990910677626093624) (lf 1946329093)) (node (lf 1107986675685277846) (lf 9150512887853136592924) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12987084341976450695200) (lf 122608834625572) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3187075) (lf 828739304229896204) (lf 3187075) (lf 3187075))) (node (node (lf 14832345237) (lf 1080981571400237142) (lf 14832345237) (lf 14832345237)) (node (lf 98531217821735768159698950) (lf 7822239238048180518958) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726091) (lf 1004413779926663224) (lf 15906726091) (lf 15906726091)) (node (lf 3408183) (lf 8707664924895688933396) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 3506553) (lf 118761349333028) (lf 4630683653)) (node (lf 57728186064937) (lf 927820694518611984) (lf 57728186064937) (lf 57728186064937)) (node (lf 1744981) (lf 1117009263874277460) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980628) (lf 666607514862911496) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9731956875) (lf 131954482479128) (lf 118760409694256) (lf 9731956875)) (node (lf 62125695688721) (lf 1080977167783411736) (lf 62125695688721) (lf 62125695688721)) (node (lf 1794139) (lf 1004410478438940684) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227619436) (lf 6272559594774731063308) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12282159251) (lf 878304194132918326) (lf 990899677141106756) (lf 12282159251)) (node (lf 16711622825) (lf 1116978477548699676) (lf 16711622825) (lf 16711622825)) (node (lf 1892515) (lf 1004403883113906214) (lf 1892515) (lf 1892515)) (node (lf 3522833) (lf 990910674673303564) (lf 3522833) (lf 3522833))) (node (node (lf 1319067) (lf 1117024662070427760) (lf 1319067) (lf 1319067)) (node (lf 12175328519692063694914) (lf 954858784957300782) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980517101) (lf 1062972120760156228) (lf 16980517101) (lf 16980517101)) (node (lf 3293509) (lf 9002956945263654748180) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 89619861889040) (lf 828753597881057318) (lf 13355835527)) (node (lf 3959775243) (lf 1134986279256850448) (lf 3959775243) (lf 3959775243)) (node (lf 119311307530389) (lf 9298276025712291807322) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577781943) (lf 882780298319003656) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035244966473436872716) (lf 981891931620196380) (lf 120960775323696) (lf 10035244966473436872716)) (node (lf 8929061901273685835922) (lf 138546787385368) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555816989) (lf 81370236092436) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056863) (lf 118756651335692) (lf 1056863) (lf 1056863))) (node (node (lf 6107144219) (lf 963872585778118714) (lf 120960775422044) (lf 6107144219)) (node (lf 138001260044443) (lf 819747497601056808) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443613413) (lf 122610043404330) (lf 16443613413) (lf 16443613413)) (node (lf 3440927) (lf 945837291111481364) (lf 3440927) (lf 3440927))) (node (node (lf 6509830169) (lf 1134986279256260624) (lf 6509830169) (lf 6509830169)) (node (lf 13624713357) (lf 927841585239539766) (lf 13624713357) (lf 13624713357)) (node (lf 8855513644349823500462) (lf 118760812568650) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490127) (lf 801734195516096548) (lf 3490127) (lf 3490127)))) (node (node (node (lf 92368641532038) (lf 878304191582781456) (lf 7748434245155675324458) (lf 92368641532038)) (node (lf 3288637453) (lf 927833887449874456) (lf 3288637453) (lf 3288637453)) (node (lf 9003002018649834406084) (lf 1004396184519131144) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775554745) (lf 765686710423339016) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10134659219) (lf 981891932425502760) (lf 8117459203021131530290) (lf 10134659219)) (node (lf 31339772796967) (lf 7600842270470639566876) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832853149) (lf 990873288258060308) (lf 14832853149) (lf 14832853149)) (node (lf 2023647) (lf 828739301008605196) (lf 2023647) (lf 2023647))) (node (node (lf 51129237069837) (lf 1080977171206242382) (lf 51129237069837) (lf 51129237069837)) (node (lf 614467) (lf 9298113868637915480104) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 129757338239024) (lf 15503777959) (lf 15503777959)) (node (lf 3457325) (lf 801722100888240148) (lf 3457325) (lf 3457325))) (node (node (lf 30239724216359) (lf 7822176171160722800656) (lf 30239724216359) (lf 30239724216359)) (node (lf 12322920488879339913230) (lf 9298276005921082507318) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7718199347) (lf 120960775348316) (lf 7718199347) (lf 7718199347)) (node (lf 3490139) (lf 115454224236580) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335435) (lf 3441009) (lf 891820483057057828) (lf 1335435)) (node (lf 26940786663433) (lf 7896026197850478526480) (lf 26940786663433) (lf 26940786663433)) (node (lf 133605092925651) (lf 1135020364117311566) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434676557187077582389332) (lf 6272523563778688778248) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 86321394720907) (lf 102265520603160) (lf 990889780730806320) (lf 86321394720907)) (node (lf 131403384971407) (lf 963870381587218456) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061571270) (lf 1099000913752653832) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980598971) (lf 9002893888271801679880) (lf 16980598971) (lf 16980598971))) (node (node (lf 117108525670533) (lf 981891932828155950) (lf 1098979471933636664) (lf 117108525670533)) (node (lf 3825655849) (lf 8855392004271011168284) (lf 3825655849) (lf 3825655849)) (node (lf 843811) (lf 122609640030244) (lf 843811) (lf 843811)) (node (lf 3285391) (lf 972885281047347212) (lf 3285391) (lf 3285391))) (node (node (lf 270359) (lf 1080983770423492698) (lf 270359) (lf 270359)) (node (lf 963883583311200390) (lf 9150404811357684154414) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846250187) (lf 1099000916973879352) (lf 16846250187) (lf 16846250187)) (node (lf 3522871) (lf 7305793440084505690132) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221568645) (lf 3391869) (lf 14496366628) (lf 13221568645)) (node (lf 89464347826477860678582308) (lf 8855391997673941401616) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 64327135158341) (lf 9298276022413756923988) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147479) (lf 7453151213295266594824) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 136352529055768) (lf 1098986069003108400) (lf 11745222795)) (node (lf 62125695639569) (lf 116554675683352) (lf 62125695639569) (lf 62125695639569)) (node (lf 50033349713947) (lf 1004413776973873164) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245805) (lf 972858892767887372) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429905047) (lf 963877534855512118) (lf 972892981521170502) (lf 14429905047)) (node (lf 11585104751532957909034) (lf 9298275991627431346204) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1990851) (lf 1004413778718703654) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 9003001976861882023948) (lf 3424537) (lf 3424537))) (node (node (lf 1269911) (lf 702640708586242064) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 963865984212058158) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 1004413780866187334) (lf 7584211023) (lf 7584211023)) (node (lf 3227975) (lf 1098997066267262996) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 107212047581200) (lf 1062940778773151782) (lf 1122313)) (node (lf 129205167055019) (lf 756690501989793816) (lf 129205167055019) (lf 129205167055019)) (node (lf 117112149942421) (lf 9298276037806919712880) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528440393833) (lf 74773770305544) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9731956873) (lf 1080971123422527516) (lf 120953259130928) (lf 9731956873)) (node (lf 3422855189) (lf 6420223628153316507676) (lf 3422855189) (lf 3422855189)) (node (lf 68725987057749) (lf 801722103908155412) (lf 68725987057749) (lf 68725987057749)) (node (lf 974959) (lf 1098955282677268492) (lf 974959) (lf 974959))) (node (node (lf 85232590957988797898440714) (lf 1080966176089964602) (lf 1099008065946943596) (lf 85232590957988797898440714)) (node (lf 16980074653) (lf 837761896110571560) (lf 16980074653) (lf 16980074653)) (node (lf 1892455) (lf 1099000916034355242) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 1062930883167944724) (lf 3162407) (lf 3162407))) (node (node (lf 1319057) (lf 6862891436130552741904) (lf 1319057) (lf 1319057)) (node (lf 1613965) (lf 9150539923744552026166) (lf 1613965) (lf 1613965)) (node (lf 111225898279995991999184944) (lf 1062960569982378058) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3277139) (lf 909820588183601188) (lf 3277139) (lf 3277139)))) (node (node (node (lf 5033271307) (lf 963877532305375248) (lf 8707691958588081111082) (lf 5033271307)) (node (lf 1351106279309082636) (lf 92365419511832) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 9003002017000365523092) (lf 828737104602660872) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641107641) (lf 882780298319101960) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013723795) (lf 1080971124227833896) (lf 990910677223440434) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 9150368772665060474908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353181) (lf 1062972117538930708) (lf 16980353181) (lf 16980353181)) (node (lf 8658067577) (lf 118756651433996) (lf 8658067577) (lf 8658067577))) (node (node (lf 10478164982626875817996) (lf 1135020368882270286) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1663171) (lf 9298122875837170237480) (lf 1663171) (lf 1663171)) (node (lf 8121098345) (lf 882803389875388466) (lf 8121098345) (lf 8121098345)) (node (lf 3440943) (lf 909808493555744788) (lf 3440943) (lf 3440943))) (node (node (lf 100617059377319) (lf 8855193839290336739344) (lf 100617059377319) (lf 100617059377319)) (node (lf 13893165199) (lf 954865382027067450) (lf 13893165199) (lf 13893165199)) (node (lf 16443662515) (lf 129756868477023) (lf 16443662515) (lf 16443662515)) (node (lf 3318163) (lf 129749620228132) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 118759201587236) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 7600842263873569800208) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174932113) (lf 1080966172667281466) (lf 16174932113) (lf 16174932113)) (node (lf 16309182643) (lf 1062970465587028060) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476770955) (lf 1080953530431176720) (lf 891806191687614506) (lf 11476770955)) (node (lf 1433647) (lf 837765192095219736) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248573974) (lf 909801897895477256) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153058410315055288) (lf 1062924286098276360) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7748434236364146507923) (lf 819750800632234030) (lf 9003001997752602951730) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 8855256896282189807644) (lf 135802102669491) (lf 135802102669491)) (node (lf 778327) (lf 6375735332) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 7231925394598193938444) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361549) (lf 1080980469741125716) (lf 10537361549) (lf 10537361549)) (node (lf 14295801989) (lf 1080956277062631464) (lf 14295801989) (lf 14295801989)) (node (lf 1925227) (lf 122610043469874) (lf 1925227) (lf 1925227)) (node (lf 3244337) (lf 1062930883168043028) (lf 3244337) (lf 3244337)))) (node (node (node (lf 872488965) (lf 3277173) (lf 1062957271447273508) (lf 872488965)) (node (lf 31339370061861) (lf 9297978747454954586128) (lf 31339370061861) (lf 31339370061861)) (node (lf 120410953375891) (lf 8855401042256591503444) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028053) (lf 972854494452875272) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537279629) (lf 116561319460888) (lf 891813885987192880) (lf 10537279629)) (node (lf 130853629116558) (lf 1135007169977434136) (lf 130853629116558) (lf 130853629116558)) (node (lf 136903762043093) (lf 1004393985764278284) (lf 136903762043093) (lf 136903762043093)) (node (lf 16846119099) (lf 118756383457288) (lf 16846119099) (lf 16846119099))) (node (node (lf 954848892909928580) (lf 1080959579020197934) (lf 972892981386952772) (lf 954848892909928580)) (node (lf 3825541145) (lf 8855401011470265925660) (lf 3825541145) (lf 3825541145)) (node (lf 1925349) (lf 6980100132) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 891789699013197836) (lf 3178765) (lf 3178765))) (node (node (lf 778267) (lf 131952334995552) (lf 778267) (lf 778267)) (node (lf 4765294601) (lf 9150422825756193669166) (lf 4765294601) (lf 4765294601)) (node (lf 8389533805) (lf 945863680263340100) (lf 8389533805) (lf 8389533805)) (node (lf 3506491) (lf 9002893894868871446548) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617319431) (lf 3539325) (lf 1098999263142838308) (lf 2617319431)) (node (lf 11342758024) (lf 9150548910053085855760) (lf 11342758024) (lf 11342758024)) (node (lf 64327672045589) (lf 9150666042126304673878) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130803) (lf 8707529810309797806088) (lf 16712130803) (lf 16712130803))) (node (node (lf 7600842263877932630150) (lf 878297595318222876) (lf 1098987168514752560) (lf 7600842263877932630150)) (node (lf 7718002739) (lf 1117010363385823256) (lf 7718002739) (lf 7718002739)) (node (lf 8191345281055680184474) (lf 1004423672578670604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050861) (lf 747674506507878412) (lf 17249050861) (lf 17249050861))) (node (node (lf 10330428900450345598996) (lf 1080971125167358006) (lf 1062958370959196230) (lf 10330428900450345598996)) (node (lf 16845856947) (lf 8043564134837543878696) (lf 16845856947) (lf 16845856947)) (node (lf 7315726437) (lf 122606687420454) (lf 7315726437) (lf 7315726437)) (node (lf 3375389) (lf 765693303332306964) (lf 3375389) (lf 3375389))) (node (node (lf 1826959) (lf 927820693310210064) (lf 1826959) (lf 1826959)) (node (lf 14698504331) (lf 9150566940944269787182) (lf 14698504331) (lf 14698504331)) (node (lf 16175194319) (lf 108858631249990) (lf 16175194319) (lf 16175194319)) (node (lf 3244363) (lf 801731996492808228) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2751668233) (lf 878294295977984016) (lf 891806189405732906) (lf 2751668233)) (node (lf 8633913991695749628042) (lf 85768349646872) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134704738771141) (lf 1004379691844468744) (lf 134704738771141) (lf 134704738771141)) (node (lf 13872528070710259515496) (lf 972868788104249352) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 720655664502898824) (lf 878297596123529256) (lf 1099008059235991600) (lf 720655664502898824)) (node (lf 7852204053) (lf 8043537106642709839900) (lf 7852204053) (lf 7852204053)) (node (lf 12839366271999406669852) (lf 891794096455729172) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105591) (lf 7231889365801174908940) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 1135014320964337722) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 8855364989270316662824) (lf 516143) (lf 516143)) (node (lf 7986798663) (lf 122608834625584) (lf 7986798663) (lf 7986798663)) (node (lf 3375401) (lf 6567806583544469602324) (lf 3375401) (lf 3375401))) (node (node (lf 1368227) (lf 8855139796094808195088) (lf 1368227) (lf 1368227)) (node (lf 14832672909) (lf 8855419040162426601526) (lf 14832672909) (lf 14832672909)) (node (lf 16175194349) (lf 990907373118521426) (lf 16175194349) (lf 16175194349)) (node (lf 3408215) (lf 1062942977795899428) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 882806686598234148) (lf 1335429)) (node (lf 8486322021408760414342) (lf 783705506442493968) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 50033618231379) (lf 8043735292514105196622) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389566579) (lf 129749620686943) (lf 8389566579) (lf 8389566579))) (node (node (lf 13624500363) (lf 1135014318145765392) (lf 1062968270724628522) (lf 13624500363)) (node (lf 91276186993368266130636814) (lf 981880382318559256) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 135804250415303) (lf 118756383383560) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615723) (lf 972875385174114312) (lf 8389615723) (lf 8389615723))) (node (node (lf 46731190542357) (lf 927848737299611694) (lf 972886383511781432) (lf 46731190542357)) (node (lf 135801968418983) (lf 7822347314543632957468) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827023) (lf 107758515421220) (lf 1827023) (lf 1827023)) (node (lf 17249018097) (lf 7305739392490930634764) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506840682645) (lf 981902379597906006) (lf 121506840682645) (lf 121506840682645)) (node (lf 6912860231) (lf 9298239969427482083368) (lf 6912860231) (lf 6912860231)) (node (lf 7181262891) (lf 1004410481391730744) (lf 7181262891) (lf 7181262891)) (node (lf 3424565) (lf 7305712375291212873748) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 1062958370958917668) (lf 2483134469)) (node (lf 57728185999397) (lf 8855274904083629555728) (lf 57728185999397) (lf 57728185999397)) (node (lf 8929188018558074372242) (lf 9150566961834990714964) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135043461982863588) (lf 666607514057605128) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3154255887) (lf 10939531288) (lf 1062950674377408560) (lf 3154255887)) (node (lf 7583703087) (lf 1116994970222805016) (lf 7583703087) (lf 7583703087)) (node (lf 136354006221012) (lf 801717705861644300) (lf 136354006221012) (lf 136354006221012)) (node (lf 70926889558125) (lf 1062924286098735112) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5838675991) (lf 1135002774548742190) (lf 118760409989188) (lf 5838675991)) (node (lf 12416639145) (lf 9150566931048665137180) (lf 12416639145) (lf 12416639145)) (node (lf 1925351) (lf 134148203995172) (lf 1925351) (lf 1925351)) (node (lf 3440913) (lf 909804097522712588) (lf 3440913) (lf 3440913))) (node (node (lf 516111) (lf 138549404860512) (lf 516111) (lf 516111)) (node (lf 1663051) (lf 9298086850338686091310) (lf 1663051) (lf 1663051)) (node (lf 16980484331) (lf 990899676537126980) (lf 16980484331) (lf 16980484331)) (node (lf 3178821) (lf 972888580119150612) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 91266444820518) (lf 11208302727)) (node (lf 1400875) (lf 9298140877041540218896) (lf 1400875) (lf 1400875)) (node (lf 121510599237843) (lf 1135026961187078234) (lf 121510599237843) (lf 121510599237843)) (node (lf 16577880279) (lf 74770012209160) (lf 16577880279) (lf 16577880279))) (node (node (lf 26939175837705) (lf 954870333855924252) (lf 118761349333040) (lf 26939175837705)) (node (lf 1089973376620322978) (lf 1135026961187029016) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1810525) (lf 1062972117002059788) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 828739301008506892) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269787) (lf 927843788759089210) (lf 118761349513298) (lf 1269787)) (node (lf 102816351084699) (lf 9297942731852075089960) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315693637) (lf 1004403883382341674) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 882786895388770324) (lf 3490077) (lf 3490077))) (node (node (lf 2214830097) (lf 79171279847440) (lf 2214830097) (lf 2214830097)) (node (lf 1810635) (lf 9150666020136072118318) (lf 1810635) (lf 1810635)) (node (lf 16040911055) (lf 1099000917913403462) (lf 16040911055) (lf 16040911055)) (node (lf 3359055) (lf 91266444738596) (lf 3359055) (lf 3359055)))) (node (node (node (lf 79174032212100) (lf 819734301515366416) (lf 1062942977795948586) (lf 79174032212100)) (node (lf 2885984269) (lf 783718697226534936) (lf 2885984269) (lf 2885984269)) (node (lf 121510330671253) (lf 122604673597448) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872528070710259417144) (lf 765686706665242632) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570224147) (lf 927848736896958504) (lf 882803390479368242) (lf 5570224147)) (node (lf 1387172460663029780) (lf 9297915703657241051164) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 139103053766869) (lf 1004418175557320724) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056431) (lf 8707628891700623392780) (lf 2056431) (lf 2056431))) (node (node (lf 14698373275) (lf 981897981551394894) (lf 14698373275) (lf 14698373275)) (node (lf 17181376672) (lf 954855486422417448) (lf 17181376672) (lf 17181376672)) (node (lf 16040911015) (lf 6979838000) (lf 16040911015) (lf 16040911015)) (node (lf 3375405) (lf 765693307493105684) (lf 3375405) (lf 3375405))) (node (node (lf 303109) (lf 6715371526736136437776) (lf 303109) (lf 303109)) (node (lf 61028197556295) (lf 1116992771199860790) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679251) (lf 1062972121699680338) (lf 7852679251) (lf 7852679251)) (node (lf 3539287) (lf 107756703318052) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 101162049536036) (lf 1335431)) (node (lf 31338833174565) (lf 6863008529720864587792) (lf 31338833174565) (lf 31338833174565)) (node (lf 102158438020455122562727954) (lf 981897974907617358) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121131093) (lf 1099008066416705644) (lf 8121131093) (lf 8121131093))) (node (node (lf 1140957189) (lf 95668450738200) (lf 828760191729549360) (lf 1140957189)) (node (lf 91277957943849737030778894) (lf 1135002771930857496) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 118211661586583) (lf 1062924286098661384) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599027) (lf 828737105206640648) (lf 16980599027) (lf 16980599027))) (node (node (lf 5704491029) (lf 963865988708352046) (lf 118759604682808) (lf 5704491029)) (node (lf 1107986675685179542) (lf 7896161312436369653788) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12987084341976450695200) (lf 111057050353700) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3219847) (lf 8707691942095406694412) (lf 3219847) (lf 3219847))) (node (node (lf 14832345229) (lf 1135024766928781398) (lf 14832345229) (lf 14832345229)) (node (lf 127008023109831) (lf 8043600166933097791534) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726059) (lf 1004418177973239864) (lf 15906726059) (lf 15906726059)) (node (lf 3424567) (lf 9002812830075578630164) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 990907372917112868) (lf 4630814725)) (node (lf 57727649128457) (lf 9150512881256066826256) (lf 57727649128457) (lf 57727649128457)) (node (lf 51132995625029) (lf 1135023662652194900) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982748884) (lf 6567707497755597504520) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 9731956871) (lf 136347495194648) (lf 990899676335603760) (lf 9731956871)) (node (lf 3288670225) (lf 1117005965339246616) (lf 3288670225) (lf 3288670225)) (node (lf 51133398278219) (lf 891789698409218060) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025499227619420) (lf 666609713886167052) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14429642899) (lf 927841589735833654) (lf 9003002007648207601732) (lf 14429642899)) (node (lf 136351858475176) (lf 1134992876326617116) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990891) (lf 882796792805621798) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 118756651892748) (lf 3326229) (lf 3326229))) (node (node (lf 1319063) (lf 1135039058432458864) (lf 1319063) (lf 1319063)) (node (lf 12175256455500754599946) (lf 8855392014166615818286) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980484325) (lf 1098986069003329604) (lf 16980484325) (lf 16980484325)) (node (lf 3342661) (lf 990910675210174484) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 107214597963811) (lf 8707745999584586399782) (lf 11208417415)) (node (lf 7181131819) (lf 9150666003643397701648) (lf 7181131819) (lf 7181131819)) (node (lf 134705007206611) (lf 1117024657037197408) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577650871) (lf 891787497707962376) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035244966473436872712) (lf 89620667432988) (lf 14496366640) (lf 10035244966473436872712)) (node (lf 3825623077) (lf 1117024657037197336) (lf 3825623077) (lf 3825623077)) (node (lf 68725718605909) (lf 122605478903828) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007735) (lf 990868890009763852) (lf 1007735) (lf 1007735))) (node (node (lf 3959644179) (lf 981886984287633466) (lf 1098999269853921372) (lf 3959644179)) (node (lf 1126002723126591642) (lf 8855256902879259574312) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15906676933) (lf 93465468461098) (lf 15906676933) (lf 15906676933)) (node (lf 3473695) (lf 118757188206612) (lf 3473695) (lf 3473695))) (node (node (lf 6509830161) (lf 6198808649475800924176) (lf 6509830161) (lf 6509830161)) (node (lf 15906463885) (lf 8855364996966898057270) (lf 15906463885) (lf 15906463885)) (node (lf 1974385) (lf 122610043666506) (lf 1974385) (lf 1974385)) (node (lf 3539279) (lf 828755793682972708) (lf 3539279) (lf 3539279)))) (node (node (node (lf 92368641532036) (lf 927831143100301328) (lf 8117369126630537445418) (lf 92368641532036)) (node (lf 7315267621) (lf 954855485616750616) (lf 7315267621) (lf 7315267621)) (node (lf 8117540287063797563540) (lf 74773166424072) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905775325369) (lf 8707628889501600137224) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403094675) (lf 92369916264488) (lf 891810589734125618) (lf 10403094675)) (node (lf 65424633258023) (lf 7822203199355556839452) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103053766813) (lf 1004423673115541524) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958111) (lf 882782497342357516) (lf 1958111) (lf 1958111))) (node (node (lf 51129237020685) (lf 1080977173353726030) (lf 51129237020685) (lf 51129237020685)) (node (lf 680003) (lf 963862685677174824) (lf 680003) (lf 680003)) (node (lf 1108016365720617126) (lf 134148203995184) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506477) (lf 828743699055116308) (lf 3506477) (lf 3506477))) (node (node (lf 88859811120685952419553314) (lf 7895963147455695224848) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13893198023) (lf 927843784262795322) (lf 13893198023) (lf 13893198023)) (node (lf 16577896691) (lf 122610312216668) (lf 16577896691) (lf 16577896691)) (node (lf 3178845) (lf 14495907876) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1597579) (lf 3457393) (lf 945863679390810148) (lf 1597579)) (node (lf 57727649128487) (lf 8043600150440423374864) (lf 57727649128487) (lf 57727649128487)) (node (lf 118211795902611) (lf 9150666037728258162766) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028083) (lf 630578717843881992) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731940491) (lf 113260637044760) (lf 97863514603568) (lf 9731940491)) (node (lf 131403384938639) (lf 981884780365135896) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191327264458147414166) (lf 666609717040283660) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846315739) (lf 972886380290555912) (lf 16846315739) (lf 16846315739))) (node (node (lf 85771907383428) (lf 95663954444323) (lf 9003074058645175894072) (lf 85771907383428)) (node (lf 3825655833) (lf 9150539909450900865052) (lf 3825655833) (lf 3825655833)) (node (lf 942187) (lf 14496292900) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 882782499758440460) (lf 3293443) (lf 3293443))) (node (node (lf 270351) (lf 1117012562409111587) (lf 270351) (lf 270351)) (node (lf 1035941177349128326) (lf 9297978763947629002798) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250155) (lf 891820484734795844) (lf 16846250155) (lf 16846250155)) (node (lf 3359035) (lf 7748515297854340235284) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 129756868476964) (lf 10000375941)) (node (lf 89464347826477860678565896) (lf 9150539902853831098384) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 46734814781461) (lf 981902372954128470) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 7748299118475156291592) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 138549404860440) (lf 118760543928368) (lf 13892706443)) (node (lf 11216124826914795094032) (lf 1080980466318344216) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 104576584825608357357961242) (lf 945832893937762316) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599029) (lf 8117234002149041668108) (lf 16980599029) (lf 16980599029))) (node (node (lf 963870385950048390) (lf 981891933365026870) (lf 9002956972751445442630) (lf 963870385950048390)) (node (lf 11585104751532957909018) (lf 6862972514117985091624) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990819) (lf 1004418176765280294) (lf 1990819) (lf 1990819)) (node (lf 3473689) (lf 1062926485121990668) (lf 3473689) (lf 3473689))) (node (node (lf 1269903) (lf 756683904919994384) (lf 1269903) (lf 1269903)) (node (lf 14698537163) (lf 8855401021365870575662) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 1004418178912763974) (lf 7584210991) (lf 7584210991)) (node (lf 3293511) (lf 9003001981259928535060) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13745036271623) (lf 734172510832263184) (lf 1098969576328986662) (lf 13745036271623)) (node (lf 837765199679471754) (lf 783712100156669976) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 134704470319253) (lf 14965792804) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528440393785) (lf 1062924286098178056) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88520417976457) (lf 1116999920441557020) (lf 1062970465587003440) (lf 88520417976457)) (node (lf 7852154917) (lf 6715371533333206204444) (lf 7852154917) (lf 7852154917)) (node (lf 53332555767837) (lf 1004400583371014164) (lf 53332555767837) (lf 53332555767837)) (node (lf 974943) (lf 747674510937079820) (lf 974943) (lf 974943))) (node (node (lf 10537361555) (lf 1080971125435793466) (lf 1098999263142936668) (lf 10537361555)) (node (lf 2072733) (lf 8855274917277769089064) (lf 2072733) (lf 2072733)) (node (lf 7449944167) (lf 122607492284464) (lf 7449944167) (lf 7449944167)) (node (lf 3211559) (lf 1098959680723779604) (lf 3211559) (lf 3211559))) (node (node (lf 1335331) (lf 7600761199080276983824) (lf 1335331) (lf 1335331)) (node (lf 1941725) (lf 9298113876334496874550) (lf 1941725) (lf 1941725)) (node (lf 13577312605488510992432) (lf 1062972121162809418) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3293523) (lf 945849385739436068) (lf 3293523) (lf 3293523)))) (node (node (node (lf 5033385995) (lf 981874338628845584) (lf 9002839863767970807850) (lf 5033385995)) (node (lf 1351139265060618276) (lf 1080956277062172696) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 9003002018649834291348) (lf 1004403881100640264) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141303956054201) (lf 891787497708060680) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161207443) (lf 1116985077504344104) (lf 118759202029618) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 9297942725255005323292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1135028616763703452) (lf 1099000914557960212) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067569) (lf 990868890009862156) (lf 8658067569) (lf 8658067569))) (node (node (lf 10478164980977407000588) (lf 963886881576763476) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1728707) (lf 981877084186689576) (lf 1728707) (lf 1728707)) (node (lf 66528037642281) (lf 1004410480989077554) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457327) (lf 945837291111579668) (lf 3457327) (lf 3457327))) (node (node (lf 96218610196615) (lf 9150341744470226436112) (lf 96218610196615) (lf 96218610196615)) (node (lf 16040714383) (lf 8855392020763685584954) (lf 16040714383) (lf 16040714383)) (node (lf 16577880275) (lf 129757339123820) (lf 16577880275) (lf 16577880275)) (node (lf 3375457) (lf 134148203610148) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 1106053) (lf 3514795) (lf 990889780730806308) (lf 1106053)) (node (lf 6715398561535624495238) (lf 7822203192758487072784) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1974417) (lf 1116994970223116346) (lf 1974417) (lf 1974417)) (node (lf 9224480056519836713138) (lf 1062972122370768988) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624254603) (lf 1116982327450206224) (lf 8707755008982864412714) (lf 13624254603)) (node (lf 26941189349415) (lf 927837185984806936) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311441748167) (lf 1004413776705437704) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410180837560) (lf 1098953083654111240) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1220629) (lf 878301994572759086) (lf 1098976173398753330) (lf 1220629)) (node (lf 101717107859607) (lf 9150404801462079504412) (lf 101717107859607) (lf 101717107859607)) (node (lf 778319) (lf 14965669924) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 801717706465624076) (lf 17249050873) (lf 17249050873))) (node (node (lf 14832345243) (lf 1080980471888609364) (lf 14832345243) (lf 14832345243)) (node (lf 1026937276495052932) (lf 1116985074618466344) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742795) (lf 97863514972210) (lf 7315742795) (lf 7315742795)) (node (lf 3309873) (lf 1098959680723877908) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1098986069003108388) (lf 1409359877)) (node (lf 26940786647049) (lf 7822257235954015617040) (lf 26940786647049) (lf 26940786647049)) (node (lf 133605092909203) (lf 9298122900026426048596) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641205973) (lf 630578721601978376) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10537246853) (lf 117658683621400) (lf 118759604289584) (lf 10537246853)) (node (lf 1071952929991475342) (lf 954865381221548056) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 136354006221012) (lf 765688908842614796) (lf 136354006221012) (lf 136354006221012)) (node (lf 9298289549712696230074) (lf 1062968268442927112) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 116558702747780) (lf 1080971124630487086) (lf 8117513256112264724548) (lf 116558702747780)) (node (lf 8120639529) (lf 9150548916650155622428) (lf 8120639529) (lf 8120639529)) (node (lf 1990885) (lf 14966128676) (lf 1990885) (lf 1990885)) (node (lf 3326221) (lf 8707754992490189996044) (lf 3326221) (lf 3326221))) (node (node (lf 188431) (lf 131954482479200) (lf 188431) (lf 188431)) (node (lf 7047012361) (lf 7822347324439237607470) (lf 7047012361) (lf 7047012361)) (node (lf 8389501029) (lf 1004418178778546244) (lf 8389501029) (lf 8389501029)) (node (lf 3522875) (lf 972886381095862292) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 129749620686884) (lf 4765048839)) (node (lf 101166412513416) (lf 981863890047156240) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327135043605) (lf 9298239994716249522262) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130791) (lf 9002677715489687502856) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 878301993364799516) (lf 118760812396592) (lf 1187857)) (node (lf 133603213631667) (lf 119853210615832) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675162) (lf 76972794044428) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549869) (lf 765688905285795852) (lf 16980549869) (lf 16980549869))) (node (node (lf 10330428896601853558792) (lf 1116992774085738550) (lf 1098987168515031110) (lf 10330428896601853558792)) (node (lf 12550758555) (lf 783718700582027304) (lf 12550758555) (lf 12550758555)) (node (lf 7852597349) (lf 1062972118746890278) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 81367081975828) (lf 3391773) (lf 3391773))) (node (node (lf 999887088542466190) (lf 954842291477086224) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 129207314800843) (lf 1080959575597514798) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 1062958370959122502) (lf 16175194287) (lf 16175194287)) (node (lf 3260747) (lf 828753594659684388) (lf 3260747) (lf 3260747)))) (node (node (node (lf 92918464454791) (lf 783715955024183312) (lf 909820588183650346) (lf 92918464454791)) (node (lf 3288686629) (lf 1080949679992307736) (lf 3288686629) (lf 3288686629)) (node (lf 119311307415701) (lf 666607518017028104) (lf 119311307415701) (lf 119311307415701)) (node (lf 113643749955258445950943288) (lf 8117315064743311228936) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1204243) (lf 819747502097350696) (lf 972878686527619122) (lf 1204243)) (node (lf 7852040213) (lf 756690505747988508) (lf 7852040213) (lf 7852040213)) (node (lf 12839492374438441861148) (lf 1004411578487455764) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105583) (lf 7305676342096147333132) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 954876383787122766) (lf 14698111123) (lf 14698111123)) (node (lf 1515681) (lf 9150512894450206359592) (lf 1515681) (lf 1515681)) (node (lf 7986798631) (lf 122609640030256) (lf 7986798631) (lf 7986798631)) (node (lf 3424553) (lf 6789167512429386874900) (lf 3424553) (lf 3424553))) (node (node (lf 1400995) (lf 9150287701274697891856) (lf 1400995) (lf 1400995)) (node (lf 15906611341) (lf 9150566945342316298294) (lf 15906611341) (lf 15906611341)) (node (lf 17248952557) (lf 1004423677276291154) (lf 17248952557) (lf 17248952557)) (node (lf 3424599) (lf 1098971775351734308) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 891813885987192868) (lf 1597573)) (node (lf 8486322024707295297670) (lf 8855220860888101011472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020456222141603906) (lf 954876377143345230) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867109) (lf 129757338239080) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 7453250302387237781643) (lf 107212852920344) (lf 9003001993354556440618) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 95663954444312) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311441649815) (lf 122610043125768) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615707) (lf 801715507442368520) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677893637) (lf 954858784151683107) (lf 972888582535069752) (lf 1677893637)) (node (lf 828762948696850582) (lf 8043708243428550230044) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1585337444088922204) (lf 122608700391460) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105593) (lf 972878683977482252) (lf 2105593) (lf 2105593))) (node (node (lf 10805813389) (lf 117658683703382) (lf 10805813389) (lf 10805813389)) (node (lf 5302181895) (lf 9298275998224501112872) (lf 5302181895) (lf 5302181895)) (node (lf 16040960235) (lf 891813887665029176) (lf 16040960235) (lf 16040960235)) (node (lf 3506485) (lf 972875385979420692) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 1098987168514752548) (lf 4630618117)) (node (lf 57727112224777) (lf 9150422809263519252496) (lf 57727112224777) (lf 57727112224777)) (node (lf 8929206032956583854226) (lf 9298140914424935563348) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982863572) (lf 6124985639985762959368) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 5301739535) (lf 13087014936) (lf 1098979471933243440) (lf 5301739535)) (node (lf 26941189333009) (lf 954876376337989656) (lf 26941189333009) (lf 26941189333009)) (node (lf 16644776150) (lf 1004403881369075724) (lf 16644776150) (lf 16644776150)) (node (lf 70926889558109) (lf 1098953083654569992) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5838659603) (lf 1135014320159031342) (lf 1062968272469459012) (lf 5838659603)) (node (lf 16711622839) (lf 9298140883638609985564) (lf 16711622839) (lf 16711622839)) (node (lf 1990887) (lf 134155384815652) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 972892977628856332) (lf 3457297) (lf 3457297))) (node (node (lf 778255) (lf 138551552344160) (lf 778255) (lf 778255)) (node (lf 58829979639883) (lf 7896161322331974303790) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091621) (lf 107759119622212) (lf 139104396091621) (lf 139104396091621)) (node (lf 3227973) (lf 972892978165727252) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355786375) (lf 3506559) (lf 1098969576328527910) (lf 13355786375)) (node (lf 3959808043) (lf 1080943082923098128) (lf 3959808043) (lf 3959808043)) (node (lf 119311307530437) (lf 9150666044325327929434) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880247) (lf 801715503818375176) (lf 16577880247) (lf 16577880247))) (node (node (lf 82208726765350394861289480) (lf 963877533110681628) (lf 990907372917112880) (lf 82208726765350394861289480)) (node (lf 1089971177395601554) (lf 131948912312344) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555817045) (lf 1098955282677751820) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056887) (lf 882782497342259212) (lf 1056887) (lf 1056887))) (node (node (lf 1946378251) (lf 954865386523361338) (lf 1098997070428012626) (lf 1946378251)) (node (lf 138001260109995) (lf 7822239234749645635624) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564549) (lf 1004410480452206634) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 891794094777729044) (lf 3522845) (lf 3522845))) (node (node (lf 6509830173) (lf 1080943082922508304) (lf 6509830173) (lf 6509830173)) (node (lf 1941707) (lf 9298239972726016966702) (lf 1941707) (lf 1941707)) (node (lf 16040911023) (lf 945866978798223434) (lf 16040911023) (lf 16040911023)) (node (lf 3440975) (lf 1062940778772611108) (lf 3440975) (lf 3440975)))) (node (node (node (lf 756683911430455428) (lf 878301992559493136) (lf 1098971775351783466) (lf 756683911430455428)) (node (lf 7315218469) (lf 819747494782369816) (lf 7315218469) (lf 7315218469)) (node (lf 134705007206549) (lf 1004393985495842824) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872528070710125199416) (lf 7231889363602151653384) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5570256915) (lf 954870334661230632) (lf 9002893911361545863218) (lf 5570256915)) (node (lf 1387172460662915092) (lf 6715398554930970476572) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 121510733455517) (lf 118757188689940) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056415) (lf 9002776796880513089548) (lf 2056415) (lf 2056415))) (node (node (lf 8043618171440365453450) (lf 113260637192270) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 565315) (lf 8855392010868080934952) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 14966128688) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 8707628896098669903892) (lf 3391789) (lf 3391789))) (node (node (lf 827429) (lf 6862945479326081286160) (lf 827429) (lf 827429)) (node (lf 43435743043599) (lf 1135007169977778230) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852679219) (lf 1098993765584724050) (lf 7852679219) (lf 7852679219)) (node (lf 3359067) (lf 108856349163556) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 1062950674377408548) (lf 1597575)) (node (lf 22542605918217) (lf 7600878292670588829712) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438020456222074355730) (lf 1080977167783559246) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389566565) (lf 5460866824533992112136) (lf 8389566565) (lf 8389566565))) (node (node (lf 1946296333) (lf 107214061027352) (lf 882803388063301680) (lf 1946296333)) (node (lf 96218744414351) (lf 927841584031383576) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116164759) (lf 1062972116733624328) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980599019) (lf 972885280778911752) (lf 16980599019) (lf 16980599019))) (node (node (lf 83418980732527781374738436) (lf 963877534318641198) (lf 1062968271664152632) (lf 83418980732527781374738436)) (node (lf 1107986125593821334) (lf 8043735265026314502172) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1585337444088922144) (lf 122609103093796) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3227907) (lf 9002839847275296391180) (lf 3227907) (lf 3227907))) (node (node (lf 8117288054694580748428) (lf 119857706958938) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118211393151111) (lf 819750796135940142) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943819) (lf 122610043519032) (lf 16040943819) (lf 16040943819)) (node (lf 3473719) (lf 972878684514353172) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 1062964968028782628) (lf 9463472261)) (node (lf 57728185999369) (lf 8043735258429244735504) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327672045651) (lf 9150666041026793046100) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023543) (lf 7231790284410349322248) (lf 2023543) (lf 2023543))) (node (node (lf 11745239183) (lf 136350381572120) (lf 107759119401008) (lf 11745239183)) (node (lf 7583703081) (lf 963886874261880856) (lf 7583703081) (lf 7583703081)) (node (lf 67626206978123) (lf 1004411577950584844) (lf 67626206978123) (lf 67626206978123)) (node (lf 14020102025499227553884) (lf 6789068428839538032652) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12282159239) (lf 927848737836482614) (lf 1062957271447568452) (lf 12282159239)) (node (lf 1531963) (lf 9150666010240467468316) (lf 1531963) (lf 1531963)) (node (lf 1925315) (lf 1004410480183771174) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 1062968268711362572) (lf 3375385) (lf 3375385))) (node (node (lf 1319055) (lf 1135039060579942512) (lf 1319055) (lf 1319055)) (node (lf 12175328513094792527882) (lf 9150539919346505515054) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1135039063399416036) (lf 1099000917779185732) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162439) (lf 118757188763668) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355901063) (lf 10939531331) (lf 118758396723238) (lf 13355901063)) (node (lf 32438747488267) (lf 9298239956233342550032) (lf 32438747488267) (lf 32438747488267)) (node (lf 121510330785941) (lf 1135039055815114848) (lf 121510330785941) (lf 121510330785941)) (node (lf 9150697582724241866934) (lf 118756382900232) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035244966473436856328) (lf 107212853477404) (lf 129756868476976) (lf 10035244966473436856328)) (node (lf 3825623061) (lf 1135039055815114776) (lf 3825623061) (lf 3825623061)) (node (lf 51133398294557) (lf 81370236190740) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007727) (lf 76972793561100) (lf 1007727) (lf 1007727))) (node (node (lf 3959644171) (lf 102265520914490) (lf 129756868477032) (lf 3959644171)) (node (lf 1532061) (lf 9150404808059149271080) (lf 1532061) (lf 1532061)) (node (lf 16443547845) (lf 1062942977796333610) (lf 16443547845) (lf 16443547845)) (node (lf 3490079) (lf 990873288056274964) (lf 3490079) (lf 3490079))) (node (node (lf 10805813393) (lf 6420169578360718196752) (lf 10805813393) (lf 10805813393)) (node (lf 1810629) (lf 954863183003811894) (lf 1810629) (lf 1810629)) (node (lf 62129722695729) (lf 990902975072010314) (lf 62129722695729) (lf 62129722695729)) (node (lf 3162451) (lf 882798990016725028) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1138699) (lf 927848735286345744) (lf 801734199140040746) (lf 1138699)) (node (lf 7315267597) (lf 963862685005709336) (lf 7315267597) (lf 7315267597)) (node (lf 9003002018649834406036) (lf 801715506838388744) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303956283609) (lf 801715503818473480) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12013707411) (lf 107213658783784) (lf 9002902918560800620594) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 783712103512260636) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16980353237) (lf 81370840555540) (lf 16980353237) (lf 16980353237)) (node (lf 1153058960071049438) (lf 891789696731316236) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 10477894764999764770828) (lf 1117005970372755534) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1614019) (lf 8855401018067335692328) (lf 1614019) (lf 1614019)) (node (lf 8121032807) (lf 134155384815664) (lf 8121032807) (lf 8121032807)) (node (lf 3359023) (lf 882786895388868628) (lf 3359023) (lf 3359023))) (node (node (lf 88859811084653856798556166) (lf 8043537100045640073232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714443) (lf 9150512904345811009594) (lf 16040714443) (lf 16040714443)) (node (lf 16846332147) (lf 14496366687) (lf 16846332147) (lf 16846332147)) (node (lf 3244381) (lf 120952453464100) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 118760409694244) (lf 1335443)) (node (lf 31338833174537) (lf 819734303461523472) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605361361107) (lf 9298239990318203011150) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641320661) (lf 6567671468958578475016) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10537246859) (lf 113262784528408) (lf 1062947375842476080) (lf 10537246859)) (node (lf 96218677297294) (lf 100062001020952) (lf 96218677297294) (lf 96218677297294)) (node (lf 9076798002144061571222) (lf 1004384090159480844) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846315707) (lf 8707754990291166740488) (lf 16846315707) (lf 16846315707))) (node (node (lf 954848892909928580) (lf 95668451147822) (lf 972886384317087812) (lf 954848892909928580)) (node (lf 8120639543) (lf 9298113862040845713436) (lf 8120639543) (lf 8120639543)) (node (lf 942115) (lf 14967046180) (lf 942115) (lf 942115)) (node (lf 3318163) (lf 8707745985290935238668) (lf 3318163) (lf 3318163))) (node (node (lf 778273) (lf 1117012567442522202) (lf 778273) (lf 778273)) (node (lf 1035945575395639430) (lf 7822257252446690033710) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 1004411581708681284) (lf 15772246187) (lf 15772246187)) (node (lf 3391803) (lf 972885281584218132) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 3441021) (lf 134154915053604) (lf 13221601413)) (node (lf 101716168335497) (lf 9298113855443775946768) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327135158293) (lf 9298140915524447191126) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896951) (lf 972858892499451912) (lf 7986896951) (lf 7986896951))) (node (node (lf 11745222791) (lf 138551552344088) (lf 990900775847247920) (lf 11745222791)) (node (lf 1466419) (lf 1117009263874179096) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 118756651819020) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599021) (lf 666609717644263436) (lf 16980599021) (lf 16980599021))) (node (node (lf 31337759285257) (lf 100066497658934) (lf 118760544206918) (lf 31337759285257)) (node (lf 11585104751532957843482) (lf 7600842277067709333544) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1597603) (lf 122610043371558) (lf 1597603) (lf 1597603)) (node (lf 3490073) (lf 1098955282677825548) (lf 3490073) (lf 3490073))) (node (node (lf 1826971) (lf 783705503086870544) (lf 1826971) (lf 1826971)) (node (lf 15772278987) (lf 9150548926545760272430) (lf 15772278987) (lf 15772278987)) (node (lf 7449731119) (lf 118760544133190) (lf 7449731119) (lf 7449731119)) (node (lf 3457353) (lf 1098959680724336660) (lf 3457353) (lf 3457353)))) (node (node (node (lf 22541666230281) (lf 878287698908119056) (lf 801734195516145706) (lf 22541666230281)) (node (lf 1053944579064422562) (lf 819740897712504856) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121510599237829) (lf 122607492390962) (lf 121510599237829) (lf 121510599237829)) (node (lf 66528440295481) (lf 1098953083654012936) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 9731940489) (lf 1134996726765027356) (lf 1098999263142838320) (lf 9731940489)) (node (lf 7852154901) (lf 7600815248872875294748) (lf 7852154901) (lf 7852154901)) (node (lf 68725987057693) (lf 1004403881905946644) (lf 68725987057693) (lf 68725987057693)) (node (lf 909407) (lf 8707610877302113878028) (lf 909407) (lf 909407))) (node (node (lf 10537361547) (lf 1116994973108994106) (lf 1099008059235991656) (lf 10537361547)) (node (lf 16912957596) (lf 9150422822457658785832) (lf 16912957596) (lf 16912957596)) (node (lf 7986815079) (lf 107758515421232) (lf 7986815079) (lf 7986815079)) (node (lf 3227943) (lf 747678905225494548) (lf 3227943) (lf 3227943))) (node (node (lf 303139) (lf 7822122127965194256400) (lf 303139) (lf 303139)) (node (lf 1810573) (lf 963870382258569270) (lf 1810573) (lf 1810573)) (node (lf 13577380161132323242032) (lf 1098989367538212938) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3342675) (lf 118758664650788) (lf 3342675) (lf 3342675)))) (node (node (node (lf 5033517067) (lf 981891930814890000) (lf 7305793452179133595690) (lf 5033517067)) (node (lf 1351139265060618252) (lf 1116985074618007576) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 1761367) (lf 882780300131205128) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284696) (lf 118756382998536) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12013756563) (lf 1116999921246863400) (lf 1062968271261499442) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 7822239228152575868956) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826911) (lf 91265840758820) (lf 1826911) (lf 1826911)) (node (lf 8658067553) (lf 76972793659404) (lf 8658067553) (lf 8658067553))) (node (node (lf 10478164982626875768844) (lf 981901273039798307) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1613893) (lf 8855419032465845207080) (lf 1613893) (lf 1613893)) (node (lf 7584161833) (lf 1004411580500721714) (lf 7584161833) (lf 7584161833)) (node (lf 3506479) (lf 118757188304916) (lf 3506479) (lf 3506479))) (node (node (lf 127005338443943) (lf 9297915697060171284496) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092016033906830) (lf 9150539925943575281722) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 134154915053663) (lf 16577880243) (lf 16577880243)) (node (lf 3408225) (lf 828760191729549348) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p35856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10a61be8428841b0794106420983ca0822107c1e5041d098e0f38262a2df02248b742cb83d20b2a167c1e9059d10c61be843088570df4215420783ca081a1cfc379073d128e28584a28943142c250449f8a16127a169c1e905a50b360f482cc85a307a4168426583ce09921d0c37907410e761bc839c87330de41cc439b86f20e6a217c37d085d126e285849a893b142c24e44cb8a12132a263c509098d131628484c489931424264521386f2484a8f4c37d23d1479e0f391e6a3ef14fc8fb519f8a16467a885c1e9221548ae0a2922990021cee417873a819f073404b80cf034605da913c207041a15b4151522580be3a12911c1c50ded488614f80bf016e01aa90fc52f0c591d9e41787668fd7201c3f54795905e1e5290ec5c70bd1486e8da8764a43315c434052178b5216bc2a052158dee0a740e3521380b215cc1d05211817e02ec011520f8a62005c105520da41a10fc21d8f9ea41b3ebc2239124885b0df4216520b816e464a893c43f224d1f963818505203a10343f787f1109220f43fe87e50a26066c24152098e0613748a89021839e20240bc874f8f561d3a80ec1590d26103425e4f579eae40747a684392041145e2808516870f00ec1c352078b8617042a052058a021c0c289866524072004416c82f1059454628081cf09ba144a89acfbd226a10f48a852018dca1bac366442d8c0a040c21651ff96e22afc02f8a3ca3fb1c2441b910f0a8147ee1bd859f0a8147e65688b8700be29428fbc531002e08328fac0f9085d47ce007801700d547c688791eaa3df40cc21a901ea3db142c25551eb809a08328f4c5090a1610a2887c5710ada1bda81ac37d01f210b27abd0351ea610d47ab5035888610f481a48378e12443a408c37d08591dde41b87768be302b414945678ace17c417a852103f21c8c40851e78b3e023413151e58df6184c35a51e3854247862e785cb0a8144fe89f912d074e447a89fc3a9074a44fa8efca51012e2cca8eeca69012e27428edc3f70791476637586e30d09475e31785f908e947562a683808f671fec3d951d38cf611a4090835d0c5d47462a986c70c59473e36484610c5d1cd63d48734a39b14b429786a6a397149429386a6a2eb15cc8ba51c9822a05e28e3c5bd06ca0acc0568290a38b20ec41e8818a38716f42d285dea38314043828514a37f1a5438386f6a37b0de4286850b074146ee081843085f70d8c17d51b986f2014c06183a08593008c09982c9062546de2859177004605740e351b590921dda8d9c7ff236320f43a351af906e1f3234ac6970d2a15028d6c5970ba5082e0f2820aa2eb07948ba51a98e1e0cbc1b651198346034a88bc69d083e131a402c807100944561b181f30b7a0a4c0d382fca22700f48c48022a2231a4c0ac833c8d471a8c887c5c10ded442e3028103059d404605b8e9383b603923e0c08b0a6614c4296826502ca008a0c6d115202206342aa910f222d06360c687c11d251a1e34d86f68d071a1c3728682a1cf1c243664f0f8fc6212439b47c18752442a0c6cf0f222e1554885818d0f813c3e78790109f2f14a4291839c9e1f46a43e0d0110f824464787803905ce3e5a787d0111e1e1f0488c852b0a52008c17382dd1f2e03dc873510d815206040c481c69e1f013c8868f0f0746442a83cc347038d03760c780dd01513c3e3e091190a5614942aa9011222e09bc16e8f0f20f1443e13a90a68f8344448088553222e14ac29287c11f2e09bc83c82db1e1f098c1a090e68f83155c88591150a5614a42918d9707460ea48868e93009e0e7401c83fb00464624071806c8e27195409d8312831b06348d6910e831b4454889818d0f5a1c4c3e0836f0a4601dc00e8011074644341ce83eb076e163483c80851e1e404413990a6a22700d4808418d831a4464888c553222e46a4808418d86de150c1c084332342110421d8f97222644448d7801d0a4e0064217816b085a148c00880091b2e0e7424a80bd038e063409251ada35a46be88683a3222946b6291801d00220fd41ce51ab8f8220d43d651a984de09e483c80851e1d469e008800900d9469600880092347037c03651a18a9e00cc2238380a33f195409d849ea33b04b431d8149233719b48ccc73f100e20ca8cbc469024146560db81b5054a1bc418a51938b8e0a928c8c363025618f417e866d231f1e444248828824f1a642634121824e002c090518da31a09d41398e28a31b386413b8e5c80eb0214054407380ea001c039518b823a462607a80f3038d461e24c8656a30b14342e883fea2cf07a48b34763a2ee071a391c7230ec51ef63fd87bca3071b842f08847106f212440b47db906a1f023dbc7130f6d1ee6054801902391c6e38d87da8e2b1c543dc47c98f8a209c3ec475d906e1d7238fc71f0f914606233917e8eb720d43ad517f86ee0e1a8bec0f908a604928bdc0d722f3200c397c81f0e5d45de09a8139004504ce09b8133004545d602c820c835b06b40d18691067e1adc8b9c79d109220e2836c0f7059d18d603380690045033e04b80ce8c5f18d4293862e9dc33bb4770827920d93bb613a827304ce3bb28b8cec91ff609c47e8516f83ca0a5c12e516da07a3fd413b8ed2a2d7412c7fe82771db545a613c82751e05459e07b85fb059d3a761d183a91d3945960f2852f058e083a8b1c05100aa071a8b0c03d0249) (ReplayFast.packedGroup 6 0x279c93584cd09a22cb41af85a50d4a49cc0b68b13099202bc2dd83ad25ad4c0616682cb01fe445a97fc57300b20e7a97cc12b25f149ae0ea86ff245a1ffc4018815103a49aa88cc6ff039e137c88687ff100646c440a872f103a4462411c0c310454bf639387b4a5f717442045119a2322954935c5a524d5446604b9118a5f30c7495352f78f8a1c5a97ac0c308114bce01c91db00454bc691d922ca5df15bc1cf52ed88e245fa975c0f702454ba629285350c614a2e130825d0b3e4a2a973c5a50dfa471440f52e58fce2002971c13306691fc63f887fea5c302bc06952df8b7602bc8e152dd82ba057c31a52db82ba057c01152d9825605228c8c6db0909035e2bf80630bba464406b47518e5e1d4296bc5df235e0fc2964c8170bbd49162bf806324891f5636d85de8f03145c914814a8e6716f405687d50f9a1ccc3c0881725914b5628b92d38b7a02b43fe8803236a1cbc40e92c9a38e4b2406952d1829a0cfa967c64d0ded4b362df83f08bff17fc37b52cb8b7e0a42964c2710bbd4b1e38f8752a58b013c03652c3815a16f48e152c18dfe48b295fc1510d220cfa95ec59504bd4aee2ab917e8f7f1efc40152b9849e0cfa95bc759256b1f9c24252b380c203522f1c0ab0346178a93bc16324ed4ac692985dea55f210c956c8050a1d4aae2d083e8a55304ac953c1d500c24a9628b922902914a8e37186e70992131c8f3842124220a8a950c0a70236065a91ec705247a470294ec09725394a7e14f82a50b96098a396c73b0e5949fe030927f01ad4a7615c80ad049e034c8e3929ba36a1ca294cc0b107e54a5e26f9264a52b1a942655265839e0ae404b91c124ca200c0d1872f01a54a4e1c592918c8604c4242525f8b76497a947d10b06a94a363a4873b02894a2e0b684c8908b1adc3a7c74f10894a260ac8693067d4a1e774827921194a1609481c6a5070134105528181aa49fe39788030a2d446688c817aa4fb1a6432a86f6a4f7058c26452798d1e12fa93bc3bd099149960e79264a4eb0f04047524f8d22207c2de824f102e46d43ce924f052106b634886b7035a20e48da8290a4e70ef4938c16d0d4a1322937c10d02f149b637884a08bc70cfc12682a28bbb178c36885dca4d71adc36b85dea4d302dc15152678b6a18a43665265a382498e8d9817aa4c302dc923525f815e0fc292ec4651fe9496e0a8817aa4b346cc91652578b760e2c1f95255a3621ce2929d2490a2d494615a8e4ca49f068c19f524da3b601ba925d22d2493201441052478b8e0a8a411c5d105450a4e2df82928ed71dac411524581aa46442f0524381ae1d2e397874aa4831c6c3d844bd8d1e12f28e2d1c50d6d48fe916923d8d6e48ee40a87fea47345e406a523784463fe291ac0a5032d48ce3d98752a4631d5c3fe522788c604828fec7210ff947c60ec836ca3b7012402581c68e3b1c743a9517ba2f647028eac1b11015470e06985df23231ccc4115115815e0352886c6ff203b137c91648519dfe4384138906a909f20742ef484d8b8e0a82425c7a710112126126833e908f040c30282d0907b001c0098124907707948fe4837807a443241ac37b23b520be0f292268fcb18ec3f2456783c2159a413c1e523e1209615891148a271c0c289481f8dfa470a403c32323211fee281901c8fe71a5c41b45f186ca17c23d5c36f23a9037601b80dc85230d9414843bb86e60eea17ec36305f907e60f081f883eb07840fa41f783c207da149c36505250a361b2828c876f0dcc1db42ff86c60bfa17cc36305f10bde1b182f686770d8419d429586ca0a52147c365051d0e061b7838088270dd4209439386e20e4a207c375081d105e1ba841688230dd420844bf8a0612fa1f8c50707e11d1e3d587468f4f1eac3d3479b8f561e6a3c0c7ab0f011dae3d5876a8e831eac3a047338f561cca0d8c80703611d36403874c8fa7201c3e947a9900e1fca398c8070e611cfe403873e800b1ea400247278f521c9a38ec7fb0e391f763fd87dc903b207c40e47d1903e1f423dfc81f0f7d1df640f877c8ee7207c3b947e1905e1f823c6c82f0f191f9e41787e6902b20f441d47f1907a1fc23cfc83d0f3d1e2e41e878a8edf20f43b7475790921d5a390c8490e411fbe42487ee8fc721243f147cd90921f323cec8490f391e464248790901f205441247f9902a1fe20adc82702b51fde41387f68f8b209c3e24785904e1e123aac8350ea91f5e41a87d68dc32144370480d90961b82405c84f0dc11d6642686e08eaf211c3704521901a14823aac80b0a411d4e407852083631d5c0d847518eaa06c23a3c75903611d0e3a981b08e431d440d8415b8e86056a002c72100091c7638e80048e331c6400247178e2e001228ac1cf0a0214543ff883d0e8e05440bc883b0d221ad43fe88490f3a0b7c19e522f87ea0f2219cc36106710cf61b0833c867f0d8419f44bd8a0612f2241c505090512062828480890b141424243f38a0e0fca1dac37307690ee61b983b887670dcc1d9441586ea1052916c5010a25143e280850e8a231404288438786ee0e1a093c509024d47ae0f291eaa3f7079c8fd51f586fa47d28e0c1d5238146ee30291baa3430dbc8d04f97809e3e5a888c3612221445e284911687ff14341ff425d83ce0972130c1e704c1097e0f3825e8987142426143c986f60f22836c1e920d9)) (q (ReplayFast.packedGroup 6 0xf3c26d84d503061324625523f97fe493c5db5225899a13cc427931725ce2f225fbc6a90c5e49ac15c85a517ee186487283dd21be136c9908ad097ef2afc5fb8b70a44331546048c3703aa1a4426d861923f348b48c8d23b0d69446628283610c860b0417d90a98f361b824a3c0af015a2eaa3eacaad249e2a4a3b7c43108f5178e316847a88433a141d290c28473169437e81c7060e0a7c152824d0b72177c40b88190f3a1dbc40a827d0d6607ac16e833b16bd06b63e687e323220fca082c23914a229541ab85e3145e04140d684d1149610849278a10884313e40b192a11112221c210932726320cd20d6c5a5145e1bfc3ea8a110b7a093c0d647d58dfe28bc34885a50d6e210440e88390f3a1da42ef81990b760cfc51a824d1045041651786910bc6222444385a5055a0adc50889fd065a27440e9876909a2292c0b184f9254204123b4c6ff247d1cce15281fd04060cd22f1c889110e13e41b68357145e16942f1873309a2292c0b1924f25424a8c5084733945e1a4437f86b7108620144e881d32459178e1ab8a2f0d2216941b686ff1112221c27c82ad056e28444fe926b14460b042f1879d10721adc26893251495178e5178889110e13e4888833d1496053498f4239a23242a439985e306ae1ccc18c86fd180e1a442d28769170e07ac15c8c0715a247e40e8924d029a06f40af91c704722f223b4c2b9180e0c6427c832d15a22fb4160812b0ed2312c980909f128e058c3ea4947980e2f2412792bd20bd1f5627c92a1135626a408247698572301c88887a10f461e5440e87d505f5178e26883570bc6058c27c91170572169421082d125421aa43b48335128e48949278aad24422d7a912ca93169648860f5805f2499251e3b2932703ce079429c852b116e23f491085b724491da63b285a50572075418c86fd0d520cb43b49319128e4b545d24c03a61a106437584c6928f0ae437e924f15264aa45cd47698a7214ac4a3895f0b6e0b0484f476586fa0dec26245e38b4a0ae437e93171806493c5e281d506322b2c2f1832d25522f9a2f1cacb18060ae45c081eb00be49340de815f04734a7c0f882390ed21d943b387310f3a206c06a85df0b72178a926c4f92542341c9268e4ca64f4844993442182c613e408c8421032e0f4426253278a12071c099830726361bb41524105a6024c6408c8421098a131c08291e70dda070415153198a1248440e393190dda172c98d802304c6015414f531985460a948f381fd098a106409e4733a1520d5c3998c07057216949278bc926322b42991c0c305494c661ab932124d64c62990cbf7170d4c66603932317d9471e12791c7261e0cfa399c36d06ae1bf40ea84d105721ccc99082b9249e0d5c1b684f926322fdc5c08b4b11fa23fc9924bf7864a07ac7f5473385721b8c27c895f12c2300c0b1927709924a845fb83ad254602bc2dd83f10e662e9298cc5a506ae0db427c924f26324c8c5f38b9b1292251c992c163263d4c8e27c831d058242b484a83d905960b3488581190bf611ea98cc36d0dc61b941ab84f924d624a44958bc502c6445c98d84c7254204cc2109318a64313e445b88bb155a2b2c927816315264c7e95092a2a15313e442790a90dfa0d5c60382b90b4a1a4435b88390f3a4c7c1968b8703d63fda98fcc0717da0b04888909b2602312a854c6fd06ae301c15c85a50d2242a435b8839236a2b4418e832517da2e1c9358bc9049e471a88ccad518aa075437f911906da0c6428b880110061cec39792f917e20cb45c5805f056a4c1e0a481a701a944660ea86ff0a021b943719119189e1344347922d10021ff43ff873b102a1ad4983835718114c1e3ce815922220b6416082df17e205140a581a700be4c1c1968b8aa63b190c17d530d8832131424f83c522ed44660b181d509f249dc26484c7183a0eb42058419015e3114096851710021ff43f387cd09061b6c1f84845a2322ccc88c8a5122322114986531b878a05ac2645313807201b495ac0130239211635488450c5e4ad2982c619022a3ef295acc3309c24c4a92ad25502ed477e37e81cd0b4a025c8e147cfa56a1f3a422c845099a13646259305108a136462584cd0dfa301c3488409039a301c0a882b9077a477c5e480ad0b7a49145c3931b039a0db418c832d15a22fb40858061025603543968140a637301c1b086e50dc60da426484c30376059c20f841905a2310c189850517da04c432191d4a3bf0ef441180c30ba20a941ff80590ae60e7c20c84c3098a1a840b58262908b0ae442291df1dfa16941f090dc908b13ac62581530d1e211298cc2d106254c5e348868f180549ae196836d0dca1b9c93548458dfa07342d2809710894c563a7817aa6270ae4619861921be477c78185a507ce4392988c74d0f494c3e3cf8778908b21140bd530da232315291ec14b0e5a03428e0c73b0e85213e2d282b90dfe470491e88030dae213a985c74f0d694c2601e80a88a2b137c28a53078f3a4c1c19e82c117e14c1e1b0879d0e420cf409492d7857e0c4a88cd11925ae2cdc15c89e6a5af1bfc0e784df221a14543ff881525ae295451785a50d6e1ae43478619149628f42759305a4e61022981c10b0256051296bc1cf221a1ffc8d884df252e025c0bf810b15a94b1e1f983f10ac24b1c1dc526b83f60a940e08314a2331bfc3549119166e) (q (ReplayFast.packedGroup 6 0x116ca0a4b1f8a122c7c61784d3186950c6284850d285f02342cf83c8a85b1b2427e542b8bf60b42a14c0110151509e28584a8a84b20b4336541b8a12506aa11c50b0a12503aa10c50b0a1214341cc839b0a5a00441e4541f8082119c091541d95a6184c5684a6394c6507456384df1599507626984d915a5506e55c8abb09a62982a0cc681095d4b2e05892caa62f16cc2044e0f8a162ada6fcccc9245935be2d985e89a4f142c28484d109b6308261fc50b0a12309c2678c3e999349242f047cb8d264d9488847239a4e35bc391827319911c8e13a83e11c1d15e628585090a1a37e464785770af20ea41d38dab1b82484c1cd83991a7e010c00880130a5a14bc0f083c9086237546f183d707b20f6c1b98df51bfa330425a8587004a01ec1dc87cb0e3e1c8c0028753262e03ac07885ed05e233c46c291671c015016a028cc8a82f013403854158a161424a0854138bf247a2a08c0f90855503e1be91baa81b142ca05c659095d502665b92131949501e027839aa80b142c28683a3196e0ea41cd804f18c9500e37f86b8a8032c7c9ffc4d1162d4ff60f28242a7f7140426d86110a2629ae901866894c7298c5358a64a7f311641c353f78e1a1a12343c7090d0d1f263e493d0a7eb011c0fb53f384da39d2716d3f305ba0b7c71653f39c6a0b9c72753f18a3a10529f7c34123cd4fb634c84c2a7d714bc10653e984c214b410553e782c6132a9f2c4b10c9212a29f1c34105a14f86180820ca62f158c98b47858caa4d1a3afc7850ebd49069208380a7bf00d42a88380a39f19ec8e753dd81e217cc20a53db8aa618ca9ecc67b0c5d4ebe01b93aea7af14d431553d5896a10529e9c7b323414f4603d84b507714f3e2288684a79b01348ff53cb8bf220429dbc25f276e09729e4c0df23fd4f1e0969341233346640a253c588d21a129e1c5350c594f062fc80f908ba20429dfc0070026048a9dec2cd059614bc009820ea777141c05881b0a77315cc02c820ea76f14b4008820ea76b196425853b3890e4ec6027839ea75f013c8d153ad8f321cfc0a253ab87c217a29d4c5fb05994e9e00c8122a5db010497653a5890e40d2209c5f301e2104a9d1c0f902454e862ab8465070d4bb62ab92eca73f01048bf539d8aae0e1a8fac5f923e94e6e1b086910ead4e667eb83a31fb1109e297839d084d4e5e0f381e50541109e21384a2a72b1c342f445ff8c0617fa9c9c63d05820c7c17c53918d221ada9c7c6210c5247829c6c5bd05661782966c0b125994e2e37286f10bd14e26268868f270f1bfc0e7919122194e1605787e90fc61f443fe83f30da24dda9c1c16d0d4a131a8fcc6ff23f14e060e980610f014dfe05980b500454df60a8937b8d220cf29bcc653062d4b860ea92e0a6ef075428b53758c8604c417e537383b64dc6199935ca6df0d5c94f536d849e4afa9b5c4df02f54da6096863b09054d9e3ca87a0a6cb1e7c40650c1a1820e9485b536389be2dca9b0c22b1ff14d7e91d86b8a6bb1c3c1b6535ba6b64d7480a822721554d7611a822f1fd54d6e73c8e95045239429acc51726aa1e6c4045113810a079c889535789b2135c61a5263839e054c269926324594cfe191933ea6ab0c8c095863d05f94d4e9a9827904ee3fe29a9ceff04ea3b5a9a8d3511de609d4766535184f209dc7f550179e2a09cc80b534fa08e43841398f3ca69b18ec9a08833100a1fac28b819b09054d2e2bd8b8ea2db45b49a5827904ea3bea9a5d0d704e63cda9a4c5a50d714d1e09d84a294d7134453553458d1e1da29a1c1d302914d0631d8668a67f04ac9984101820203f40e3533d807601c299dc27720854ce620c849aa66f122c23d533580120044038533395ce0adc59853318e064a960e992a4a5b3018496c532f95b21344565423989f24a8411c8022a4eb1c142d2868f09a21ada0afc15f017a49d298ec13126394cb60c59188a6570214994c59504c14c9e2fd8630a64b0ad404b8ec8a5931d5c9645323815e0734990d10d22f2034a96fc70503aa4b7a162c0bf04060a92161c2c505861c6438d84148ea31d44069528183aa4a0298fc0370151490e20c849ea3fb490c0bb40cb8a0204b48fe8516819305441b081cd019605dc06480cd0e861cec0a040cb8e921d1439d872101960502912d22502ce0b2a98cc5530c594c5e02281f8a6231744991530d80c20522912d10b244a0b32980c59d04c54b9e0d0833ea5ab042c0e58178a5531a3c35b528da51a05fa91fd31102f1211616e8e86820b041442252258c06131a8ffc03900d944668ed806c98231f44401423982ba04640cb4105820a08e452a8a3d06ae28bc60889d0a2230b048884c118d22186437e8a5117ef136c0e991f884730d5c11c4bdb826244623eac78b0e7108e608287d506321aa43178bf70572489411c8bdb1866301c5f6861902220b04850924d1f0d2f6e37e884f09b64aa45ed4239a44a074415c86a90c5e0cb411c8c33170e18645ffc1eb1ff908e62d282b90dfa213c26d84d117fe48fc8ff8c2d0d2214240b182390156030c06a8c110e6216ec41085dea49b03dc1655221827612825fbcc550dfe48823eac36d0df21aa431792210faa2fdc15c9225249a30cc5f68619063a42ba926c6f9109e136c97c8bdaa44b2b4455f84db109d1f5637182b90b4a1f54912923f0c32044487290df1f0e) (ReplayFast.packedGroup 6 0x6448b04c738cf611a48f64c61a80a32ca62ec301059910ae3918001193e10ac1ed8ce2810f14242868087079126761d18daa901f064c090472583aa45ea076c0ed16711c7e6ee84b51bd91c6638c8b38800300041e787250e3e0004a1882711a0517ae2f58d1e8ea7185461c47258e46000467d94211b920e8c6fe802d1b6510ae21583a319cd1c7e00082730e461c7ca108d648e3f0f2c1d18d608e333144076c4d318ad00060768273000203b41ee82791ae51abe07b811c8bd7118ca13455d80ee146403d80791aa103b600080ed07ba34aa076c5eb01da00040c9855c8bd70004076846304ee35a22bbc1930a1211bca16455d824203b228ecb1d012e28f228cc59504c50dce2b1856101df34049098d1281db000407683d719c60e8c39140ed80021c8c673943718d20f5c1d48ce280031c8c076800119ea33ac0778ce306e6339c215d437075231a21b9c3a319c504be0978c2c81df33f439180ef19e104be61984d3163903be2a380e719da17b421b812f19ce1584077412f8a1614341cc855b01df000c1ec858719f5039e2858509089e10aa000c0ed19b2000407380ef005a50cc39186e90de619fc27f850918c238046f184b5133a0dcc2ae40ef99b203b400080e728661c8c077812f1c02151c6f185ed08661c8c2bb800306e7161c1ec8dfc825f380437786e90a12378c21b84b507b21b34a1f8dfc81df196423391ec81cf3754016c467284d000666c80ed0e4617aca26802d06de1524017800101ce37446f084350bda0e043d680ef0eaa077c68b40ef8a1614342b185611a76484c6dd40e78e46152407783a901cd03be017843527a246ac1c040e78e465134073400199b203b42f5802d0e46513400083a901cf322ca1b83a31b79000666c80ed0bd600b4391800128c203b40008cd90bd600b43919437074636ea000ccd901da17ac016802f0e46152421a83810f5a1f5c3ad851d0a321ba428586f30b1a12d49f184150002039c0778d5b1b1234bc1d48c9b095e1a046b38d49043207e41a082f1059503be28e80ed19b217ac0168435005e1c8c2a483810f5a1f5c25a841501ce1f6c03d83b527c616343d887f9101e1ed4393858501de0dcca0683a918f231cc09783410c370024131437380f6142c02d8039281604be30d86af023a05c404c84e504e602bc94040ef8a3a03b466c85eb005a10d401787230a920e043d687d7096a1054077840f025e039c3ed807b076a1ec43fc880f0f6a1c9c27f83730072503430d86af023a05c404c84e5015e075428b87fd18ba1c821b9c0ed19b217ac0168723075231b2016c02d1b45000e25a837327a21f1c38f871b0ea6000c20a46ab8a1614342b185610abf34dc9098d9e8abb10dc25a85ed0a8e0dcc9e887c70e3e203c38d87530c36103c20a855d0abe158435586af025e4ada016cdb7289a369c21b872300f61ba437983910d0247546cf83a70ac232046b38d3703c2011c3928d7d005a1c62392cd671a6e00e403d80f7023a05c46a782cb0e4a00b60168d0e8e4b0bc41988073018e343c04c82190e4a1d6c0fc51d5a89a369c03d850b0a1a484c1cc839b1a6e14bc0218013009e078464080250e3235f41688d4f8682343c1368d4e8e330dcc9f180f10e3117ae2f58daaa37b12e425b91d48bd71bcc07686e90cfe33643918e010bd6198c6cb91bd2556323c1118578a55700e468f82dd1b0a508c07b8473024546f63918d831a7e359c8ddc3a7191d360e285850d1a7e484c6e04d678072354e11f94168bdf142c2868d49242637322f5ce01005e1524284844107021ec44078d5308e630b461984d109a6186c61d8b1d0bd617bc2f6835b28ae360a6a9c50b0a120df48dd8d1f05ba361266ccd6b04e6348a1c8c50b095d03b666c87231aa6517407694271be903b6076839118bf10d44bfd4271b550e46a09850b0952378a076d2ab282603b425a83908fbf16542db40eda82603b41c8cd1b04e6359a076c09107d24aac07685090a1630844bf850d181a154c03d83730d8e343c319802d0a5e17ec6be93e301e21f7c0028043072246f46cf40ed8a1a14246068c2901220fa42a985a1255601ec30484ff0a9200bc1c087ad0f6a1ec43ed87d70e4e1fe49e893e30a3a162c20a80ed01de519427480990d521bfc05781d50d6618cc42185fb18be06c2a32c509185202441f4817109be1b1c58f545f8e0a4ac2924d2490bbd4aae955945ea8c71b1c319545fa8be3772a30c3a9190d517e2a986c71a2e18cc31785fb1b020b546c9867b1ba94aae04892aaa8bb155c9cf545b8e4e02626a9d42719e133666a98cd504e633629f1c4b527b9354e2348df50e4610cc238845d08d24f8c6a98dd528b609b4687545b8b1a152401783810f5a1f6c9e88d1b04ce359aa2cc5fb28af03dc16853e388ba11c4219872328ae343c6918d1b1a2e15240178381096a1eb43eb93dd1a1217ec07b93e2a8af11a4a2ac2731ad1514e2fd93e2a34700dc8d154518cca2c864168758961f12d4587838b16411c6638d8718a89f480c336544d88a65052a25c12d03a61bfca24d22b2459511e0e99445828a1cec4008516a88746ac3d55441809e46f2a1fc6b1185d10ae21591e90016149c8bf543d88b2504aa1dc67b23d950e62ab8465273d50de285850d280d50d604881b9037e14240838175032e12d421c8b16a867)))) (q (q (ReplayFast.packedGroup 6 0x532e1a08d68a9930b7c7e254c7830a02a23dcc03d0f71531625780a322ed530e02b94c1a53e41e414f52aba56e0e6400880bf25564a7c1a3829ea97f01c4a5ec6f50022476ca5ad4b528ed52ee183820ca973036429285230dea0e94815903b07f252dc1cc85d328ee123c83c8d68a96f0fe402c839ca96b0d1c94f54b3a08e519472e54b19cae407c1d290288f7f1efc28b547d8e0251f2a57c34701164a7aa56c34704c552ae381948aa9531bd416782cd068603ec0e354a7810a0a7aa52c10b2889528e1ac82d09e7f3cfc75f82df1e0d52860a281a102ed527e0c88120a93b1bd40c8918aa90f521ca4dc1c101c952661d383a92241525e0ed836ca92b198c8ad54938c264472a48c69324611ee60c887b8a91f0064054548d89ee1b32946c10b03964a32a45d44f0a2d522627d8124a90f1494291947101ca45ec05b85d2a90b19ec25854838c7a19b2a40c63d215148ce91991a0a407480c28b547f83ae0294072547d8c7a51ee2ec866d28f320b440d5477816e0a7aa3ac80328e720742ec502587464092a38c1b3037a0392a37c04f073951b62e892b6a8d7100c2e9546987f24adaa33c4330c5d51961d3902ca8c3100c14285d2a89b0fe47cb54358a4a148ca1a5441a04a0ea472e543f83ae0392a1dc1cf268950d614c820b2867004413054318532097a3c0c1d30f01032e0e980ca8e6702fc39952c385664b0a969c2b925a549fe0e8927e81af0aec06b48358b2e20d2164c53b059135262678d48a85b1334a1a53fb8df64fea9a2c4d126894d3e9a9934ea6931bf49a4536b839e4daa5fbc6ff17ed4b660e892d8a60b138498253f9855650b28f6c0ff23d922a60e788a89a9f134c6a74d3f887234fa693c02f070130fe6938c3ea7770d949dd535789a64d5a950c4f92541499e27b92668a271404289481f855a207a100c71106d904de09b82009beb19546fa53a58aae4fe293bc453274944360e7910ca3eb13cc93b4d4588ba47d22f7c5ef1a8950b61548862846700340079206844b4d6c11282331cb5503694f825ca81700e409152218caa48829f8c4ef27e1502631e82faa80b021404082a2a80348b460883f2a7e310649f0c163098d4f5601d806ca6c31bc43768607240d108e34e8422a68f015c1cd5341837606d40cb442382c6108c27984c6884f004c09a8426a56f15ac1ce52ab8de2142c09c84a12427014c0e3420184020c52883c231046e4d8287bc1d7016a071a7d5c56303ed3e367c682dd05b63eaa7c6cf8d05ce43da7c8d213220e0b9c7c8521385ba0b6c7df51ed837e47562ff82d0a2f7143405c81c69c1707941bc85730d2937d69a3813b08a21282454c4d32459229e45388a90a8137b625a93e31bcf13a43ecc7f70fb137265348111163936f626e8fb49b7707440e98a509b3f0b041764d7f8b9215026bec5a50dfa177a6b9c0af0b760fca6b4c08504c5359637386ed0d993586383867e9a9f054c6a04d498ff61fc42884d47839e05e26a0c1cf02f534f63819340961f0b9c16f8d0892ff03bc0dc81bf12fe34f4a1e8d411982378c000810707ae065c0008df502ea142c284850d07962c3c6ea4d4187b634f269fc0eb27a934f64bf899d01dd34de0c88085261134ce026806c92ff142c4bf8d33085525fe652897f1a6e36cc2a98d0f0d8e0b8416d8d8d1afa19ec69dc5fb0c5934de4bf8ca51a1e09d46b04cfba73e10aa67ad40116313296232942698e70d0418947558eaa161404346ab8e06498a2f7c0ef0d5617bc00083db194917be07785ef0d5531be25a93f127a117be6378d3d0bde34fc0168c7308ca117c6a48d410a8e17b41ed8ca507960f6469d8d47193f161c0014c73a84e34fa637cd3f01de039c355c3a31a6d17be21985ef0d5631bc1708c731b1a50ec6d54c738866504c221843d1bc6379c8e78d9498df1aac2f7897f05ce36da4bfc3a301dd1aae2f786ab1a1e111c69746ab8d5617bc21980ef28260e8c6d346ab8bde10cc21e897e8bdf1aac219852723d2155c1eb85ee8d5710cc1c380ef08660e9ca138c8e8bdf17bc705843f1bcd17be22284391be115862228e008abf10e46f140ef8abe142c28680ee8abf327c35585ef0ac231bc1d48d830abe119c173842a8d57353c000842b19ea360c2348c730d5633ea6a7c2e119f6360c1c8c67b0721157e285850d0abd1aae01e82d50d5634e60c88d3181ee049264fd4271b05320e1cd800722fd1586a1b8d130ac2037c67a82731ac915862868409286e344c37a86e91aca17a41f0827319e90dce0c89308805b156c2b18561005a31bca208d3906e610ac64f86ab1906359c67d4c9f8ab6158c2b0802d18de51041b9842b1a9e33ec6b48c9f0bde11a46c143738ac615840168c6f0ab634e41b982db05c21aac6988cfa99070b541b946ab8a161434641402d8ac2158c6c1802d07521aaa016c5610ac6142c0168cfb1ad217bc23284a8993f15842b18001085633d41b982d5193e35fa6b4c2e306e500b6016855b1a0215842b18d690bde119433d85570c6217ec6bf82db06e535a61738372805b00b42154d538076354a6a7d4371a7234c611f804d27c1320e6bf92131a6131be285850d1906484c6374d3388d212a2680c50b0a1a0e6267dc50b0a1a36449098d3299eb142c286940899b308fc8f543738a1614341b94cb3810a098264fc0f718f3) (ReplayFast.packedGroup 6 0x9d41338e469cd739d414c8e6aa2f318f4095805ca28b0db40ec835e9c8f0f6c97d85d319660fe47234ead9d5a44dc1d291449d23075428b917901a1105e2b493f483ef03c43af8e91297e09cc13a8eed286a3b7c10981db290e513479380470ad2031c29281f7050a097c1ac835706822e145c68ae91e12073c16d950883ef105c0fb54bf84e609d4776943503b6521c06d86e7292e1bd4a5f934f2a2253ec082951d038e0cd41818f08a97f50d437381db292e149c292832f29523c24a8e8071297e50caa8ec0392a030b6c76054d381fe53aa748c75f01e2099c13a8e90a25f026c0c2951c9d231494291946b0dce525ca8080b70146027437381db292e14a429186f507b63a4408291b9038e4b8ca69912ea62b054c98a92a8a25f3a9c89783a522813a4629181f1286a52dc7489083a10e0e9c8484e919cea50d47354e479cea420c1d290869c5b38b472382db1d2154aea7984c8aa3b076c3739497016e54749b7417d82fa06640bf46678c261bf43a4874d105a210c8f286b90daa199aa94c66f10661cfc0a5c14b0336051aa93c3a31e4d549608a9208aa473afc2eb8ec0aa4306840bc551d8dda1bd437386f129764852a8ac8390d65424e26f910d24764d227c9cf9305ce0b6c84994cb22113e4e7e08f6f05ba35a41a08f92aa13137c88691b302fd199e2eb8666aa0b1c0c3c054b3856e0ae44ea45158dfe1452a36cb8d15d24c145b7507b873a02fc14f47bda9fe0164a3640f18dce03c43de907b06da06d4a598521048631ce29285230de2013414c943118e6083aa6ccfe505721f72a59c6e7292e4462a30c4f907d1113625884af089a128aa20c1650c6941ee3de80f129b140de7ff82df1e9540c65e682ab14a93f967f28329063e27027f2ca23063a27427d5c9fd05722e2a7ccc32917153c5619489bc9db33b6478a826920f53b6613b826b1dc51ef6078824b0f793abe76c82ab14ae295475789e49db32f345e78af91d5f0ca4309810b1f313a5e4eb810b137d1f763ee8329063e2a823eecbf1063a2b523dec6e7292e1d7e97d94f08ebb01541064563a882411a290ce971db103c675785270a4a148ca598211047e5454063806700d254749a7950506ce0cb4199944d01b65424a54804701e251847d584178ebe0af2078d505008e4d3c2b181e10a4a148c37a82ad1fca175c7d5900b0ec21d743de87dd01e2174c13083eb0032022c1c981c708fe04f2078c6f5020a071c8b683710a52150c257847f22ee122c1c9808d206e40c407885f3082e0ebc290551f808e3eaaa8eceaf01be5452a8dc2df1e8954661c185589e9f40bc7a782df2005545675794b3289a446419990252a2a45b2a8bcbcf0556295aa8ac3830961531e04194c6aa0f35a41ab8074aa07211c18b5119a34e00dca6391a70dea00dc06e9118a9673abca5980df22da541ca2686f1096212bca818559267a113ca89c04b0945544615682b70af62d2a812d509269e0e8c812950f84ee3b3aa83c0df22da036c07185250a4619eca83946aaa1b2dfca85c1d32689542676882772059541e2ac803b1aa652faa82cfcf04ee3b12a78d4f105720ab415b89eaaa0737d419a5501806e53ee05b8367282e52faa59c0731d5d529e27886cc9d5f3abca5385250a4652cca3554f9874e3b42a59c52329660912a62c16d06a9529e75785250a46529c2e9836729f2521aa53d4c51d5e0d9c8088523294e46e41ed94b0a98b3abc292852306ce521ca7d8eaf06ce521c06c85290dea529c0829477038e02141ed94c4a9ff016410554fd9c92087472d54bb80aa52eaa7dc5d329f332cc1fc8ec6a98b156433d94c4a9ef40f41358fdea9eb3d642eb8f5aa95f40ec2eb903ca33718f48cd92d89d5f148c7578245296e52bc12285250a460cb47639433041d52cea5b94af85323b1a757ceaf25f653c2a53c523286a52dc763ce9d296609ac7f183a71fb13abe15682b90a4a148c37a83671d5e0ccc1968245296e3b1c2e9820f14220ff4a598007002201542bd9353298e071a7f2d34f0bae3b667f282691db13abe29182b7055a0ae429289eb1d5e46e4a5985d704d616949a98fe313fe0d646b44eaf8a4650d4a5b8eae9d8f0a64757d4b30bae09ac7f14ea18176529a74ece5d1d3709ac7254e9784ee09ac7634e5f9c5a397a535c61502223eea3a9c61314d6145a0adc1d302b51c5e309875282b718f49fd410f9d4a3a7474b4105837a52bc14f40e99d423abc1d18e9a80fb041462d405d8c261bec057850703a219a441988290e7e1f4c0d8939b0eae05140a483f101d201f4347810b021e01740ad8716a9e705b40b1835ea9e353c44fd82a9141d53c615582b5169153be4e782ab152153b602b848f073d53ae1a182d0a9d3074c28888010e7605140858b3729cf4aac58254e5966230c49828c56a9c32884955c1d3255553061558bcd17322a445e381d5255718f4095870329c146e695594c12371538e93389c6a9c3145c40094c38e761e5441694e0a373174437a83a123720044a6154e1a812051416f8668a9bf0b04a0452ab8ba24aaaa60c5d10dea123c95b8011017e5302a6ed26709613efe08886151f7e175c7e054db8222185417754d98dce525c03954d78df6184c33454d5a66a0982a69c67b0ab1534638194cf83a6145aa14c0072851533603285811cb5409682390252059)) (q (ReplayFast.packedGroup 6 0x2e3415a8a56aa83042c0888b1a9d873d741398ec2aa2b18f41b185b906ae0d746028c5721530b0434886fb2152502203ec35d03b201f2a86c5b906ae0d745158a530d224e6c3099514aa171a449cd9514a9d71a4435954e583a6145c3ff91b1021651143c081a1019a05da3e5c3630f954086810922ca9c30cb40fd8242a9bf1b9c37894cd865e1a02a60cfe704d23b6aa5ec2b513c952d615a8a4ea9530ae44fc548783a607444fc4fab856e3eaaa3ec703171541760a8901a9f232c649558afe9f1b3e447c6905d2091397e8d98d409c5b38b472f51b9a8da0aac5cc91b9174551b65108a2d237304aca6f4fd58c261bec39c873f102a20cc771c6b30daa19a2757cb8b056a29523afc7bd237118e60f594cc828f18e407885530dce1d7c8288eaf028e092c121836d223206d463994d91d99051e75780f1028e18e43af855320a20c6420485d120624f4ca6094e09d5f149c07881470c721d7c2a990510dce1bc419681370496090c1b6806d03f606d40ec800b00720c4ca518eae9d9b3f5476682671dc53f5613982691fa94f4e52782ab178d4e664f282ab15f11d7e3af8639828e03c49e985b50806149429185d3016e1bd40ed86e7292e51ec11f8105038e04a402d855320a20cb418c85a10dda16e41e783dd2a5651f49988beb18ae305c62483630c7a1bec30985070c713cfe0f58f4f1e7e4e641d18ecf84d23b3a9e9c0f127a6051ca3685b501e11fa63f4947aa8db154c37886e7292e0cd433f81db0632155429285230dda1bd420185d328f602dca7d87e900b6209c003800b00720d5c08283dd038e04a409e848b094a51b4a7281eb254a3d5c37f8c38a7a703c40a385250a4651ac3739497065e076c2a985a10a4e1bb405b947b29f6002c01c83cf07ba16d4a95947d27a62e14a868b8ca7a707ac2c093d2a8fb315462d950b189d4f4e37a903b20923d64257905d027653ac0e34f3f83d63cfc1348fe282c315eca3e414782c2051c3af51218bb251e433747e9816e1b9ca4b86ed0dea53ec4138009253d0586292852328d60adc07885530de21b9c0b0867f292e0cbc0a381db06321bb437a80b728f6016ca7d8827297a00240058039296a4a7c9b781c707ba0d64094813d2a6a12949998b89260a2db20b0c0f1028e1fa437381db292e0c642d086f5056e2e1c0e982ad16961c1428b80b710021ffca3d873b102a016c9a1814b0252042c0e38aeb02c2058c1ae8b5f17022e3c2689390a0bb0b7c17390088fd31b9ca4b8319028e03c42d085b90b6a1f46380857b0fd2176440d882d0cde0adc3098b88828f03c42a981470fa2551c828c6e70de20ccc3404b21855a0ae450847d181e216840a387d0900f0ab415c8a008fa316e42bd87e925f61d0615c82ad1419051e373949726e6051c0ed832d290e08fc18c805b01e20ab43b0812b2a6a2f2402d86e7292e0c64095953526e6174460c80b70dea076c11f8105038e51dc034852b0a521bb43a08c4301be45dc2da83dd263609641af8c4b180e4d04888810722421e823b0c6f517362fb405b81052a8118e633481f58d1e2c820a3c2ad0e021b9c0ed9497065a521c11f8319042203c42aa85530b42149c2dc857b0fd2201ca3e85b90af61fa4156870100b61bd45cb80b7020a071c09487d10bb2552c31c881b03ea1cec4168761028e4f4c3374807900e3f3482e8b9705ba02dca549050aa770ae4528548781e2092c19994870b420cb412281f12a76551e15682b925f62842a9dc5b91cd60ae4aa38a1ea90f03c4a3dc1db07c2521a6e4c10b1b911e1e3c394868f9f1f3c1f94f0f982e3c3c6205365a6ca0cea787c12d26b23c3c0a447e983a654ea3e8c70128f51d06095838b0c8612143f487ed0fa21d0492b819d0291552e81180df04e63c72aa4cf9f1f4e0e8c7db554783a654fa9acc12d26b154ce0959408a4b7073c92d552f8992130c0b38810aa3b1c0c92a54b98256042c80d5359871618ec242525583a64d62841c7050a2d4156382850e9f1b3e447ac4f4f9f1a3d3a80dc1cb24aa05127c9cf7104ce3d7276fc1a707e5043e89f810e9cd715eca8e4e4787520e9c80d47879cb652e481141f7820a071a078c52b01e209cc13382751c8e031c0fb82110a46420ca99952f050a174415e87830f0e1d6c3d98e6b047e51bc7c98edf082e3c9a7c9c1db047e51dc29185d128de4dcc05b8285042214942a1949d1ad20d647c985570c5e41542199511806a0e027c9c5251f25420ea99852b01e209cc13382751c8e07dc293832d2a5e39ac06f95110aae420aaa2d189027939ae291824503e20a64a5b8e6aa93b00f4a4e5543814604caaa0c1c7025254d2a9fc57b2a7554f631e83230cd954ee38294750a2d3a9e75285d71d4d47068e08144aa731b9ca4b553781fe071aa9ac705254954ce29586e7292e391aa98c4b1083212baa97c5250a4614aca358e46aa5b11fc25743938ad20e4aa80c16d02ca10ba723c0f11c8e149420485d104ea3bb4139825f04c20d5c1a0800900323c2408e9500aa4f04ec18a51379c363b9c1d38eeaa2431cec0a55055a242415489b552388c6203aa8fc4cd0a214156a8f9054aa3b1c0440355119e820b741738f0920da548aa5fc03b1a655136a059435802601b2841d44d1e7b3cf4a938f1e9cd7420c73553f59e7a38a41d38f269c8f03c429285232232) (q (ReplayFast.packedGroup 6 0x20043fe882d0f9a0fcc1c4838b13920bd41b681b50942128c258841924ce272c9c489d285eb0c6419686690c7a27020e4c6ed0dce184c30a94e313a50636078817f123a2814373818d071e074c0e4835706ba07641b6937106320cb452c8a23145e1bfc095869105823a7428b41c981e205fc48e8a05031a0e3c2e382f503910e3e48e8c7314a10bd629286ed0dce499c17a83591b9212c4090825f145e093c7b541c98dce05fc48e80f1140a17140c6838f06da07242d885b918e6279c51a8a59021602c459f8a9c871f1bb4373831906660cb44f38a511b76288c085812b167a137c26e8a5924ce28f20c6c5b106ca08442e285430dce16e4194818d06ae0d740ec836d065a0e3c5198a1f1456294c283812b0c7a42a21c7c3290a02074ca35870325561ff43ff8a1710da285451291b50f3a1f3440a80b1049e1a44309939b07e60a54359833b071e168c2b3418d8de228241968137256e0ca432c818d247a12ba50dcdf50ab1282619483650dda282451989e3143e141c05881cb021604ac0a287370e721f3439091b1259a05340a98151075a291c51584c906b21334529817d04ee3f52504c3290cb21bb437385b90de2074ca3592ab10021ff450b89d90e761f9c3e680b102164d641f99505028a286c1c48b3f02521284a6e8a24940b03c42e3891d02fe17142d88c73142228144df8a0d03a651ac40087e726b228243788329255628041968137031a4adc91ec4b11bea546280dced90216068c0d3901aa2332e5c1608ba0975b042ca84492186521c0ca72491d855603c40bf85c50b8e16e448e8a8f150e075463980af15261c0c28b88010ffa1ffc41687cd102a0fcc5d689211d2209dc04b8a5d06ae0d7454294eb1529248602d83a712412eb637686e70c26185454a926715112486337831904952476078817f055617142e386e70b722eb448e89211752018463980af17920ca476c8af706ae0d740ec8ba117960db41b0832d22f22e5a76cc1d1012e042c91e4bad81e205fc15585c50b8e1b9c5d6835706ba07641b6937106320cb476c8947174a4d7c5e84ed980c20aac99f9331173a2e440d3935e975b0744078817f0b620aac2e285c70dda1b9c0308ed918e62bec4a3809702162eb406892670e56542c5db4c7381e205fc2d885c50a46414419993710aae06d41258243223251bc6398eed20492eb60e8809702162a745d68bd1015e414406886270e562ee4a85d1b109ba05f276cc06105561bb4373870306523b643c092670216044457a4ed98e06018499f82ab0de20ca43c092a50216069c0948afd15de3a449af832d0626024457883411db151ae3818516a69b1bfc97c4e9d90021ff43ca879d05ee0a1c19d4b3da456144217ac62320a105fe07885c702fe0ad415489bf00ca0c940f580730a4a16c417a835704be3a7217ac5c7137e275c2d88a0d0396042c37686e72a0a2a740a58a1114261cec31188012a3e1b320bfc0f10b8a171c59e89bd13d627c40bf835706ba27bc3f4824f0d2202c428385b90de2521c4fc86ff0a2e1ff48da879d0f9a4e6c14a833b07e607c417a82bf071627b44fa8e4582760c5a0bfc0f1167a01cc0bf85b113f226f44ea81cb02161bb43738a9d13fe499c4f9812109ba3914720827707be385a0bfc5b1137a27540e585c7021627ac2e289f101621bb437385b9269a27fc93389f3024227e426e85110ffe46c40bf827704e63d6a9a6c5b1137a27540e5810b13f22cfe37f84df2a12500404883a7269d2cf62e385c50dce0aac5368b3f00c202bc9a68adb06ae0d740ec8b3d0fd20db418c8b4726bf1a4403081d10dfe4a949bb81a10ffa200c3ce872f067e09a4068534d815e074437685b9012e042c06887290e561f348d883f102fe05dc1d684cd029a054c2648b44953b042c88684df10021ffc39d91b1028606846a347e9969a0aac4ff4787a96a2e120fac63d2a15051e54882a914f903c62928523269a51ac9a68787028e2a7407885d11566141c2a9905115aa1b9ca4b832d154218f41b183190dda16e456785b50e062b5c1e783dd0c2654ac33481f515911e1e9a68147153a03c42d086ed14fa0aa45488787159e1fa41ab835914ce2b5c0e783cf07ba4d14a958ac88f0f29f40f586e703b6525c2aa85530a4e537c56a85810f0e4124a7d8613001600e456b94a31f194d360a38a9d01e2154c37689cf29de0ad453e905129c22b543ee8aa10c7a273c56781d50b6a1c0c2d08ad70c264fec9a2935f157a2b2453384f927c24fc4205934d158551ee15b82ad14d94abe7c68f4f074e38b254ec6e72a9e4abca4b82ad01e2154c82881470b421bb454e8ad1152616d4a3d8ad9047e0f3c1ee94772a560934565934524ea1a3c0cc81cf107229a43ce955386ae0cfc5564a9d81e216d454e515d82c22a0a54ed2af0dce553ca4b832d063203c40a385a10b722a74552c161153d2a76aa786e7255e525c19680f10632051c2a985a10dda16e41e783dd2a5605845528a9d0af6184c268915caa9f0ae415680f10aa64abc828814713a226fc2e894e12a9d55460988482aa9f270431e89c50a0e16844e6954f0e0216e4309954b13760d5ca8589c2aa9f16d44e9535f89be4d7c88652af828e03c415b86ed14f61c142da83cf07ba2a04a958a7924ea1344957554d9d424a7aaa5c613212552f6a5e8ae8aa8f) (ReplayFast.packedGroup 6 0x19be38282b70b8e074c07886e71f5623fc47e949723c20c6428b94730ffe0d748d895b315d518e637392fb292e0c640ed866f293a02dc38180f10b8e172c37686f50de2495419a863923c2080c808805b29f61e049988009001604a40e3810505320c0429085b70d8e0d741ac86072a82107c0b74639801e005c47d80710c714a162fc86210962127a337c66f24ab1b9c97d81db292e0c64a4e80b701e2174437892852022028c04e83e124aa09148f0829903fa52f2942c3190dea016c11f9331020a4a1292ac1d328d61ffc8d894e1016e1c0c122947f03e24954ad988c68cdf4bec3739497066a19bc18c81db016e074c37a85b90406404402d93310252071c082829926fa1482101c5d10a761b9ca4b833503b6527405b86f50de2028c04e83e125c6071c0828299040652f66398023084e12ba337c6e7292e0c64a4e80f123c256c433748b185720adc2e380f1116252f443191e0a32b0a648ca5017a6a2405aa7ad4f51edf09d41338f6ea9cb074c3768b3b2b5e16949a28b1d165a107ca72547383a60adc3768b8f2b5e16949a28b711702107ca7984eb098d424e2d28705221a424c401866328e5482681581a1241156de27793e09b931ffc40a8801105a3722adac1d328d61ff43ce8801105a1e3419486150222536c334944504ce1b549735209821a4822ad9c1d3021651143c081a100b605dca36c091202137262d28dc8a75b2884191810b2b462884095861314ae0d741ac89e528da042c9d654c3825618f4a6155a18256074c38294a50a2e51144f387ff02220d741ab8815147a296451785a524ea4e44ad08a4aa89f51ac31d944e9163171c07886e729c222c48f095b52b6656dc15c8945064622caadbc86f0646216aad9c5c72b6556d64d982b9111156cead98945255622caad9c2b910de4aac42d48b183ce079414f81b72b660db418c88b0ab6726c415c8886916356cc4a192ab116156ce15c886b25562162337c70303a6173c15b88f1025a5114998810b00b619bc46054bd90ca0ae447d54b3a96652f27d5cfab1d5d56c6378813b2b621e141bc91e103ca07a418b55b18b96173c378837d2aca47840f28316aa8f551c15b82b913fd56be0e986ff09b648b43ff881510021e340888619280609d417755ad8de204dc389813b256e559425155ab8bf618cc2a08021294530461c5851718224a62ad4c0150739463e8c79482ab4f0444ad155a58a5e14d42e951e5ab3e481a3a7c1790e9e4792ad1c12b0c7a0722ad0c4cd27c1567e310948d8dda1b9ca4654498dfe5122acec6ff0216137ca90519982164662a46c5b32919566e3048d64a35b1bb420c8785098615ac1de91acab3304ec3c2955baab61282acbc01d240d3f562708fd4ab2b074caba55938df6073cabe5591873a1e128e4c15123911d8e37a80e50142061404d8762a893074c08884db2891563e31086ccab1b072cac5c10b039156262bd866cab0f00f408e55858b1e16daac1c3bd235a15ac2514bf78c321a445fb5575825655d2ac0c1e503d20c42abfc599196554860e5922d10021ffc39d91b12a420512abec4df0c2653aea75922ca6fb1684a9f523fa6fa054491f557b865a525aabcc12d288935fe19192aa8b9b17346bf5577858e0c4aabac63d2ad555ce952805b28fd55c637d86110cd148a69148142aadf3ee42eb8fb6a7c3107c9f0556d8ba21bc48f084270c69557eaaf9358aad7044430a81c8a94b04ac0e9831d294955a620f8606893f127c24d81390739559e1be8379093555960f4837d0c0a1502ab0c36d27fa06d4ab084a309420df4258841b0a81558e1658606aac351bc1ce81fd0481495e31d8705291619b40ce88330fa6495aa12c03700e148ae31d812d03a6145c9528801046a5092802c2df200940ae0e9810d24564542811d02b074a408aaafc63b0fc620a4336555d8f0a0df420d91e0aab7106c2585559815e1f3a97dc5c725f5089e113903aa93b079c0f294768cd7171c2e7805b0cd64044085912f26653d668bb84a08cd7076c05b866a8cdf44bc808466b80b6089c11a9011293a3d62118c66f0d9e19aa112c22504624d6aaabc0c5038d53de309870329ed555627884c8aa9f1c0c31e8669106620a440287d30f22145c0ce819b07e6105c17e551f85824d92a8cc7912811542ea8582b505522842a85cb4b055627f2a7bc50f29d720043ff882d102a19a436a91e49cbf397c28854e5a9e6132aa71c08904c15376088814a97d3314c9558be8a96f06ec25153fb82222b82639cc7329ed499e0e9812b24cd4e065e58bd125562e72978c1d302562cf2933c10b167948f605887cf82621f3a854c68f02a63f5635a8eed8e9e05e22b3c56710713b8e348833a9d3b4bc49c84dc98c263b8a3e7c38b0c861f3a4e5c4af139612c2639c26704ea423259fc40b0f09285e130808901c9285611482131cd1282637f92a4940b52dca37824482ff113c25140f182fe101c07849cb88321e124e4c2350436089c7e6491d84ce39d2290ceed0a4121b60e993fb0c221b545fb44f5821a05f21c7c4f524f50bd6381938083934664334418d8682097a0bfc0f10b8a05fc48e8a050dce16e40c689c5139a141c0588c7313a21c0c0e4838f13760d5c1ae81d91386274c1b6832d05ea270441485678c7a4e6a1c7c9d10392273438186ed0dce16e437881cf0a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f6c1608c430ec655b4213809b05963c24139900a8cd71b9c33594970632058415b807d170e2ccca708bed0fc61e02425c3e120211e060b0866b00fa03c44d585d118320adc5c385c70b9e3164ac2835f0b4a1e0462184af07320e2c8a04781a9c21b9ca4b949d0b9e1e0466c88b12ad91f8e1ac8c070fab05443c3c2c10c3519ae15c816100fa294230dc10b0256072c0a294b90e7209cc3c582e882c301f40b0866b0b8e174460b85070ebe2faca70861b0f0d1d7e37381d906da0c6409595148cd701f42e381611662072c2e88c17134a269c07886e70652042c3ea94970cd61d7c5f583350c7a04ac0a287370f221f8c17d935526b20b040f88c41180a51dc12282592ad91d7e37381db0b8e26942e785d12af62e143af80652aba3c3a335c5c700fa058459883290faa042c4d285cb0b9e03c461884b1024219ac4258a6b29c20d64ad58beb180a0b047c747d5949e018404b901a8cd701f42e381610dce525c18c8b8503d619ac61894db0faa052a502c27504e63b02425c0f12b0a550438b87d1824218bc7ae820384ea3f020b0c20302c2186ca7080f10b8e0d74ac286e706ae525c05b85cb0b9e15eca3f8cd9152d186e07885c706ba56143738357292e172c2e7912f2022148430d94fa82c3212c10187d101e201f4502857b0dce0d64a4b8319293a1c042e5816114be39ac0f88a97a8ee35a49a74a5f92824e3c52f41618af61b9c1ac94970632527438085b90b421b1c0b08a5f8ba21bb43788bd31282557c8f08bdf084e106cab14a058af601f40908a0494ab042c0888afe940b12c47db810b02222c624d8c41f2705212e3e886e70406525c18c870100fa15ec42585a517de2cd4095948303964662425c0f100fa080c373949706321f44425857b0b8e561419a85b922ae12bc4d8915f0c2605845f749b18dce0d7c07885c72b0a525ca4e85cf0ba21bc431684690a76109c52a863519b222c612c9476909703c42e395850dce080ca4b87d1066a0c64380807d096204843178a6b140a2c6461a805b0af6042c30995288fa31b9c10194970632076ca4e80b700fa55ec3e885cf0ebe1c0415b85d101e226c45b1955d0af6557c5ba47d180fa0adc2dc8b890b4a1f42101c2b900fa1744373820303b20d741b683191162538442548b18e02171c2dc95470af616943099120840701f452f82028f0704ac3c188b113b6277ca04861502221e4c3c58d9e84070ae450f83230405297e15b94e12951295680883d10e02174437685b9048a07c414c94f502162cd45818b110c260d8c31e93550a0e1e4c3ca88150eb21ae434784cd2a562ca2502c2451f7e0a6458c810b29e926c62e3933303960adc08587010dea04845b68615278e2dd409d81c7020a0a64a7a86c71f2522c63c182c113b5212e1ae87011466287c52985070c7a1694a864783839604ac31e810b2ad60514513873705825462101c7010572287c4f181cb0216080a15ec4eb222d080e095863d028a568c39b86130f22294c17d8359058228aa03ec07d0406171c56a82b714fe538497d85d1156a1b9c0ed9497016e173c07886f5057a51bc0338cd9020a071c3c184af158a04f41c580f301f643c47d382db20511e0ea7086e7292e173c66c9477049a2a8ca4e88bb23c2171c56a85d10de2109cab68ea104b22ab416582c10cde29a41ae84232b0a2b64997916d0b4a440c27c84b08cdf073c0a8908310960ce215ec07d0406171c56a82b714fe22ec97d80f10b9e1744808878107b60f842578399227e3a9a101c6e725f6076ca4b8319293a031c03e85010b8e174414280f10dda16e43788703040622cc55991e10cde0844a7082bd15421e0c31e875b2a9e1824309861515ae2af41ac8aab0f962b243e7c4ed083e4894303466f8b8e173c53e83350ebe16040f5903b09625574257420381e201f497d949d03b61b9ca4b82b704061c0c18c85b90af619bc31e81612906522c414819b0f220bf40f8824501be4d4a337c5b90dce525c18c94e10cde15eca4e85c70b96173c2e88a9724ae2a6c3c08cd92ada3a849a9934f2a7e16dc0e7835d14bd1e06a4e91e10b9e174437890110146027450291770ec119be2bd8703113218f40b0948b0b4a073c31cc8bf06ba223a101c3190b9e17443788a73066a1d7c44991e10af6495cacc8a7680fb18e42e3866f0dce01f4a4b8319040653845f8812b0f02016c952934314121b3c39b8c5b0f220d6417d82c118111e062e38bf102561b9ca4b8319016e1bb4808947f01220f441ef8b3729d252e4269814d0992313a101c6e70c72171c337807d03b6525c05b80f10b96173c5c583350ebe07ac10194fb001200ec01c8037204a16dc3638359253e098c1808f3e840718e42e3866f00fa03c44d889b323c2080c808407d8ba2171c60e80f10b96173c37385b90de23abc52a94e100c202bc5f887cf188a558418c807d1db22cda3b0d55b094519be31c866f0dce53843c081db292e22c418c87050b9e0a1402d8cd9254a04ac3b048b18ba203c43c0949d0c721c1433794e1016e1b9ca4b831903a6145c3ff91b12b6622c48f088010fce173c378901128fe0f441ef83e129ca2c1c5898d6525264a1459348b19292237409595728f0318e433794e10e0a0ae42e881d301e2172c2e786ed0dce1bc451a88b11446145c40087e725262914ab083192b41) (ReplayFast.packedGroup 6 0x4e0c945928e84670aac04d823306520aac078861b0acd0b1e37386f1065a0b1c1b681b50625159e38181d3021655f4a908a3f1116223426684d3240e2934a79911684671c0c0e98a57065255f20adc15b06ba01f41198af703960ca40858567172e04ac1ac8ba122320544a0487990f261d343c5817704e60ba22b3c07d0466026c5e385c502b60d7457b810b01e2248c2e185c1123e150437386f10ace2834abd8359168e1d040f5959f1766048430a8f451f2609ac3638f5a8acf2ea4283835d15ee042c19482b5168e0cb409b836d036a0d641898ba12aca03240969591177508ce0ad835d00fa08cc04d8af901e223142e185c1118615041ac8af12b3e1c0cada8af484670ca42b3807d0136056c11980f106b2186c38186ed0216548426684d30fc619acacf920712121f54482466b8e06074c5c995a30b66566a2b3c07d0136056c11981d30fba2e64085812b028a1cdc3c8835928120b045d1423386ba03c43738567292e55ec18c83590e8219ac38186ed0216548426684d30ec6567c11987e3240e007c471811d0fa11e063c08f448fc70df41bd84c312351d8e3b181210fa307ac7a285b30f0309ac7ad466b8e062d24335810b2a4213342698bc3235a48ac5de45678ace0ca42e185c101e21b9c3788781065a0db40d981b506265594381810b2a42133426981271242282a3c0c61b0e060d74078878106b21d042d9948d0a42188411980a90036565a3c0c763056a281a2b3c921141d056e03e809b02b6159c20380f115f256141ab87410cdf029429045678dce056ca4b809b00fa101c18c8bc72b3a2f3a0adc329013601f407886ed0b72056c2b3866f0fa217143c0891f12462f2c57b8ba9172e481c37d83570a0e18f4adb8ba10f962f023c0d3810f024aac3768905120e481cadb94f709a22e523e8cbc715f22f3c5cc850103a61c0c1ab83630c7a2e8c34887cfa9861d62337c5670cdd1e3e26f925926d519be0e5866f17962e5c37d86130f0f18f4095958a8cdf564c9c045678dce159c3e7878703b20db4196866f141a0ad45a3466f83a603c4373878703b20d5c1b6832d0cde1bb4309878f10d2219c50192070d2256dc8fc84d114151e3e37682b511ca238c90395b729ee13445a2478781e21b9c37888c511861f44903832d06da06d4abb835e8acf03c40e585670b8217142e18787141a2f2c15a86fb0c26042c5a393c7065a56b45dd4787839605c407886e70de21e1c196836d2b0206d41af831306820b1c1199207003a02a476647878e0655f4337cb4d056a284a2b3cbc72b262f3a0adc09b00fa16e42b3815b0b8a1e1c3378a0d17962e5c0e886fb0c22569a337c7030cdd1e1e503890f12222ee45c98ba706c645e20adcbc7179e2ed40ad8b988acf01f437387870f1e159c196836d03b22bf44368af68acf159c15a8a0d2b5e284a2b3c567168d1f464eb82b515b51e3e5038af5056a07643c78b408f9f2be4a7881d90f1f0cb41b6478780fa05c43c3810d0c5e048403e86150fa23e4c9958ec28f0f072c5d98bb90e0655f2335cbc7176a186e381920882c351e4118409b813601f40b082ad056e1b9ca4b835d06320d6430d8b4b15f62e94abd81510f0e2e6a30dc09b00fa058433586e72af6525c18c835d055a186c57b8781a5562bba30dc6e72af60ab41ac949706321e045d08b972232054430d47818216072c373957b06b2525c18c82ad0b724aac5c881512a7e09dc84191b302ed19ae373807d056e0ab40b0809b06ba19ac3809497063217545a3833515b6074c0859521099a134c5a291ad2af22d0a335c701292e0c643b1957b0e0219ac57b8aef2b2a2bd2335c701039619ac904810d172e1854ad1466b8cd62eca3b1cb471682482456d409b80fa058415682b70dda1b9c2dc809b16962f24a4b957b173604ac18c8bd128922edc3b1959d15f51d8e37e8357174a1a445ed8bbf27e22f1493a917322211d062cc825e813701f43738161292e0c6438082ad056e026c5a38bcb2af62e5c31e812b0c2619a4414879105f644641ab958d15ed026e3738161292e1d04abd8319055a4e040e986e7292e0c6404d474183a60ab415b85b9169a1694a9f466f83a621b4aba8b9c8cd74aac5c94567968221b45a6416196421d0419482b9055a17540b0835d13ae074ca7886e70de235fc841880710020cb43c6836d036a0d641898a03057e042c337826705d1058615682b914261b9c2dc81610632424c1b681d913ad058615682b91426074c04dc7011b92420a03ec07d0b8e026c567809b00fa2b4415b816106ba0d5c04d807d0ba216e43808ab114f650745698aa90a0e53842d28691153e159c3594161813601f42e38acf02c2026c03e80f1056e19ac3b18359293a174437685b90de22b444578ab114f62aa438091e1271e141ca708a9f0c7a1f2c3e78ac68ec71b9c0b0866b06b20adca4b8319013601f45688a6514f62aec55494e10c2a04540a88a9f1b3e0b043c787890e9a1e443ce94090672066c13481768cd70adc0b0809b00fa1b9ca4b83190b722b4453d8ad329c216945524161813601f42e38acf013601f415c89cc813701f42e3816118aa058403e85c701e219ac1ae9585013654ea213d02504e63cf204dd49d016e1b9c0ec836d06320d5c1ae82b70ba216e43788b871356316460394e123c2169437e869117da)) (q (ReplayFast.packedGroup 6 0xb1e15e823305560ab44e780f110b2216c90382a9137a27444e9842313760b1c4e6442393a61bec2e289c50a0e0d942dc8357138619bc348824f138218f4a8f42c784660af415589d10df60ab44e780f110b2216c90382a9137a107c4e182c71fca564a20fc4df26da1d643d282770e9a496a15ec07d04662a4c54780f1112a225c4df82b91522481c15a8a6d057a0d7452e8359150a0544a92959f15110af62e28a870e06141c44a8897240e16e454a82bd14ba07641ab8201150a19bc18c869115062f6c31e8a8b0f96108c54642bd83aa171454380af112a225c90386ed0b72025c88695090ffa1ffc3e691b107e2353c9b583ad151a0534265841f022a2a22119c0f1046601f40b987430556221c04d90311112481c52c85c5146a542c2dc8dbb14a21bfc15e89e703b20d5c1008a2f0cde0c64348824f14462f6c09582c1148a0cec21187a5149605649dd42bd846601f40b987430556296452886ff01e2221c04d90311112481ca8584df057a28f408691512a421ff43ce936d145e0b1c7f24759a6da45cc9c842bd81e20aac5288dbb110e2224903910d0ffa1e749b68a2f057a292c5d6827726891d0e03e809b046605cc8188a1100fa17144a38bd11792159c57d81d906ae08045d2831926bd159e0e8809717590fce008839c8467026c03e85b90de20d740b990310b8a36ec1198afb14222eac5e480970216251c2838567040206d41ac8ba506c205440bb87450f9a1c841f9812d02560e245df8b9b0e26211c2514567aa160d7457d810b01e224a4495920706320cb45cd812b0e9e567c5db423381e205cc155888700fa026c8188889240e171451a80b106ba279ca8585b90de2042c3a18201036a0d643a08a2f02a2093c2b38fe5062a0c4c0f882bf04651d0e1ae89e702160c64196874314451d3e26e8b3c8e8704ac2e28a3514a236ec2e185b90de248f459e8a4509ba4a14a468a3c8c371cdc96c417382e6101c0e4417383921714076815b055601f40b98a330a0e02c41ae82ab13c6072c15489f906ca0ca408583590e8228ac12781510ace0cb450f812b058206c43d283388acf3d9c3dc8ecc84670a54987833882e71c0c0e480ed06ba056c155807d01e20ca4119835902e6276442e885f23ca1e0a0b9c3290556186c0b9886b10de479450c42338652170c2e0835d05560aa407886ed0dea1b9c37883590e8208cc196836d036606d418983152aca159c42f89db1076093c2fd907d0c2a52344ef456786521c0c37686f50de2186c0859521099a134c263887f146e567c41d42338652170c2e089d510c6219430d85412b3e27ca0e4c0ed06ba056c15582a9013601f407886e70466525c18c835903922e145988c052af6093c0a88beb058254cc9b3833885031404a4888a883931c0c0e9850106b21b9ca4b831906ba0aa42dc85670e9e1d6431e94c30f42200491684cd02e62c2c12782c10f9654cc19c8b2b0f3205343f58127081610649b48b2482e7074c38194c3100248b42668771025618f42808365021607240a286090e6e35943c885a126aa54cc143828905ba1d0c0b982808eb31c0c37686f112862514582810b2a4213342698be5244a1d645ea85cd0c4255a23acc1d30b721bc46088517288a2f843fe812908321f34251838925311d3e38181d30e9e18f4095956b16361f545fe474f960a186c5ec45678e06074c3739497063255ec574861b02162dbca9084cd09a62dfc8d6957916ed08ce9e9870306ba27940e594f10dce1bc4194810b2a42133426993ad14920cb41b681b3036a0d640938847062503b62b3815b01da101c11942ef8d1e13640a9874e8393042c0e58669039220cc41581a10e9a1e2c0bb827305dd08ce15582a913f21714519850701e2220c440920714a61bec2dc83290c2619bc50f863d046654341ab827514560b049cd878905d508ce30983290df608cc4f1466f8dce0cb416391448acf03b40ad82a9013601f437393d3170a525cabd831917d6159c3af85070806305a2b3c09b18ae184c37d8b310467072c3c340ed80fa026c0ad80ed046617042e285c3080e1c0c0e98501055603c437686e70b72159c8a283190cde0cb43ac89e9111622345188a250a8218f409587cb2ad62934adb8a3e8eb31c0c0e9850105560d94ad786130f9e53ac38181d30a02133426887e30c7a530c3ac8691144e21c443987d114511f8e435886f143228743e8d3e10a811f3e4ed89d90d2218f43e7466f83a60aac15487e92b5e184c4ea886313e621944f785410d2256dc8fc84d113ed159e38181d30a020aac15483650b720d5c42e89e913aa217c4ee8541065256bc05882c713be276431e812b298620043ac8743245a1a3c0a684cd222e2782119c7030a021b9c119856706ae1d0407895850cdd159ea4b831905522ba4abd94e684670aac1b286e70b72279452b94f1065207641ab836d145a0cb434891b929022882076c15b0552026c03e80f10dce08cca4b83190c36159c07642bd82da0af23b1c09128e119ae27593828acf05c4373835f292e0c6438181d30dda042cabe9521099a134c335957b0ec61f44903856713622fa22b3c567185d1f460f381e9298a26823b1c37d2706268a335c90312022dcc5c189b1240d03b60b886e706be525c18c870303a61bb4085957d2a422e3426680ed2af631442b3d31b02da) (q (ReplayFast.packedGroup 6 0x4f5c2db44298bf210a2589cb13216538a629995a89c4f14bc0fa4b97972e42d486f84471f013896291852d0b6d388e85a83a91d01386e5b8857b16dd37e60e68097262937262c885b69b7b04ec910919f17c2540a6ddc6ed0dc617a2699c97f0e45315e10081b72325314638281cf1bf1313e8ac83a722852f261bc8bc89887312462b84d91661305e5c484d915cd301e86d90bf074642d2602ceff04da41aa601c2ad249d1f9626787e4978314845e04bf1864654ca5f5c5bf25312fa62cc9430871f1a641c74be58caa549a5f0c57329fd2f7e3b292a297b7140c8de42c386ea0b0a5eac76518052f3e7898f0d07463c2a5e5d0ab21460e8c8524a97809e544a3deca97210515b62b687bc979315ac2a04bc583a648a25e1c00b002601c25e0d17117363b841368f00977f003400a8070977b013c95b476b8ed608f25d5c6ed0de2128c5d4c1bb098d1fde27187af8fee1eba5cbcb971f0e11047bb4b97888a110c85d4aab95562e5a59ec7052492415250acb3d142a08bc10b9058974b15b41044b058e0a492c2ef49c993922c125d0c70528ea48b25cecea51cca086472b4b9ba2e209bc770474f839e04343a74ac397362b0a555caab1fbe09c47694b9b84e209e47254b97a11a3cdc136903c972b42ac85183a91cf12e4671183a31c4d2d161d483a5228d2d0e2c0857f186d2cf67338e5904323aaa593cec91e8e05d47fb471d808e1c7250ad04104463f2a4e4c9c9142a53f210acb3d042a396c72482211ca10856593822d042a39a2593cb271d292cf659e8237043e08ac7e64b3d967a3f1c1119014967b08bc10b9052964f08647314b25a0d209bc86b4b13a1b2111c7bf4b0596263a0c5828e4c96272c4c91b8fc2962708bc10b904c96173a0c1168e4c87731eb43ed83b8960b08bc10c8e6095fb3a1457cce4d04de39b2578d0bd1cfe0e9c86a4aef839e397a56bc785095d2b3e5678e831cfa0e8c73d4acfa1820e9c1d490b0959339fc7fa822f21a92b0e70d826f1c312ace71493f31cb92aae137928695530a640b949e98c0a27a2210c42121712a961378ffc95433fe4835826f21c12a7e831826f1fd92a6e7f7826f20c92a5e3828cc882ff12c40bf84ae952b0c8cad14a8f849e4b2a546c57b0bc1127e378856b093e1f42545cfb108763e823f6d0bd21aa0e8c85947a78f4e1fb2543cefb1fea09b48344a85a14e435433190d895070e947924a6b821a36f2532c09d2a85297e77686b68ea71c0c3a94a5d8e06480c69e4a5786c218f418f82c10dc21e6c3d38a49a812068419e4a4589da1b3251ac61109b647e2518c48b027928be03682449457469c122405d865218ec096805c9453211c3c241f9808e07e2513c4e124dd28963be879694470acc5d94a1f80c2052a488c1cb02162442224c1110c32112250ec243142300dc6994a0f81ee561a505c703289d27a6081842e93cb07d42514393808e0e4a4f0c03700d9277637f940093b7184c30a8a3e93b30754a5549d78396042ca5049c589d610c423c49b181f211ca4a3c36d036a0c524a1c2e11cad248637686e72b1d2476257810e92230b0491f490f89be3a723dfc6f501f654da0b4c16928810eae3df83aa916315ec7c6486d8c621b32433cf5b05be402a41dc5fb059d1f8ea57956f05b643f42eb90fe8fab166413247d18ad60e623e7c1b529351e0e29187828107020c12247618c2a184c56042c98de2128c3b0837d0b9904de09b82c88f13559c7ac47598bf61d623c3c0f722c11e0e29285d281db18a46b240838dda1bd437380ec8103020c04081c6857b00fc05441f78dea0a6414d81f685131bd43a094e320f108ce07f8343059507d6029839c839318ec1c58edf090906c648e8e5c82e71664130415b9d8e099c13a9091210e0e9c73a41478116071a076d10f041d026e8ad82e3207901f603e809b057a03b4a3d814681db1b9c119809b00fa0af4abd815b292e0c642dc80ed06ba0d643a0817315222a3c52e8a8515061c0428081510c7a0b043e59525151a2a242769225057a01f404d8a9102b61b9c1199497063216e48ae826b0bae41da0b9c35d0dda16e437882ad15422b3c5338aab0c7a0b042808703049e05443e5952506722b2455e87a109da1e5498e9409158604a420c95830985056e56a82ad152503b63738233013601f415e957b0b7203b41ab815b15222a545478a8515061c0430985a50a0207d20adc365055a2a845678ad7155618f416085010e06093c348936481db0af43738233013601f4a4b831901da2a4454a8a8f2a962972076c2ad159e2b5cac98a6681370af40ad82a9013605cc076835d01da0af404d82330dce525cabd81c906320d6459b8bf10faa3022076c2bd02b60aa404d80ed02e705cc5c540ed857a056c1b2809b04661bb437385b9292e55ec18c878306ae1e1c0768c5518b62fc4604850103a61bfc348812b0582093c5ed833b188a1e843d293f10f2a313c17b8159051206c23c3c6e70466525c18c82bd013603b462a8c5b2b5e30da3c1c6e70466525c18c82bd013605cc62d8b372b3a31523afc47508fa17e43164759aaca11e23a1c3a91c4919be27584c288470ca4ac9415b813601f415e815b17990b1e08684e10dfe548215ec407046703c411982bd05560ab44e8885910b6273c90382c7139a0d744dd835913860544a92959f138d) (ReplayFast.packedGroup 6 0xb0404a8a6102a20ce43d0882d0e02520a0cdc17b06b22b020bdc5db080e2af437e8a9903b6025453088a1114a169413e82b7055a29d45449373016e2afc03e863d063e292430982a5154e07c433386b9107e1e5417e819b0342094c0bd81690ec5176e04a863f14c109f654c8407157a176c53a85a5012a298437e831b03d609f43b8876d0ee61e548da879d10824afc553863f0d6e1b544128a89012a298437e85a50c7e4aa455c850903b6048453a81eb0d521904a79917906823cda320c09514c24d2431fc4df1575176e04a86a926e62afc2ed81210c5e184c5248f8720de2a9c16d83412141176e55f86a90c2618bc7fe42eb9d0e438c1d490ba852b07cc17b82f9034e1b6c14a42558e22525c18c809514c22a241548a7526e62afcac98aba84a704a40988e0f038d02560ec85db157e4dc453a8095056a0adc4e38155880e2af204ac35d1582176c55f81d926e229d4387836d063246a454c8357154e0b044068a890d2207ac356824d04a609544118aaf0f4a0cf488881a3034206640a68155157214248bc89c7012a2af42e382a118ba3fa204ac5070582228c37e85a50b763b0c8e1881b1042205c04a878d0f2a1f4c9cd82eb05ee35cc31f86410c2e07828bcc0b728ee0a8c0e385cf0eb91e961ae8ac10bb62afc0ec937114ea1c3c1b6831923522a641ab8aa70582203454486ad049a208c55787a3103a1e9455e85bb1af91e962ed8abf0e1e0d5c55381d923522a64160836d06321e94402835d15824dc453a880d1512498455d89c722e31bfc9bb46ad86ba2b042ed8abf03b24dc453a870f06da0c648d48a9906ae2a9c160869103d60cec3d087a50f461e34402877305d609f435886ad0b4a2af42038abb138e0754916480d8d220aa40f9824f22e20cec36d87a30efa0a3a32fc5230a5e18ca06bc1d501ad176e1ae8ac10bb62a645248357154d176e8bc835d1582184c32c862f0df607641b683570e222aec5538abd0a020d8434885a50d66210440a881d232229d4a708a890b7a0ab440685db0cbe42ba8c8c327056e42ba8bcc35d1582184c32c862f065a29d40f59173157a3ff415a8407138d45ce15b8ffca2e31a4412791710346069c19f936705f9051e12e8089028d45c61278691051a1dec3bc87950f3e4b9c17e4a25944a0be28b1c0ad0b7a17c494d80d4a2c30cbc3258684a2bf0acc2de8cc98e0a3324753515d8e0a4b4c753515b839a4a728a3d545038d447e97e8098a1df3c8c87782db1f49270e4e1911e9cc3079c7305145a4422f845f251438c960c4a8a0d2070bd144fe00c8e07801204721a8c35123d9348e2df923c998b11ec254471d998a348a0f0c1e10e3935ae1d48722998b381c6b5827307c23312703ce0704ea35aa89dc6f50dd20f642f449c3a28610ec89d49c193820b044e1441581d610fc2f68414a25f29f40858ae894930c7c160863d0d22292441494d6a2431c442f44a498f221e74524511997c2030c72a511789be4e1a3fdc4d50ff5440e03081428ea302b43a850ff836a0db2860c649093542f6313861f0a81387e70f8e2b05ba38620b3c16b02cd42d60ec8196a163119425850a59bd610f46d84a2789c24c2c51350a39b624e8464a416782ce008a337c3c30cdd424e191919a899706f426550918d32132a846c16d2529420627884c28d3b1a743508540a0ff140c2828501187941e628385050a020ef460950778a0e140c2808c14a0b300ec9625055a4ee14bc9d95053888237ca826c17520831f1c812c7f909c93f4e1738d28996b00fc8bf4c63997a3f4c65a8c630a5e40921ddc5070a0601fc2c683baa07b09cc6b85025a76632fa7d0cfcb1f423f32811c70d1fcb192433f4a0f8322283a7e3c5070a063f1a7e9ccbd193a32d493b8cbe9f9b140c2808fcc881f140c28285ed081d1f6628185050bda10dc7e987d9081d3f4e28185010d6210dc2714fcd8d62138a7e5c5070a06161c1d94fc780f60ed27dfc17508221f642724fb182ea1392208c5030a0a03ac2084fa7876a3e863ed87f4890b420c97284849f27187431185cc9f17192c37b4e5580b239527b3c6490d013d66a60827304ce3bba79fd163041d3c8e79f82e705ba3e2a737d07f21020e9c7374e5b99b2469c28c82a09ca73c6c79183a31e69391e7298e47204531762ff8c5c9cab15cc1ce4e539cb6394c1d18e549e9b0d249804f3f9e9a0b7c8004f0b8b8e464c78582a09e7b17fc1664f379e8e0b7c7f44f259e4a262c30a89b89e4b186430989889e1f0d241af4601802202ec10691928bfb18042fe86f69e1702ec13145f58bee17d437b4f09847e01ca780c1cd012e05ea776c69b06a93b8608c811b24213b7e37f84db0c321a4476cd1910a1d0a4e05882929b2f365c0e34ecb8c8e19142a04ec78e1a485c322861d0d013b0e2dd85de9d831924252867e9d5f1c3ca4b4eab83a24c32753c70526ed3a8638386cc9d3b1c049bb8801100620b440e86650db6178274aceb105be3b2a73ed51b1fa5358630e8d609cf7125402b839e9cd719242504e699cfe43541d490b29ccf0e643e88e658ade1bda34bc5250a6a1a5a436d2ff054a17443e846978d2e21b2731d3970046484402682a49cc307941534e5f801a005403741618af605845464e5d86f60ddc1f44a8d8e022a3272cc5b707d13946297863083931f4c0e44e498aa6)))) (q (q (ReplayFast.packedGroup 6 0x1ff43ca879d067a0cec0d0824d05ee07c415044bf95b205c488691b315b229a426f80c723ba1c446a7925b02fa2b2c55686a5022a2afc90e83cf09d654aa1f3c4190cd5067656883e715b201f42e38ad50ba22ad438286ed0b7235f42d28821103220143e98815221a49d45348acb06ae2ab49c884cd24f60eb41f8819d25610f9e1f3835d14d10f9e03e85c715aa1c1437686e70b7222ec45b81cf07ce133426e8abf271e1b342d092b087cf073c03e85c715aa1c142dc88bb116e2c1491687fd0ffe1e748d88359155a496c0a891c904e209e40bc8abf06720b7c27b938f20890a5638485e885274624091427f8aa2349a12ac36302561d1a0aad22d0fe212fa06bc5c71add02560aa89c701ae29d404a806304a9025606b8a7503d605544e3809514c209fc035801101524c9213fc155138e025453080d714ea00dc992425581ae29d40f58155138e035c9288a7481af095455e80d7157e09fc9ca83e1052509fe0aa89c7114a228406b8abf04aa2af413f8a89055602545308097157617148288aaf26462b04311861d240d0a4e0aa89c7114a228406b8abf04aa2af413f8a8905560254530809715764e542d983dd1582137c77e427fa6e206e4199870f0b8e487462b85b10b5607fc76585410bea1a0213ec6d5067909560aa89c7012a298413e8155138e0254530825515824a5c55d42559576035c55f870f012a298445088a504aa13342698ab90a121a6413f86cd0c4618748f086f70c923b2c1e1952e84ff0254530825509a62ae434c850902aa271c15c809701ae2afc38788a1114a16842d685b525be3b2c55785d10ded09560aa89c7012a499453040d782aa271c04a8a61012e095455e82b915760a4c13f8a7501ae018c39240d784aa2af4149827f14ea15f40aa89c7012a298455d929715821c2c15c8097099a134c55c80d70d32168436686091d390a4e0aa89c704aa2af404a8a6104fb2aec94b8ac11512456c13e427f84fe16840aa89c704aa2af404a8a6115764a5c560870b05721964a708a9924ca1334269869715721a6498d8359154e098c91282c120be09bc7f4427f82aa271c12a8abd012a298455d87010572025c0e692df25862abc54480c30ba253841528823153207c4126863d063e09fc3b887750f2a1cc417e81a701a509563888155138e025453080970cb207342008abb09622abc381946b015e20044018e91105a1cbc031819b14ea2a24a708a990c7a0c7c336921d07c20ea41ec8f1a83370aac05680d282f73954910415582aa2afc0bd824d033602dc93082a3157a01f412a8a7503d615f47fc428385be3ff212ac19b02f6093405b82a304aa0d645538155157e498455e807d0b7251dc0f894e115324e4c3cb881d151909560cd817b049a02dc151815500fa498455e8abf158218bc3b085db0b4a0a0a0cdc17b1512093c5538155157e0d64560862f0c26176c1498255154a0d6456085db02aa18bc55f861321be05ec0cd90e485272b0455e85a5055a0a0e87290df03370f9c781826d1ff905569b98a7502f609340ed8155158207ac1418abd056e066c05b9477235220bc54c8359002618fc1658fe883370554560819b02f50a0e0bd824d24c2066e1ac8a89049e2a9a0aac15526e629d40f5817b049a169415b8eaf065e0a4c4208773050602440cd8a89016e51dc808804d105d0a4e54c831914ea0adc2d286fd0bb605ec12681db27221adc9548aa70daa1a2455c850902da0d5415f910b22f2423454481f305f21e5c3be8293077a2aba0cdc5bd056e210440e8d7c82f7076c0bd91a9033509ee38894968337066c55f862f03362b0430981db012a298413d836d0e222aecaa58abc84f709ec544817b065a29d41548bfe84f7066c560817b03b653848d48abf0c5e184c53a81eb22e605520cdc17b03b61c2cabd8a75033646a40f58359052a01f42e58fd11ad209ea14ad57b03b60db453a81eb2352025409080b7054a0a8c184830104f650146b48f4d0a4a14d437b8631051f33545878d2e84f7404425893350a3245b20cdc17b03b646a40bd870b2af629d40cd81eb15120aa41ac87411fa108f6402908283372afc0bd870b2af629d454482a9012a29840cd8abd0b7a15f411e850915722aec2698c50847b2afc0cd8abd02f61c2cabd8a750afa2a242de82a9012a29841938abb039e314450584d3156e49f455c419b82f61c2cabd8a7515120aa41ac81eb0bd216a412f8fd082f7025453088a1114a2a640bd8ac10e16066c55e949706b20c64553815105820ce43d087a30f2a1df498e8ab70a1608f417d82f9034e07c49058a8903e629d49b9825304f61bdc328864d242e17a213dc5b900fa0a42129c6bf1b7508f60bd8ac10e16066c55e949706322a641ac8aa705820254530815106721e843ca931d156e142c3d1877d0c6e18f455f937314ea0a5454485c7243a08ee35f86f6833705ec5608a99012a29840cd937314ea0c6c15b81eb0c7e094c36d857f04762a241ac8aa702a20ce43d087a30ece1dcc11e827b00b651b211dc1f3051e486c11d463f858209f2129c17b15820254530825302a209f61ac8aa684a705ec560819b26e629d415b8a9903b60c6c13e8a89016e0d6455383390f421e5417d82f904a607c4082427d8b7a07cc512828e83372afc2bd81db02f62b043858abf06da0c6454c819b154e) (ReplayFast.packedGroup 6 0x35bc29d8017003a14dc2988fcf0b8e1c441ab82630d4e3c2c151820d0612488a819c4a520653d5e10181d9040214ec294853706ee0dec1be8e5b0c5a11ec72cc1911cb1396e0ec935c8407080c6b781d90a76005c00e85370a620d747e785c70e220d5c1b682630d4e3c2ca5d82a3041a06f40e2905a840707641ae93711cb60f84792853b0a520d740ec93710c5653846b78021001e0b3c09188cf172e0ddc1be908104063d5a840c2b9130d2e5e1bb837b06fa2e5c86590df21a212d44c04e5b86ba07649b8852929c214dc1bb853106f20dec1f485b70b8e08041ab8e5b202712c40874e5da02626ba479c8f309a623da037c06f003a003c05448cf8e224872064c8c70f0a233a037c01706ee003c1bc80c91cba230415a806f159d39768408e5d0192073488889030b420dec1be88f7268a1da44798689098544460648017001e01bc15a910986ee0de456750ef812e4c8a809c4d31345401e822900705b2404a84dd09b21be0b747fb50819cba16cc7e7505b86124852465c37b06fa4fb2064c37706f60fa446594e11d8a005c00780c90b6601b44aec53b004214a40078379059e047412583330c5a4aba064c0210a5214dc007894512ea236c2db850706b2047445980c912b9232ea7085d50a760084294801d0a6e003c72e85b7059e04741ac82630572416c46588c70582417c778826d1fd1032618e812b0216032482dc53b00420b3c04b8ef11d920b6c75a5051a0a2136426f8998a0a3235c26888d2a08f411c27084df1305411e46684db11ad40ce3249566a043064423d501d8e1a48727eac1150c323f527e7cec508113e3e0ea80d50e5e200c7534f3786f60df434c90809e4713cc6b74ec58ba23b1276ec38b270a4a4a762c37906f6030c1ff4ec3802e003c0364e9d8a7614a41bb837d0c5612c4722d14b225610ec8aa4d47849e351a707c439086a38da6b7c1630ec9351e970929b25953176061918498af24e43c2897c98a30cbc3258313036a46a25ffc5230a5e45025eac6131eb12e8688c82a295a3100472a4acba5fe4c44a034ac589ee11ea55fd311256e0a92217c6f7098210ba55dc55310492ade2018e54956b076c8d4423b847639542018072847708ec0279311256e0a9405b8072847708ec039442f8bfa10ba557c34b23992986243847a8477298403e8aaf047615bc5334aaf83b629840279335284a2f048b6826104ba12bc247852d28de0d1c8bd4aad8ade19549d8423ba86e2ab411d852314cd2ab62968a66847708ec20385b684771c2c11d4aa78d7e3892552c2ad15b50eae382857b07552a660e784d320412a362c083aa8ed3137c0e7876894d31c1c34086850c4a12a2530ca29080e037c0279469286e1c3c37b8a610a421afc7128a67880651ba530d3351452013ca349437144a1bda514c56f0c924ec2512c59d069209924e2c04f26791c964e282130e49271676e82291d8919067918640917313ac5ea48b793f20b1c4ea45918b1e164437b48b582560c8c9a148a58102555a451c5530bf218ca450cfbb1eaa0b747c74825a3c215042ca82a29037550408a8a6690331c1c342480d8b1e165493447f18a4a4f0a3e9cf4d06d21bda3d2c103233d1e8e80f9033087a3d523d0c5f9085d1e5e37886e70d091e3630e86230a811df681d8663207d1dd6a4a91568ee71c3c8b047718caa0cd23b6c56f0c920e823b3c767043a08a47e74767a08e084c82d4763854a464c3b0c0f12b091ab62ca86ac8e4b087476b46b7938a11f2356c51904be02241524697816e0a92346c5951ad11a2e85e8ec08cd70754a3546678caa3912326d0a105b63e1a101c64d05b6080c7c3464da14209d48844641a1de409a31fc2c122224d9c98e461781c6469a2edc3f51ca912fe1fa839c867728a438942ff8a4a14d431942f7a3ae18b213dc4411a4d067616b8d96829f09ec56a82ff0676067405b82a3049a0a940f8827b15aa053c15b8a7f03f62a8c1ae949706b20bdc5348319047e2ab40a882c120220ce4a0287a11e9a1e5437b93750a162b1219dc70b029d0bfe15c89d085ef067405b82a3049a0a940a7835d292e0d645348aad02a20bda17ecd330be90be628592ce85ef0c640f8863706122a8c160833926ce0be213dc14f01af1c2406b414f95b22b4437f82f713a2053c13d8691155a0d5c53481cf203909ee0ce80b70546093456c8ad10dfe443453482fd10721e7428b81992aa5053e17b89d115a22b643ff8815029e29a413d82fd833a02dc15281db15b21bfc45b82fd0d6e133426d932f157e058c05292a12022065c1ab8d6717be525a13dc69106ae2ab20a7c7ff102a1ff43ce88010f2a067417b89d1016e0a8c1268ad915a21bfc26f92bf155a0bf495486b7159605b40a7827a85fb16942038ad484f7067405b82a503e2076c36a868f159614240e3812905fe2a8c935830714fe525c15b871115a9053e56c819d05ee274405b87fd15a2137c0e787ff102a46c43e682a503b61bfc45a88b906761b5436b868f0d161a345658509038e09ec6a3817d0346053c13b94030806185c2038ab515aa4b1c5d0427b82521ffc40a88010f2a07c416b82df05fa4d245518ad5060e09ea19dc81523621adc35a827705be05f217bcad103aa2b6437f819d05720ad456a8a7f29c22a8c25f8a6903b20d5c1008aad06320b0434885171002)) (q (ReplayFast.packedGroup 6 0xdec1af908d1e5e16dc46d8a5f1176184c88e8fc105c2412a52fc53b0a5218b48b08a5e91b7169446d51618652524a52fd16111ba267c4d981cb02161a3c0a985a514bd3cbe810801d001e1c44a4b80a906fa0dec1af908d0a7614a4316853700de09848d68f2f111e22ac45791b390b6025c3554f2f8652184c79751ad91ba267c4d58889012e1bfc9315199864a0c9c45d5191a0c23fac1368ef2a043464429481d90a7618b48109198a3370ddc1bd9460a333007429b806f04c214a41b687110b6e2f028c8c529003a14dc0378261232214ec316836920422f0429d85290c5a14dc27783570d4e07640378017003a0ddc1be85b709f2100423d81830bca101c25780c50a16071c24886f6a0430ddc1be81952041464629d85290c5a0ddc1be8479032611ca608c5bf18210aee15d9244a2e71f2c8488faf0af65142277c4ef1add1f2e1bc837d0c7618f43e551618dfa1bec4d951578a0a140c4c64fad815e02b47d6514d86f20df449b878512d51d961bc837d0ec9452e257902a92bb0de41be812d025625728a1c70306f20df43348d3d222f18f44ae50f98af62512866c37906fa241c3c28916a18f445c8fc81d3111d42a626981cf0dfe42a2848c36520fb01bc4914fbb933242344ac4faf8b7616f47d6c9711d8a248a799cec512253cbe80c907d04da3c5a795cc73164b2c947fa4ee99e563ba413990689e57099c1368efa8aa300d42a8914c83df048c5cd41ed86ee0de48a182db05ba07b40f790f92a9107be010800f22963eea0f6d14305b607b41bb837b06fa3e7c23a8fad1f5e3ed425a8435212107b68a18021001e0df408e819103de07b47978273219907be0078021023a06441bd8f2b04e6431a0f6c00f004204748a1819106ee07b478d8273216507b68a181ed03de003c010811d0322048c21983810f5a1f5c9f18f3304e6434a8a6d24127c5452e0c9811ca2870de41bb9105a20a407a896c64b062144460378912a20b40a41d1903a93870ddc1bc837d13860e8c8a6843b22b143e629d80210a52003c23794890c6542464c088cb1ade411c4c54ec39d8640aa828c53b0a5210cc3198b9a8f47005c0078070824b00841bb800f06fa10cc8f787a3024a064c81c478f8dfe1e3a815c37906ee043a2c6c46f07d115a62de85bb12ee3b1449543b98c2643620fcc56903f101fe03f858d07712e6e1bb837d241a44c47dd843d229d25764a587851329080e26684df09a2080a48ec5a1173522c61b18365120d061e1bd837d212101be87c806f030e076c48e937129c222c448e94e1016e40ac152823f12b922c60078021023a14ec294862d059e076c1008e5911b622c44a488dd1356529445d4e5da0a2397447048db936e269c4d988b30846236a48ec017016e40ac1528531041a2ad41bc837d0f0a0ddc0079417123940ae00b800f220a404403881db205602dc00786f506be462c1a085290a760ddc1bc9371221318b47a7c6411e9e0e8c7c6510583b60d7c81581f705320df41bd908d220a037c1225105812204a437394970632005ca1289c91182224c479928ca057003c05b8017053e40ac4178ab500fa01c4884502b83b61b9ca4b837706f240aa87cc18700de3cdc1ac801d0a6e098c93486f5016e4a7c385949703b600841bb853106f205bc0e394bb20574dc411f807d159d3f3e25493e509452e5e8d891c8830f061c037475386ee0dec05284fb07d1061e0eb80b70a7614a400e853706ee0df41ae81871ade4dbc5cb91f706ae4dc4131862d0ea52e5e0c38d6f06ba14ec294801d0a6e0ddc1be8ab50c5a0d5c1318753a4c249a43a9807d08f63c945cb41879f9e02dc00e853726de061c934835704c5061e0eb86f10dce1bd43769497060e061c90a4fcf816e007429b853126de0d5c13192690dce525c66c8195202101be037902b1f9d43ce0548bc0a0b70c24106504583b24dc2815c71107ba48723a5c74b1a9d21ee382815302162a62439c37906fa04ac09687cb92821e144c8476590de1e1443d42ef8e06143a037c53b0a5201bc441876511120bbca7088650f9635bc1ae887f111a18b4268861303d641123e5c76511120bbc42d94e110ca0cac1bc837d0f0a21ec09688830e0600841bb800f10be40ac43c811d095e11d2177c86f05de1d94444863d11061c0c76288770a0e14ec010837906f60d74465885f10fe134ca51835910e60b043e590f307da43e2177c88d0eca2224441853b004214a41bd837d20b642341ab887f20a2217c167862d039e184c177904505b6441282dc86f149221ca3b2cfcf0eca416c199886523e6432e8fb89c8a0b73f3c44185c7003a14dc10081b703b2491c42f9395219616843b4905b04c51d9638885c70a76008429b832f0c9646a40d981b5036e06e43b29143248e1bdca5183410d4d432e1bd837d0d12130c43f86930d1e21cc82dc35911193d5e1bb837d22a6453421a912c8407217c6b7887e80df01bc1ae82029cb339644d58705136539663808703134d23fe1bb837911fe0bd60f58e4684073b146b7905b03b24dc47ab820306ee0df429d85290c5a11ec08382f508111d4e294853706ee0dec72c42f583b24dc4a7083190a76007429b85c70e220d5c13186a7243a0a8c2d081c50dee18dc3a989af13720bd445f47538ea625644d59081949225023a9c1d5268a1d4c4cf505b9eae) (q (ReplayFast.packedGroup 6 0x1d9431e82ed0eae1ff417742ed8b7616f443b8ec510d107b60ac86930a060d84068814503aa3a9c3fe81ed0c76352417641ed9d4e1ff428180d1028a0de41be81ed12fa1e1449c863d05db1d5c2dd85bd1e66259a0f6cea70ffa140c26781ed05da18f43ab85bb0b7a25ac762891685db236c03790cc83db3a9c40487fd03aa0de41be81ed07e21d5c31b84a302521d1c05680af05d90fc62dd85bd05db453476290cc83db18f40ea857b0c2a4812068c9ab01a226cc037892b03da236c44441ed80de24ac1768803103a1ff48da81ed133e03444d985691cb226ac201897707e2177c96585a10b4a09c44dc92630ea623721f8c06f1256034415689b285db26ac0a2898903da267c26780d11cb2143a145c2b90bbd07b60f68f2311b907b64d58f3713720df41bd908d12c203444d98e59039e169448740d1935605144c4837b06fa03448468f3712c226e434886ff03da13cc46e81cf02a23f520f6c9ab01a23cdc4dc81451312136c74e40d1933e03444d581ed028a26242678e9c81a307b44d581451312267c267840112ee0ddc1bd85b307d2101c0488889015e075428888030e5e034403088ba83db051429d8529051613ec3188145131207b45cd82c9828a12c2145c1450a7614a431584fd032605144c484b1173507b60a28021001e047a0a2c14513560ddc0a2828b09ee0dec1648e590b660fa404881ed11120bb44bb86d100de24ac05683651176074469e899f0a060de41be8f430f0a01844a480d102561ca439787210f9a200c1f884b90a210bb616484011cb10b260a288bb03da22240e8851710061cbc0a2806f125622ec0f6888903a20a2c46d819b012e26cc04888dd0b66466a0f6c14513560a2c3858145117634f44cf81ed11ba134c164957b1292297c93342c9828a005c007807111fd07b61ae828a828b051414581ed05920bb430d840729a22004416837906fa1e1438183770daa04ac1919447020e18f4334860915891b56030886e8c370a2c0a2837906fa07b43c282c905da4cfc203840110de1c0c1bb837b126e13dc2d983e9015e024474842ed828a0de41be81ed0f0a0b24203885b0daa226419082ed11250c862c0832113b10bb60a2837906fa07b43c282c9080e005c007806d0f36200c397885b03aa14c41768ec50a7f083c12242ed90b60a2c384837706f6227c27b85b3015e0fa40488f5301a50b261bc837d03da1e140a28703051600841bb800f05da1b8420482c90a7e1e6c400882d0c36182423d835d02391e6ea68866b10b514fe385831906d90b2629f852906f20dec0da81b705920ffa370c2ed06f20df40f68785051614ec010801706ee14c4007837b06fa01bc107870b292e0d7419a811d048a11ec06f91d107d1186e33482310c7a43e21adc0df22d907b68a585370a6207b4294853b114e0514145837706fa016ca6888010e7612bc27b8475020e0ca40a5414583da0a2c1bc837d0f9626443c28941115e0c8c30d81451cb2269c7d7835b11ae1b8439f88332b111b8645781cb06f20df43c2930312810d6e4a08d3d1332140c84887cb06b6256434982c10dc21e6c5f84145828a072c7b84145880a25c4191812b1a7a26642819091028a1e449aa81f12416248c058872102a605647b288d6828b1cdc0a2810b1ee30d7446b461b915e0de41be878512820c8c0958d3d1332220c0e8861b11063eb428190910e423d440ac8f6586b625627a9c07d0bd13d0e00b800f1e853d4646b90911106054c7d687209e8712bc797c06d205534f627688ca94bf0c644cac70b292d07b6145835d03d91ae62de85bb112e3b1444f41ed83da0a2c176802106ee003c1be811d111e11ec30488af119622ac38188a9100220b469e870b23320c7c44988992af646ca176c4f7051507b614584f72a5a40ac02d832906ee0df423984750c1207b4083814b0e721e2c176451387463dda277c1cb03a2217a154c37906fa18ec88b428b8a521ae44dc88bf065214ec316802106ee0df452f828b065a252c16782a908f6133479789af0e06144ca61880089773d147b282dd1ee10aa600e853700de0984497800f0042047427789a303260aa4127835712c90aa61bd837d055226547a184b509753d0e84582dd20e5265684482dd20e112ee83a82dd211d0aa61bd837d1fbe3f747ed846309750a2e52f801d0a6e01bc13086b9125e14a44dc88bf065214ec3168903066a0aa40f5828b1fa112ee25a8fe0851701bc497800f117e0084127896505160d5c08e428b86fa0dec037892f049e259484689a306f21e144ca8505120607ac907895d06ee11ec797828b021613e4470428b86ca0dec1be8f511e863d4c25d828b23813cbe0e989ae94bf007429b806f04c2003c35c89b9117e0ca452f87110402525c0ec80a91d9b3b348c84a5f803a14dc0378261125e14a44db85b7055a41847f5826f2159236e0ea915c907f0dec1be875727361a3c7dd46d58a7614a429b853106f20df431d863d114e1e1444c46b9a042236c18c8a5f0d7226acace88dc8d731bec46d831906ee14ec294862d06fa003c0109021023a11ec26686131e5e168435c883f105a535c36a90c70f953cbe294800f20420ddc29d862d06fa008408e847b003a14dc037826107be2f0252fd0211176223cac988ae91b70ddc29d85290c5a0df400780212042047423d84cd0a6e) (ReplayFast.packedGroup 6 0xa06761902b001e034400b937300e1099609282ad057201bc434425790e604942ea801d110610247d6806103a23aac762873d12461cbc15980d4824b049412b80d1002e14c4007806f041e0ccc9b9806d0491061e1998242824b005c007807104ae432c132801704ae14c410688fb11d20494432801d112604ac75581d10e76200447b801d1412144448184cd06ba232c47988c0824b482c472800f002e01c481588930256101447680b10b7e141c1b1801d01a223dc9a181d3247a282439b873b11e2240c3908801094a0d740a6851111de061c092426584ca101c140425781a20cbc12b42819166019447d426584aa0994449425580ca0952132c06310b5095e068870f00de095c90790ff0289095e12580d1002e003c3d1937300d9080e321828083df0ffc20441ed85da080c2d28b3c803b0c64068870f292e007400b8377001e0de40f7401d803a0c64068806f0e1e525c42d82ab112d007600e831903d909560308864803b01bc00e409395862aca00ec0930039047e1d490848127047c068853b00420b44628401d823e0c6418e80170a62083c010853b05a6007429b8265001e01b449986d510de241c14382550e5646c4463815103a221540108377001e0de41bd837d023a042c71892d51c5e38ec71e8e391c6a05dc12b8e0f096a011c04982c2850f14a429b835d03b2252c10085b7128a093c2d28e7484ab02b40e88021001e231c08e810b1c6238bc14380d483df01b456741458c960c5208fc0d106ae0d64037837d06f64234010800f023a047c19288c126e613bc0f782e511a623843478e5d028907be46280d126e6217c15588d311c21a3c72e88d723f20b8c7a34145a3f2235a08fc37d06f642341bc806f06320d641ab811f028a1e148ab800f003a008408e81cb021607b4054825502a607bc4ae892f111a0d9405680970e421d140bb4255923621fc15580971d6907be0e5815309b24b543a291b10ffe4b044398f5083db3abc0684145828a0c740e588b101a2252c49c893d120e1364819850302a60c9449d92d511d204b43a293730e4202b44374145863a231a08fc35906fa0de40a28785004210cc007811f095241420a2c31d0a7600841678359086614a4319800f023e252c4638619021a3e5416a8f5c824b049426784dd11a5049646b84d7133103460f782a9059240ac06f80d10b6607b40a2837706f2394c3f6825504e604944c342a9828a12c41ad902a83df051400b800f09623cba068c1ef135e07bc17881ed06f60df406884d51f75034617880d10c221bec0f783ed0a0e07b41bd837d12b242443e5908d13321a3c35a8839107e16fc83e41ef81a20bc430584db05de200441682a903da0dec1be81ef095624cc846893d27120d5c46344ab8c7a0c7cab841ef86f20df43c282f10a7614a40a2862b0042003c25581ee8c170aa417881ed01a20dec1be8965211a268c26782ef100220b48a18329117d0fb617880d10c1618444bd83ed135d182e178853b0a52051431583770592270c89843ed9d8a03444978403080222344db857b22bd0bc60f680d1028a0dec1be861b12a2262c84686fb1302140c34782f107da259c76284030802244c43c8987056616f42bd918287db0514178898b06fa0dec0f68951211a2604347850301a21bec30d898309a20bbc3fe83ed0ead1036307860b24650bc61b29110855305147924255855a01bc1ac890a83db0aa4348825501a205140f688d7119a411c30890c683db0aa40a282f11ade07b44c1899909aa10320f6c2f11ade0aa406881450d26260426881ed149224e2349c0d105521bec348861109b63b62178c4cd01a20aa437d869106c20514349861b130614041784693899a13cc06882a9081a133434886110df63b62206c2a901a242040f6c0d105521bec3488361028a0de41be878522ae07b430d898305e30bc44b392ad10160fb62df911085e33b142018401122621e44c38ea70b7a48c20f6c37906fa1e148ab80d105521bec348853b0a5205140f6862b06c20dec30882f113221f2c4cc87fb081a1ea48a4913d10160fb47d789710802269a178c2a901a218441bc837d0f0a0bc437d86910d2626340ac86b5107201bc3ce92b921991a4e8ab82a901a21f9431d86110df61a4451a86b503aa20e443f806f2736100c48d85bf12d90aa60f6825511c23c8c0f689af03da268c281825511c21a4c06882a9028a262c1b08703099e0bbc3fe875700de1d1c497469386f60df4344869327ce268a3a3c5bf0b7a25ec20089b684ab07b40b8833706bd07b679b81ec819314041bc837d0196095406446e18e0215ec84946698922195a30dc0d1028a0de41be86e08ad31bc425141ed83da0cdc0a2801d0a6e16cc037826509623caa0f6c0d1028a0de41bd837d1cb207b44c389a713361f944c985690b7201bc49385bf12ea0ffc0e084b1093915a61bc837d0fca264c3c289450c7a1a4c28084cf06c2186a0f6ce59028a07b44c0899906ba234c0e784dd22a22e5c3ff41ed8d2607b42818e5901a205144c1861522e50a06206955083db39640f6856908060a042dd85bd00de2432140ce5901a205141bc837d0cd20a04370c63b0c7a315a140c36105020d7446646699cb207b42b480d1028a12c481580df22da15ec1ee8f568c371d5c3fe850e8ad31a4c281836101a2051443c87e5099e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x199c4988159008a18f44af818711d607cc0f58fc282b307940f486671262142c34782d312aa253c0b181c7113604a418e944882af0d5c012894d0dfe05b40ea8c10808b05b42df86ff0a020d943ab87fd26ed009637f81d502da02b4348885b049e21944b485171dbe20043fe88030fce46d43ce872f05220a3419f8ee301a6035436d81a102b2055c012804503c6120a432c6ff03d20794333893525f2227242dc16d10b61dfc547485b8dfe216a42fc16d10ea220443886ff0d22093c965877f0ef220143cf92b90332145a42cc85502da07940ec871106ee0db40c38319065a0aac4408859110e4aac435485582da221442a88d9055605b44b989a506ba26d437f835712b6093c965877f10b720149bb4855910a26944b9885521de26d40b6835912b6025c6a34855910a0aac0b642139d92084c778483f980621c241bcc0312ad20ae2a994628f9713cc0b187ca904b015c909480b89b237e2404c61b032d1fee3a281968fcb02342cf82608f97075c91a40c18182008a0aac153039e05523d4c68f09a21d5c3fe92c08f471bc437386808f37010407c845b02451e562fc8459102115ae2b58e64801f003c412478f801e2aea3c6c00f0f191d960078bfe8d17003c3454759801e42f234ec00f0d391d4e007914082cf003c0b34749801e398a3a3c00f1dc11d1600792da8e43003c76346d5801e3b2a35cc00f1f251a960078a6482d3003c0b44695801e4b722e6c00f0b991a4e00793608c73003c9bf4239801e08e231ac00f222518ae00791e08c37003c9794611801e485a307c00f240d182e00791e28aa3003c8df4541801e46da29dc00f0d2904ce00781328a6f003c8bb4531801e18d2011c00f004514a6007854089df2c84818441f883e45aa26bceb305ce3bba25dce951db512ae14c8520889b09cc13a8f1e883f09cc13a8f4085070a0c7f44405842207945df89c887e307a40f282e729910c46293831087db073c3c7437d886a1542190c63d06410a2634c8a4483ef07dc14441378a7a04da178c41b05e10dee34c955484f7153c13d43798c8a35821bbd3f902d90d8e0428f4c85870ca47c841e383c60b0a188c52f0eb10c3e0e78a9c8513166414441378c9e04da17ac6ff083d0bc6297959085df072c5d642ed83ce16cc5e042c9802a07940068a2e85530aa416488d085a71a24347869127e22552164c4d111a90aa626f84d9132d09ae0f481e5065e44b20b6c16d03ca079ca3b826a850f006c0f3800d21e509ae0b6826b081207940f3884c84fb018c032885884d7030c2e88e60843716845e0421385b605da0b6c26b120a225410d89290646084c0b68909058229245f8892d0f260d743c588c30216367a10dc21b11c607940c3421b84d624140b6890904fa0a1c108821a850f0844135890502da242419a827c84d7084c0b689090a7a07a429581e503ce199c48a828706320cbc196892911c618ec154892d0c5a1a4437d94d71056205435981eb1fce09ac7fe42a9912a07a40f28667122a0a1c19688e3063204b40b68909003e079c00681eb06ba230c08e810b1e8a3d1c134905c850f07a40f28311061e1b9487f42818dfa1694359427d85820a02109c27d125a184c49482130666086a109c27d125a184c4948213118607640b6890903d214ac29c81e5225a24141608201124a16dc2d290e905c6402a140c1e9063607ac7ff421b91c607ac0b6890903d200540f2800d065e24141608fc51fd2086c0388e4e84fb084c1ae88c28427225413e8929042624b40b8860902da24240f4801f03ce0034194810b023a12ec14082871e920b047a3890504d60cb443388e30b660adc492428783ce07a430484bb05ba099c7b9428183d23e2416e8f4a84fb0a04304816d121205440b881e9003e079c006891f039e09f408e8177097609a41368f4684fb1d143ce87490f2a05b4484815102e2007c0068895023a0aa418c832f120a04ac160827d05f5084e0b8801f001a0a1c44a811d02da24240f481e505520cbc199890511c60b040858f491ec2084c7b942a983d207948968905063a0b040858f88850f184c4944281821622520b6c1e903ce0d5c461801d1232054c00f800d06b224b426c8895023a4b54085874d108605b430484bb123e1bfc954826b04de3d1a0b6c01d12320d5c46190a9123d00760b6801c835b0e2c0d64265866601ca12bc7032905095624392fe83db088c1178fc8835319c433b86f6824b4f2406f91a50096012441b40d18bca179c2fa40c98de21b9c33f406f8c8e15d2010c4d709c21374626401d83d2079c3528354802f04ec32a844d2441003e092800f115e1c1400b81cf111e007428784cd1ade22ac268835d117d007600788af002e073c092806f112e200c40e881f0c71005e0078125115e01bc44b88db10b60ab438286b921064ac43fe87ff0b4216948da91b1117e100c3a98f37113e223c45592cb04e2353a007c281024a0074037800f03a6420c40087fd0ffe200c404873b236a46c440e8705002e069c0d081a9025604b41f890cd055a236c40f829125621d944ae82710b42275c3a980c8802f04940e9801d01a25114952810b002e4dcc132806103da217c1ae888c802f074c00e9445020e4a9412a805b01a21c3c29d802106f22ad4a4b82cf0cf64aba007c00f01a2005c1bb837904ae4dcc03882f511ed) (ReplayFast.packedGroup 6 0xf646db40a79be211041ec8da6810f168403f86e90372142404c8b1f0b66021c0538b17163612dc25c83591612032c15b836d15c24dc4196809505862c72065c3610a1a2c342dd8b190e0a142c58a81c309fe1bcc2ef92c9102e18ec321879d163a2bfc19e832f25ad029e03f8099163e16cc2d0850b0a12143405384d3039e30846068c2b0e0a0d645fc836102a2039c1f780cb1571039e38292530a12143460685bb0e0a1bd42ec85df051603bc1568a3703e21a5c5d840a78a1614346078c230716168403f8099163e16cc6188509185212dc2868c0f096a029c1ac8bfb01ce04dc51c82b91ae646bc2ee41378a1a303c2dd86e909fe4dccabd8c3317ae1c0452b40e796da07ac1098d1a814f01fc04c8b1f0b6630c42848c29096e03bc0f880e700fe026458f85b318620d64053836117f5039e37a81c5055a0a945d940a7814e143460785bb0b421ba427f86f325921c04619868106662db40f58d06814f142c61186e90de618ec3218c33299a2f5a043c07f0132021c58f409980fe142404c93ff1631026628484df09b230a2043c07f1bc2026465d8087163205d40908cea8133345c17382dd19d61e1c6c04087810e0f8465d81750001021e2d985a100fe143458d8b0d07c20f6465d8da304f600bc3da8727010e02641ac855c810f16ec382925f235e0a2a03fc07f010e029c6f082a905ce345a053c4cd037e06e414483d1032d021e03f82a9099a06fc0dc8289032e504c0438439088637441e98da6810f13340df81b90512065c03f808707aa1b1c9ed8d170bf609f2043c4cd037e06e41448197282601fc05280a701ce0a4409b826b0e3e021c1ae82fe84d709bc1ae82ff010e541c6a84137899a06fc0dc8289032e01fc1e88d1681cf13340df81b90512065c03f86a905fe021c68b8ddd04de3544a65827c80ff0aa426681bf03720a240cb80a5014e04dc073826b051a0a4435482ff07b60f846878d2b2a0e00cc2a6838100fe340a135c137042604dc07383ad099a06fc0dc8289032e34bc13582910d620f8469540e7855210e407394131a35039e15480e70ac10a3609b83ad282609aa09bc2a90a1204dc14684db09aa0444563428d855204dc146835d02222b4a164d40f1b290a3609b84cf05520444284835d159904de09b82a9099a06fc0dc8289032e029428582c906ba28fc61382e705c207ac0ea8a5d051a2dca164c35d186904de15484cd037e06e41448197014e027c28482c918520b840f584b516da142c611850918520d5c5fd863f17ae0cb409b91e91b290b2635482a9099a06fc0dc8289032e029428484d1187e28dc17382e103d6075452e8b6b051b4dc414642a9851210aa148c50906ba30ba147c28f19e10a36284828c81cf0a2414784450872110c6f880e71b6d0a3e67e8437088233b40738ce2851b30cc61684d118750a260c894271982515468f4287946e136c526427d9b02064416d8cea84d7345c25a8d1a847b375425a8de28427142c2849415284610a414741f38bc209dc2ec41e39b0a0b6c68f41e183c233f466a82dd19b907865878d8905b634ba0eec6ff254d0686321955082fb16ac2d8852882b316b42da86d482af1c442fe40d3812e4c8200ac2c91cbe005413e886300c2224200ac2c9002a0ddc069415585ce3e220a9c699294d044e7648ef105ba3c0a069c1e90035005616480d30e2200542e2853d022647442f4411381a610144318711002a171413588e7112217a43638901269a23d2069c0d30d8e0d7414340d3859210140b6852b0a7223e448085b718060a1c1ab88ea804b0754069401b9c9a211473b4015804a005400d88db02d900960128015003605b443a888b06ba0d6442e8871039e0ab412792cb047a1dfa02ec4190939009600a801b00ba05b4012885d221a200c40e881e80bb006c0ea801502da169415985bd28bd006e02e801b002a05b44d688d506ae20da02ec01b06ba2352012c16d06ae20fa00dc881002a006c0b6915b12ad007e7c38f7305ba3d1a00ec2c102163dca00dc015003e00940e6816d0566007404b819b0e5646c400d89a102a605dc08588bc8037006c0b8800d015207a40f38eed029a084a012c3591115007e00a801d02da16f400f82b3015a477a00fc6fd02da21f434784d90b4a471440f401580ba009400a816d003e255c46a8097003a0d640e6819b132e26b43958153055204268d88f00803f006c00a800d015205b402e802510aa079c0ea801f11920aac00e835911a2237c48e9344803f0754388816d003e042404b819b0e521cac39787cd2362200c8868113129a258c4aa92cd0d320eb40aa84cd09ba130c4a784190b660a243ca83e882ab1a646a0817d029a045426484ed129d044e00e8359134104260ea816d012e1d2c0cd405d804a00540b6836510ba21d4429888110e2073c28380b10b7e007443e815309a60d64445910d0dfe4d1434789dd27121ff40aa8a990b4e168c3ab860d07e20ec408981090aca0782022c6ff0a2d009600a8855066e0d7c00d800d01520bb200ac16d10b20d5c1ae80151116258c4bc89ad049e0754965877f0e62445403088bc802b0d5c42c801b02da0a1400a80c506ca07a40ee81e510be00944b7885712ae16fc12792cb0ef21e7c77182c1127e199c135898f115a01744d4402586ae07640b681e903ca00944a6815712a6)) (q (ReplayFast.packedGroup 6 0x466040a7805a38041738d1e805b00b4002871d239e1c8c05380e7000a1c74364802d239e00c423585570c6617ec6c240a7805a001438e91cf014e001438e8dab08d64e72053c723005a001438e91cf06fe029a04cc5530439011e1a0835e8063011c16d80311a16026402340e7991e0ea46d54099820e0afc002871d03c2473c0f14047857e00c4002871d008e337c0f091cf19e101fe00392b4808f001438e81930aee011c16e92271c01011e00285eb0e3900c618c802d8dd206e41b6400583861bcc03f8099000a0a2400282230a1612bc1474005800a04bc1454005800a00b418e807f0062119401687231a660884002842b027e10cc15480870f5a1d6c0fc82e11a2650dc6364031805a1c8c69982210856001404c807f0866142c28680e7006236ac146808705e61eb43ad81f9280e3702018c0990de6070c69981f1062a50f404c86e90de61a142158005005a13340dc81bf0a120f6c1e58197198208f40ba8b2d06462c02016c099005a363439183a918fa0e8c148402d813201fc374850b0de60bb40774005813201fc0e281c3037206fc08b8137000a11946cb4005813204dc03f843305a61c8c08b8d33043200b416d8d790a961424285940f1b2a03ac37981c303e20c542fd82cd068235341ba8031033a31f40ef8d8d2a2250dc3d687b51b221d6c023841704a20012016c13701321bcc0e181171a6607c418a872305a6152c0ef802d00fe10cc285842b000211c49e09167195e36346ca8d7906de54441be85f30f5a1d546c9413781321bcc0e181171a6607c418a82d300fe0bfc2158469026d045e169811705c2045c169842b00020b8c16a8cd1141e362208bc2d30132366c08b8caf058610ac50782dd1af10b0e03f80990592133408382c308f6508c6bc41178e460b4c2a5807f086602641648d8d2a221ed439a811700010b261698099059210ac19882e71b350cc6164842b05ff0b8416942c985a601fc2338107000203bc17182c885db1194a0c42c987b6334208bc09900fe10cc285850902ea00ac08b82c301d60b246bc42d385a6067404c8c6d1a16343c1768d2f07b6328c172800085db4e8468f42d38e46067463694370746344a161c09905ae0b7c6cd4291a86e3642146c07f099a11d4a118d84833b067421582230a1612bc0ce842b051a0a3e04c81c5038606e40df8d971a3e0b8c700428d813201fc0e186f3051334cc23481f1062a0a22111c09900fe1ba437993c50d01067604c807f0dd21bcc0838223051a06749e78680833b041c111828d284606e40e18099038a142c0df84af033a3612146c07f051635ac6d384651bc5088e02d8099020e1c8c03f86e90de6102c1458d3304460a3425a828f05221a141d484651b1a0aa61708d0e85231c8c28584af28420e9c6e0428f80fe35ac6d1846504790a3604c8d3303e214241248a788517026403f84cd0dd2142c3798681095e11da144c099038a070c0dc81bf1b2e347c09bd16705aa3612077c099037e07140e181b91b2d039e0e281c3037206fc09b4099813207c407380ef1b0509f601c811c81df039c04c80ef1ace46ec39140ef8e46026407780e703e225fc21582e71c0103be68f80e7813201fc26680e701de354c6b3812f08f503be04c81f10e4603bc073807f04fa113c1d3802d00fe10cc64d8c8b0a8e17b41ed8c6507b20f2c64b8c9f190d09f604c81f10e4603bc1d383a31901039e0f88d328133026413e8d1e81331c8c073807f013211941ec83db1bfa09e4660427d8722039a04cc09901ce142c13e867b095d09f6083807f099a11d4a1181e28133039c03f842b08d211c44ce8dab07520264647426b89a22b9210ec5950d8e16da109c17128b504bea1181e081cf01fc26686f5038a0a94097826b01ce084c10e8ca30002041c16f847b2846342210ec27318c1039e0e286f5054a04bc10e80e71a0e0b741738d5d141e10aa10ec6f50dd24eaa073c5ef0e4608740e286f5054a04bc26686ef0dd214341f086cd01ce34ac2eb86b1171a091406f840881cf071437a82a5025e09ac39183e10a1a102406f827501ce325a135c3db04d6084e6838213195509ae89d8723099a06e40df826b000205d4083819704260f6426686ef0dd21b3469585d70d622ce2135c4cd0dde0714374850b037214341ec84090d9a333407285d70d6250dc6238c1f071632da109c2e7000104be6bb8d2f04e6099c6688d5b04ea4cac70a40e7875236ca065c57b0afe2baa043c54900660e0203fd42700fe04bc0438d33019615e43918223191d032e39180cb014f267404cd4371b8101fe0438d3303e2026403f86f5038a1ba428586f30a1a1a1410980a70662039c09082a5085629540858b15161a348c57a4213810e34cc391821d0432341a09bcd97191e04fc678412f813201fc284812e8197509c065842b07960f6c04394131bc63754a168cc081cf026403f941a814f026403f8509014d032ea2e8086814f2b845b684d316d5026604380a70aae026421c8cfa814f317c04cc087282601fc04c8da7088604846764099810e504c2ab8099273e33b204cc087282632942af40878dd21bbc26680990d9a0f3c043409980fe029c04c8b1e814f142401080a7099e135459a40a78a12008459784db1651021e04380e7014e50540658445051d032e67e84430195039e21b84350197) (q (ReplayFast.packedGroup 6 0x1f742bd85d722da053c25884af063a2fcc5f681d3061e4d1458393f117cd20360ef824520220f6c55b87d28c833e341d486408ac7208c72a815a889b4d3c8c683a9089a543c2b147d39c8e09d4374477d8c5e18c41ac85251ad11a765028eb104ee3d6a2fec6730cf203ba0efc28502da1a74a7081df0efa090c31a81ff03fa206c2ca82970bfa278440d91a700da146401c803b06821f4c3878f6710ad1f4ea6c885b0f822b2c3e983dd14c211f23bec1df0d3a08fc199931100fa1ccc03682a1104a00e401d8359068238943ef946f0aa63d3a0efd4e10d3a0a140b680b7101a01a4033937303b601f434b926903fe33643aa85fd06da039c37186c50fbe15540ef83dd08060f3c72a952b10b621549a0835f04b20d043ad84ad0ef921562aa885b06da1b14371952b0716045c1ab82cb02462154229877d8efa09cc729477d8efa053c18e900717e62f9c2688bec90ab155442a827310b23ce478e8f071e620df4796485990b20b8c1d18f2890ab155442a41dfa4d2203405b940503be1a343ad834110af4bfc7a7485590aa21741d1885690bb40bc16c900290b7216c1398bce90b7403480a83a3201d216678282d91e41215e82482d92011215681382d92001125e24b847290a7394c13991048d3b0f6434e484585f2202234ec24b066601f4425836706d209140fe81fb03fe20dc3aa829701ce0f8434e86bf06b203bc8f38405107f4614204469d906e1d5414b80e70b2a01f42db8527107e03bc32b84910d3920fe3aa83491e9a472c1af88090012006427981970856106409148379046395441b469d8d3a09cc72b903b0752407a41bce4704ce047a413c6411c5a0ea47c648258d5a0a8240fc5950a51206e4118408902f0be42574809852e1d5428c80e70fe7006409e47d38e2e0d743a181211e9609cc75b47c19e2e09cc80c47959fc609a476b47879dd23b4c1348fde89af099c13984d685fb0bf48e844ad81ce12b4147813d020211ea3bfc491095d1de651089cf2a3a293a38bc7790e2e28f415c8c368e2f276c15c87168ef3186430a8a590572316a3adc28502da098c29b874a8eaf07840c581830c191d561a3808b0a311d2e1a380e68e87176415c8735aa82206c04a47278d7e1b1407747238cea19f4077471f8152004438ec4010739101602b84048def06ec0b481468deb0e6ca37848f0f82039a379c5310c72023a377c537268d1ba675694991d320e8c74f411f9cde1ba408f8e708dd30e8c1d28e728d471b54340469d9e6a1d0c78d42f596ba2d245748b8505ea2e3231ac5cf0c691a463d193948d0f00440b9466f8ae2416a326c20d0e8a04cc073464380261d2231fc6eb0dc61a0231ac6f10dce03c403e858f2b0a1e34340461b809e395455f45fd8aa61e3c2fe85b68c1b04f407345df8b5e1c2406886bb0bbd067636a819c8bff4c4420445fd8d8208f22fac48f073517ce20083988bdf11a431745eda34e4ca22f5c1bf041d178602789e08bbf06fc2944561a7ee1a0c2a986d48507158414145d98bb2044408a89ba8bb3271c08589de8a7714ec36645a785c20b947fe45a39ffa45a4872459185c20b948b545799daa4cec7fb457782ce131a2b5c2e105ca40fa2b2d0d91fea0b7484c456185ce19322afca9b2185157680b9351215914265e0850923cd15460e2806c8a9b0274011454b9e8e0b8c7c3450d9c4a2f02285cfef20ca09b477b4509a70650ba27fc343085d132e0f182ce885310a42658f2704da421a265c26f04f23b9a25cc59b079112de34e84c889331a640b744839fea3dfc16d909888d717b469f442f91420b9c16d910088570f1426244299da240b41388fd8882f3f8476a82712085101624c92ee87e322d41d3953c87df1c0c0ea806315190f1e1e386a109960ffa1eac4190cdd0f4e14b80e6876303bc176946880ab015402880e6872315b45d08be0871700e4097437783d63fe21bac37506ee3ecc2208f9c86ef10d421b8fa486eb2a2c7de41b9a3521c3c99a8f4d03710d86184830705220cf604580e6866f192ca6643319ffa438c1178e8685ff039c3a2812e85e7438485c83a907463a145de90c282af3bfc77a83a9074638745de8ef6800300040ab42ed80022092169c0010ad50b260008808824b000409240d1800203420d4c00103510b0e0008f3c857f000445242a980021642149c001085d0a4600087d2851f00048a3428d80020a4a0a3c001028d0a2e0009178851300048ea408180020202128c0010bf908f600085f484470004733422180023cfa10ec0011f15086600090f683f3000434341e3800217fa0f0c0012659077e00086348203000408041c78002186a0e2c00123b5070e00087f2837f000488741b98002209a0cec0010aa104de00086a2825f00048c5411780024622077c0010ded039e00081c6814f0c648838225161500c60008181231500b60008825073900162ca825f0fca49c2000c0050e3a0004a9180050e3a00b4018872307460f5c68740318002001438e850b0062117c254403180621c8c1d1802d800203bc01694370e46029c07383a90061039e002871d0a16143407340ef8002001438e850b0a1a344ca1b872318da0ea468780e79a02117c2918c82805b00b467382e71b99029e0168c9b05ce31a2018c02d1b6e0b9c6714001806236140538cf101ee001438e81932b0e) (ReplayFast.packedGroup 6 0x81432a813b044a03bc405836b0e16039caa3814d030a0fb4a5942c58e1e46a41979195043908161b3836081430bbc04280a9050a05b405b81db156a01f415282c506c20814a4b86e50e1602841af83410e260c4c257886d026600fc08740a181421932177c0f10ec64c4437382ef0536448420447578e160cd41b642ef8ec602a437389c9010a02448c9936f2a9a2114a5983592a8e0bbc40546e78ec604141b180f1016e076c15286f10dce0ec43ab4763815203c48ba875787b61f4a38bd34f231a1c5c1d393f504ea3b4238bc27304ee4d3ca32918c8d571c1c10e468d8b9e1c5a31ac04123010bfe1ed80df0fa50bf65bf8ae90d562e2a078c0f10d8e1afc36287550b2a02a4142816d0b6616d41ac85190022006405d82fd0de201f431a862b0192537c1b382cb01ce28c430342fd850a05b407782a5029e15c410640f181e2171c20083e107ba1c443aa80a9050a05b417e81d906ae065c10085190d5a002400880190176395409182ff0cde0d843ab94bb01de0cd4252933923990bf607885b10e2202a441f80730b8e10041ec83dd0b2a0a140b6835f06922094077814f066a08040db876303e2205c72a82fd00fe07ea078c7df01e2389441f80a90d1a1f040ec83570a321ab40048011017601ac106836104491f0615a82b7139e0c943ef80f12a8e0d7ca59834902161f047d5870f01de192452194b509be512a3e0c9cf084652d2346c7df0aa603c429395471c4a211442b81d906ae146434686ad0022006405d820d05a20d846288fab0c260ca43e04857908a1f7c078954706be52cc1a488570e1e087407786491016042c26f885b05722ddc42c8b5490b727b44fa8859863a512a42bc8451f56108c4054845937a0ae453e483f880e02dc3b1875503b6039c054828502da212c71287df047647ac2aa8ab50d4a04ec41bc4af10a520962e3828502da1c3436a80ee902f06fc106480b93f20ae45c248099e323c741d38e208eff0c2407747439d9e3f5a0c9ced104d23f62054c0a90b8e44840c9884d248e06dc100823f0d4f0f6441b465788860dd2327c375088e44d230bd13704ce1e54a7c8e18892f1a7c2944193832602a42e394e12242165430b8497032609641a480a90b8e190c388912107b210041f0864e8c87001c321464f83c6214a24bc0a90b8e44840c984970b2a538430bcf0b0a3207fc66c86170401125e05485c722421654388828502da0d240778497030e12bc2d8861185f21944294449781521c442e3834901de44842ca828502da07fc24b86d5102e14a224bc0a90b8e16c489044898df6202a217c8a1085e401481f445f8a6a098a129c0d123a107ee0fd847d08f6122425741fba7ca043a0c9c0a90b8e0a140b68245049607fc0fd81fd22421c441b3819304a618420c9c0a90b8e44843aa8245052e092c1b3859503fa07ec3a183570d1a146440480090032117c1ab80a90b8e44841ec824b06ce039c12281f10e220ccc17e81930246193c077877f092d193e05485c7048a07ec38882c322420f64125836701ce07c419982fd03fe193c239800108321a9a327d4ed1c8e09cc32788251c3e0b7432b482585ba3c123a1c0a90b8e44841ec8755048a0a5c125836701ce1c44199874301de10143bf810e901b0f7423e461186b221143084287850e133c2688a3e8f4712bc8b647438d7e3c3a128c25108f51ccea9c92688e2f0a140b6807d0b9619a63c687a28caf0ea47834653a3ce0fa2327cf291e420e9471545599d7e385c1d48eb8832b065403a44ed9eda09a475f44ab9d7209a47b4445f87ba065a0f1c2d30739077e0ef8fa31c860e947d441df83be0ea41d18e3883bf38dc1d38f9a829f194c327852881530a140b681df029e02a4121824b03fe07f497a89e10a4212ac20481e30e1e41148d3806d1e9a00ec0778645145246142cf91fb104a1d642ac41e3a02e5384a6c40a9829e02a411f85fe8153077c0f1916d048a07fc199807d0e660d9ca70814f03be0a140b6940501520d5c2b192f50522215c6b487d30a6a00fc2a0865681530ccc03e9405048a07fc399836729c2053c054800b25ea0a8c148845f027a195c0738535068e35a222fc1df029e0ccc0f187b908be01f4a0292f505460a44054803f09da0d6427b91e708ea124c41f44ed83be053c199807d280a4bd41518291015200fc1b3835f068e039c20287d288bf1d0c40641e3866601f43998367029e077c142816d09da078c1ae8717089a119c22f8197070a1d120f1c24503be13b4290829703fe0ccc03e873306ce53840a788250cd21194233845f10b2078c00c808b0c19078e97f807d06d20a4432b81e3255d2166290833300fa0d9c42c808d0116039ca76883e90b30d9c1b48f4d05221b34248874b06bd19a60ef844d09db09140ff833300fa53840ef940509da06141ab86690ac513b6199807d280a053c12280a9001600fc42c883706ce0ccc1b18297052212bc244849109d9216619984b089db039c1a3835f02de479c27684c290af0d5c0c28367052e0a446b480e70a6a461a38bc62f0e2e107a42ac167099120963a181210d3919a61b38297052235a407385350cd11e067b787808b37166c077481b81ba07144f0480d9f7209d47aa45098a120fa2187cbc5299d053e406805b03be53849b9807d0d2e07fc66c94970dc61c2c06f934f202e)))) (q (q (ReplayFast.packedGroup 6 0x1ac13a870d0eca17a42e282ab0a42056ca3480070022531c38f81d901890aae035813d2afe05cc38b801128d109d604e813d03f701f4890413d813a16cc13a83ed00d604f42a981fb0cb2027438880150baa16ac36a85e507c20f64068844d01de05f44e484ed0ab61fa42a084ab0a92160c3c388130cf61ecc1b681b503b205148cb82ab010e0bf2155c2b5058a0aac56d8b470ace29b2162c9ed063a26f215ac2b505562b6c5a382c714d90ad645b89bc827b02742f283ed00d6027400a871103f60bd42d885ab0daa19fc3408367027a0f8430b84ab01de0f64200854107520b141ab82c31c3e09cc15a42c586be0d2c1a282ed104e0e6c7608120827b1d54994818d29c613b4008801901ce03bc09e848b0d25094e00887f283f70274129806b07da09d404e8711058a0db40ec807d2a1616ac1f083d907ba1004320932909da0024008801901de078c08e81fa858b09d403583ed2a160f841858f59058a1562185c09d00d609d403e85ab06ce1c4418583348c833d6425586631d99156630987e886171d54a7184ed01ce0c2c0774275813a16c41f083d904ea11341244275865a0f641f082748a831d0c13382731dc913b61a4825e89571e5413382731dd5113604e85e50bce0fb400a806b0b56100472a86432652097c0088349037e03bc0a7820e87db101c04e42b9857228b41558ba285730ae41568a02866f099c19c414d900e0cda082d51705720ab4509409d80d60414a7883ed00d60414a78814d06ae0274035824527724edc30b414d80d60414a7883ed02990d86a7782b9055a26fa0a6c06b020a0d84a788359013a053425542ff85fe1132255c06b048a4edc290414d820a005403594f106c21c2c36385b50b5a12ac277824503e20532255c3330d450d86035810529e20fb41b0444da9de042c9cc436180d60414a78824b020a01ac1af94f106ce0da41b0809d00d609142908347069206c21b0c35f1c4a0d9c03594f1013a09149dc8221068e185a19bca2105562e6217fc2b9055a3a5a082c09d00d6076c3e7947101ca100c059810506ae0d740a3833707b21482082c09d03b6039405a84030f9e01ac17f809d080604141af83ed03b6039405980b528e20cdc1ec85210e2e12ac1a0866707350cde04e806b089a4ca4712802d0c850416201810485fb0d842ac82691c61041604e81db01ca02d43e7806b020a081c4e482fd05ff1c2c1ac81470a42185c35f81e285fb0bf418c8eaf0d4e2d5418f8b8a85fb06e417e82ad16aa2e148978ae9171a137c978410583b6039405a9471048a092c10780a106d22f0455381be813b0274035810507da53c217ac70f066d0276052809d020a2ad403e81db012201ac1f680d907c2100c1ef83d105fe395471489c90d4a0bd4073870b06b247b412e86670ac512ae03593e92232056a1f6c32d04950bd61af92710d4e0bd2082c3db02090bf65a68adb2b3a2d1a17ac2fd17090316176839f018a15020a6c14d0ef20aac5e38b992a3a2a420a6c2b9055a28344df951d140104160358105095653c2082c14d0e16525c1ae835909da076c035809d0146097406c83e107be041463982f50cf604bc6b282c30c810bd60ed8756837351ec53e416580aa081a0a6c4ed012201ac04e80a5014619344e481b907c2100c71486ef015205340b282f5055a2b6c5a383ed16990596714806b068e059434680228d4f0ab45a58adb168e552c5a6468d80fe1e0489782ad28f6042c56d464d89da01ac5f081b88ac712bc79544ed80d612ae12293b90371109e054808102dd0d8625583a909d90a860eb819684eb01ac12293b91c8e09cc37341b980d6391c3e982672656047a0d8c1bf044104160d882751d3502860db80a08153038406c80e68143538c296822080d702a4050806b00e649a4a3b81db0e6601f42e791a919b102860358823054202a403584270e16208c35f81b90142173c346836706c2041401683e10c2d109e2b184268c87047c13486e68ac701ac42686a70ac5185e30b827304d21e540c983a71c95109e0358823084e0a862b182a1053e173c0fa815a8ac701ac2b1442780d61d84150836180d61a9a162c1eb0f2a08d470c82b584d2392a0dcc70b00d61afc363833700fa0a8415180ef036e0c241b640f1829e03ba050c2a10546014440b406b8152028411d80f103720b1403e836100d602dc1529425040a45b4257871306820cea035c07d22423eac0358009006e00e434e82b506ae0d7413195470fe20ade309841e856b0ad408594b2856b211415a82b7139d06e605080a903720d5c0399335016e098c9b7852d23d50d860088642837302a4050823b01e20d840398bc303b6101c13e869d0c9a06e408281c5267a109c13bc72504ee1d9a213d34f225e175c213464d814202a40398bc304fa076c05b9335047601f43ab82a50e920d7c8f5803b0682148c297910886c30284054808501ba00dca129417020a0712177d037203102860788361058a01f48908361058a028480880f101520bba162c70f18a20cdc8d482c50682076435e835e86c3028480880f1015219341b046e790122e441d48a828c9b404405480f10e1e487438b91750bfd0dae176839a86c301f489082ef9f564d3c8c685810af62114112c06113f5028607880a901220d8c17780a1058a01f489083db08121f4c98880c325fe) (ReplayFast.packedGroup 6 0x1e1e0178ec8862f056c18b4781a1b2426416f8f7e8ef3101c03947719f063fe416d909c8ecf19cc15487588b470cbc4a3441f883e168a007c761001d1d963b0878e8ec701ac550460b80d6214214bc32929b9028614b80a0862314d4188460380d635f22e4c7610c150d16301834487ab1a841ea43c78b920f1a215c16b085505f60be840700291d86a4e80148eaf072c51340cf80d6033a3a5c3251f311d2632a8dbc8e873d1c7b1826d1d691cfe7f690b904f23bd2392c06b1e8e3e1413c8eb48e3f3ddc7f682db212d1c6685d8fed05ce3dda38bd0d720d209c477d4313862656040994227844e3a9232bc4390cae44a2302c6052a02211a37bc4af096218b450d42f1895e0bc425846ef88362a5a353d3b904891a7603485310a6e040425146938e121d942f485c10f1a0322327d1350c9e449c1ba45dfa7fa1a4c2ef82428d274ff4384938b0eca1a440e1878c8bbf1c242d785a90bbe1a8a134c0e304d1184630880ee8d1b1c343b24283820e0a0a338c7bf0595194636a81870d7603ba1a2c3450599193602a820a845308d41148e568c8712bc25884530f0919061a28288842f0b9c7ba41ed973a07b482b8217207518b6257865502fd183624a847281db03b43064617837e0822306c9210c1d18069a38be126f20e622fad063075239b20b3c16709890d3e9b18ae084330d3c95e41938432064a2b9c57321b5178e0e2860c89bb137426d8aec814f029c9ad458380224ca22b9ce81074e42fa2afc6510ae906e609a81b88ab73c0c7fe826d20dd15667f690bb05ba425a2a8c06b1dea3fb41369062899f133c5974017802e12ba2a4c4650c5d150633384ae866f01ac19b453985da17d407345218c7e3d9c11144ed8e1a19fc81184ec8a2701c499a81c5068e0972277c6e7023e09c437444ed8dd6088a1a9c13b0caa039c1a980ee82f705ec33344d79caa199a25dca8106522e3a1f9c19905a60fcc1a3802c895b391c37482790dcd12ae1d48e84866f0cdc85c449780d62bf2210c06b0abe108419b83a515f11246300825e87e7097c12e852d07e5113677f8ef507463bda1f6ce4d1fde0e947f643619ff23fbc1d18fec86ab3e0c2898f78869737d400b8d64866f01ac54f430b88f612c217fc06b150d0bf60359061215a09c477942f983a2278a174c35925790b1e195832313d90006000823d08f50ae604594ac856f01844fe42778ee212ba13ac341059a14d46b44251847a094211dc1d9040106e620e849c832702cc11c41418e32137c2688b2a826f122cab141058f4a1c4a04ec0ef026e125a036c69f06a901ae04e806d00e6027406f809d00da01ac03940c58e96051a035c0c500da02740358bc3266a2efc290826104ba14b41a3928304ee101c0dc81db06ae071c13a40c580da027411d806b266a4ca4062406d820a02740a0806c830f1b5433f406d80da053e0a78709020a027403581930bd2061c290419380da16cc0a7c14f22da053c082809d00d617b43c3414f820a01b404e806b029e14848908187a34e05ca0a7c10500da027403583d90bda031402791ff029e179c00a8265030e28a43408573055203443ac882a829f16c41ee840128de501c29784870bc612c2082c40700d9031629083d9032501b6062809d00d60414132870f00da1dcc8ec8243029b01342f5406d818a01ac08290450e1e0274132814d048601340a7806d0ce200e417f869d055b1b1c2a98267855216da0a7d2190d02192c107414d829e04169b980c580d6099c2778361029a0314156814d018a04143d142ad8652405a082c06b04ce02748d384ef029a031403e83690a420664130825d05f214941ac862d056e0412133c14d018a1e8c15c93fd00d60274062814d03b6148437b8243202e099c1a083570e261f7405082ac857303140a682b922d90ab69a782ad013a01ac1c5869d0af62a4c0858afa8573031404e814d00d614840cc81e700fa12bc0ed83690dee03bc248826981b6039a133c06b0a42090c9db813b028d06662ce84ec829b05340a7c09d028300dca6391a71035031603580c509de053c0cc86c706ba0d6495e8361065219041968140833301ac062809d234e4ca40cc814f09de0aac320419980d60314082814f09de01f41b4813d17a9053e062809d006e531c50e83670aa1031603e809d00d6019c06293fd03321b1435f82670aaa16b4077814f0bd6090a133c0c503321b1435f814d013a019c1334193895615041d1819284cf01f4077809d00d6090c0df820f061a1c4c556883683330f64155806b1c4a027403380c50486083c0ed93fd029a0f74201946f10a612c4257819906ae0cea0ccc0db06be0e2c0b482b908f903160a680c5065a1b1c0358359257a1b1403e82c306ba076c04e80db07163d6426b84bb04d239f20c9c19304ce09cc77340c5813a0534034806b018a076c0cc869506ae4af406d83dd079e039c0cb80f30de506660a6809d00ce01f41b4813d07b20cb4062835f02d2076c712809d01b60f7420180e7071651bc429819909590ae6257813b01cd066699b84b0829b037c04e4141813a016c035836109de0bfc0a6812b05720b045f887990f261cfc3c5879f02820ba40cc8336856b154c06886328557154c3f885b684eb1a740858aa5225d056e2da85ad029d04f611e9318818b14e429585b6813b027409e83ed002a)) (q (ReplayFast.packedGroup 6 0x115c2368fc9040652c2098c513014e0684266828114f61c3c3b9868514de192453b813114fa101c4de81d50a2220043f3929107120f5c0874131912204c475789bc85033abc364861e84070f1c97f41a1864e080c082c513014e0414242828114fe29ec18f8a6f228a068453b44858e22171c2f486c70279068620389bd03aa1c0c5368c1103410a06203806b0d6e39fa082c06b0c1212142b8860906521d2c4228b870caa2f9491081050e26074c2b6942b21061ffc4018815103a0a0440d84ba890b01ac242857194fe29f42bd90d4890b0ca43a58b8716f2074c382812d21061ffc4018815103a0a0425d870b06ba2bac085830f292e1ada1e3d19f22ea126c24e85710eb9080e28980a71d5e0054193879723b21c5c53d89bd026229f438693f7043a19245378a771dba06862008a72826307548ec87970c123a9c40087ff10061f9c40a881d05022a0440c86230c4a1aac31b86490daa29d45378a77252606840988485040629cc2058389078e29e2140c2810c051c5e8ec8797063a1c5c3a4861f8e1e1dcc34282c50c9201844a1861e8f0301ac2d285dc8eeb01844fc4749863a1aac3128b4f06ba201c56e42818dae0a0238bc77316a50c9e289864f064d19ae53f8a7d0af619aa327c06b0c9d19f653f857b14f919ae8ac82e32075193e1ec8e68864f1a0c33e864f064a0c9c34f806313a1193e341867d0d3e1adc4de8a7f14f619ac3ff91b10c9e0ee425d90e706ba1a6452d8a79012e353a1dcc06b0771193e341864e8d6f0ca415b469f9d520b8c72b467d8d0619f4192806b080e0c9c56a857f21a919f634184070c9f193c25d8d6524020d7438580ef0d32195c53f8a7b14fa296c53c857b09a6454a32bc3290e962e1c575887b1701193e04d8a7f14fa16943ba409b8e96169404d461f863a01845ac8b5316a21bfc096830e8bc719140be4515816e538a289c06b214d13fe07f82d086370c94193831a899f008426d84ce88f343ec7da82db207111d629a878e88b316f42dd8af288ab1c1437e8c3487cf1b0435d80f0807700ec06f80728793063c0c280e686eb148c90f435185a2569414443438ae21c9c712428b82fa170c2ba427d8c9e0dd4222865682df29ec0b78a5a82f716743ac403b80d600ea0b7ca710a2a2a02038c55305521aec2db403ba66a00ec5e1827d00e6038c01c80710267060c0e2403b826600ec7578072807705bc5e1813300e6038c3bc840300764e8433e8343051500ee0b78bbf0076505c099807301b60d0c387817b0aae0e1c30f878b01c600ec2898a8682f72f0c413813282df01cc1a8816f07ce04ca0b7c07308060d4406d817b00e6100c1a8816f026619e43f6804f28d23e5c0f1823d0d7a18ca1a8c21702de01cc099840307920d445e180e30ef219f4145c01f059e0b2c26582332b4a0d0414543c986a22f0c07180db0e1e3f942f18233003d0d4627f84a9027609a41a88be50e263954302878486a313fc254813b04d2192c33e801f0c0a2a5c3c2946906a2078a0b7c13300e605bc1e483e78cf63aba1e4c073080605bc5e18133094a038c06d8779003e0d0c16782cb0a5e1a7c8f585e3069a51dcad28723042d0d0e0998ab500e50c467bc880b218905be0398403068601cc201831101b605bc0bdc7ed178605ea0b7c1330c9201cc201831102de19e422a804f28d239543d28716862304cc341816f178601cc07180db003e0c4416882cf0606039c1a6871682df01cc20183430fda01cc099880d07ba11d42018bc301b605bc0bdc7b302f505bea3784190c4a19e40b74343a80e1fb20b7c0e301b612541698aaf01cd04ce09984b102662f0c27f816f1df6435c241827128560d04834416f8aa618c42fd8482826704cc0b789c507b24cf422c93a1009612743d1416f826601cc0b783350686118423c840307d212bc4ca87f107921f2c1f3835e88f30cd43bc899505550d0e5e1813302de05ee41d848282df2f0c099807302de1184228817b08060fa4257813b0caa37d454b82f1104905ee099816f08a201cc20184af0caa37d454b946905e21c9c98c416f80e6100c3f6807301c6036c30d9407027605ec3a4834301cd03fe07f80fb01cd04ce23c816f177e271409984ff9efe43641738ff482df05bc23cc335042d05be27f847900e6038c06d84af0276039c00f816f08f6106ca69416f978613e4275883f02dd13fe23c807301c6036c1ee847b095e122c20d80e729a6007a23cc07301c6036c23c81010f02211c18886b70276039c27f8ff488ab430499c845507d2165c1e4431b86362a8a422c325063a2d5a41fc3411781152e3838680842f152c10b48379fd63dd416d9094904f0324265801e904b0e7472a852d26f20f241f382d08b37569411e45978b2e166a40dc69b10271c2c077414b8216052a2d3c1eb1e8d152e2d3854a90170b9c7f748099fe20b9c7bd42179fd6085c85747d38fa63fe2403c12114d51fce4888b5a8b471c3c32585a28b3b16742cc85fc8fd30c9404a47d39f060b9c87147c18c960aa23b3c6790ecd007e141801e8f7f1c1c3514787806a1e1a099c03b026618b23d9c04f0c3645141cd47a581de1a5c512479f809e51a23ccc6eb0dc619fa303c6f10dda181c2e64795886a453a3c9d0d92166110486946518e0e19423c7c5270b6d032e0658b370b022ba23c5c62b0549) (q (ReplayFast.packedGroup 6 0x882059c0ff108a40440ed80b30d4e51c425882210a464e7c08740b3908a076c07280b528e202cc1969011060608e43a184ee860714cc18147438e860912277c845202203fc43290110d4e13ba432c04108ce1a9c357831e895712ac85c486388c6119c1f4484581fe038601e80a501b2038409741618b7a05823a1c0a11d250ee6035801e869b1b1435f8844833306640fb80ee86071d0c12241b186060d3407340ff848a2adc19681db048a03fc80892af06d206c207fc32d03b609141b480ff03624aba07fc24503fa03640ed81e5255e03fc1dc485f8dda0d8c93444b786f6389425b46798cf23dda25cc487159d054e0a984b90d99201e1a088068f83022c2ce826287cb2c4c1f287c090331a0c40c86328743199c9bc83a090bb2d0c70d485b8a4639423e8c6992a5d0d36045834d08be13fa373c61f0945135607f84d48cf33e0c1d48e3289b3100c1cc44d5859e5694265411f9c8e047c13686e68853154c31286790ce6099a140d2ff054e0a043e840718dd61b8c03840938c16024c1d3842884532fbc58184d917c5089e5648229044d0c7e26a831f10b640ea18fc31f05ba3a341d390f08d434e0c8f382630d42130a42dc2dd21f921665a38b7516a6348c5b1485780d643523f1c7e3090515360e5854c90a70d9c0734851980a3fe23e5ce330f963a1a390c72108f521162d68610907727e426d89fe823b060c08e448993e612245704827812e2cea244cb7116e612245b5458d8a0214142838c1289bb13742c68b888f1744ac75183a922a503ce09193a301e51d861ee83cf09891cfe035873e81a701ac069468d8ec21e2a0afc09f02bd02860de80a08b3314cc346429b8b320a6a40fc1e7103d209600a840713091ea600a840711f11bd602786f48eb71d845ef442781c2109a379c75b04c1193603486f2881b140c3d4436f86de1032000c71100010fc638183f0806306cc01844cf99ea133c326481b93e627544fc8a6b137918f631e8bda8d6f1adc29390348a2314445998b3b09a22cb2047c1bb0382023a007ce2508ea003a406c10b0129202e08d81190045144628884df09a6314a079c0f309451e963d2904e8637074c18d429b8536538a403c0ff059517ae2f582448343068442347cb85ce39323e0cf7f21b2111486945d3a2ea31742e941b1868a08cc0d847b3a9a6065a3d2cf5f05ce3f0a21fd0cf1f0210fc86f46b7a822058c35b44d5989e3aa2143c28709a91e8e2298ad68267062c0994797801650d23cac2cf085d0dae8bd836a8ad715ac77a478f8b924ee2343c4af2a621a1a3b9c3a31d1518063338600886311cc3a884308b93208c2e440bf90da02fc061839a8ebb388c86d45c98b923954291907a830306240c04751936211f2338c9ff13aa4c144f9429da77a0b0c14e867084430cb411082448adf15bc4de44dd89ba0d3a26ac4d5147114462888c588e9727bc4f989ff1dbe27e238ec71d1f011d265c78b8709be2baa26aca5309aa291a3a1d47104411a9e19686a681070cb40414721a216007a38ece41019a3af238bc3cf18b9166e2cd86308d6f40d4a08852f096d17264118e550b92389c14f45d397c2081c5d2805107fd03062e980ee817b02f4060469f80124e9a2e9c1bf0ba5023e04785368d0f52dc26243fd85960b0c16680ff07fa5692335d34b17191266722866b08821262335c79522610d3e1a78b6c8c3f1b9430f465782c61312326cb3509aa2ca231bc3650ea1188616695a50585187e37586f10c21126621b912485a70b4c2944209841206fc34d8209040e05940df801100261262074c0e9168a448c1d391388bc72c6404b8a388b1b138457340d383aa034a29cc3fb00590cf6044833c8513002ca474241a9c6031210fc0f70511026e3e885e880df01ac120809b225a1c3432586810bf605140e08685036a06ec5f28407002a087c3e085530c1e14a403784010a71087e386864b0d0217ec3428407002a1d4c31384a8813716341208407002a026c2b887210c8e1c9a04dc2490b1a029c120870d06da07645ca81b72326009404d840707c217940d49197033210043a1821f02160c7456e458d8492090438680a7080e17a42b885c5243a0db40ec8b95058a087c5678061256e1a1c24b409b81361a022bac6bd035115c620380150b82170c334456f93fe27e4ace89d48adb01ac2b6456b9dfe0ea470e4241848215ac01284af17ca04122b6cf851ec609c475a456b80d62e522afc4870abe05f2176c1b70e8e065a04ec5750139060608c818105da008a2a6c1cd13990c6e0ea81cf1375041618d81048a231364625426b89be09aa25dc6210c5214a2242c06b1cd111b60df864c862b395418a42cf81fe0b3a202c40507fd115e238858c878f0e7c43694328773028c2a6431597ca0e649a3856f06290a062e88280864f101ca14871c863f395c1d390288503030c153421f80d629ec4de8a5b150243bc53942039d0a393413c8e1c834349c44f441318b4a2b62082c10514fe0c7c53741058652211204dc6470bc500960988203020a01ac0d084cd0a261a7c04d84070d6e29fc53d89bd0e064ddc401872f077212ec1ae8a5b012e2bbc0d18024813704c42898203020a19ac2898131040604140d0864f013612ec1ae84f10cad080e1018105820a04c609886828407144c0d081eb0ad61a7c7aa821f101e) (ReplayFast.packedGroup 6 0x155c2328cb48943548c1f4449988ca5212244c06b20cd11fe020846725d511b62a98dc92b0a17f4155445f807245f2225c06b2141062611f803a806301240038031031207120c7c18f0a720f221b9d1a706e5112633d82268863076c2ca932b142d10ae31587d4885318743a9428185023172210c52d0a4a4ba429d440d8b7e5562202c03b17290fc63d78380875f090c01d43a18ab2044c3c3911f1a4d0dae18a878485eb3d3414d80ee859f084401d80a6850f19ec993402d83821012002c5270aa615542d8802d02460e8400283dd079e10242e88c5d050e11f43a88473059e49cc21884931046096414842cf9046381c28c4287800a0f3c09185b10aaa0e842048c5d018616d41ee802d0aa6149c29182871cf60d7ca808852850f1264143842b0d42208a143c0c30b420a1c16782f5065a0c0403981ed09110b3e1b382ce850f048421740058b6a155409183a1005a0f842d885530a460f741b5832d075e11f403582ff21a63bec0028287012e133a1d7c07f23fe14fa1b5c07306d50e86016812307c216c42a985a107ba16d41e78683074201ac54243a186be49c428883a1075e279c59b8b3b109e2cca1d7c09714a22964a1d8a4a87433c4479d82e31da90e360e6809723f908a6191822886df00340974123805a154c0ed8123069e036c1c5819980d6085a091c1230e1e154c3cc80c901de19249b9803b0aaa148c26c810e8247149c2a98555005a076c091832d0331048e19a80b301b60e2c3ca402d87c2048c0eb85550a56148c1b78403005a0dee03587ec86df51c4164c6950075048e2d885550aa6149c1f083dd079e048c1b781d906ae13fc20482c90376058c21791ff06a2013c218926d07fd0b260e282c886df06f40db8049059347fc0cb41238b620f741f082c908120f3c62e80c30bfe4bfc1ab81d90aaa154c2e485190eaa002400c819701ce183409142c98b621554164836b0d4e043a1b5d4f11cd10b261a785530a56149c1f083dd03b21e5c8d382c903060d96a69842e86a300e4a26434f849600921a5c7ad0701077637f81dd034e4a02118c05f04610c9619985de863f00ec01241ad815e44540d68728862f019c01d42c78076404214bc2970e0a51f214bcb850e022e1a110c4532745020e0708221010619d4387803b001a076c2039011052e06f40e080b9058e1294079812103ea0fcc1ae850c858f076c254836b08ce01ac567429780763a4a041c03b0442003425784b1066a1e8c09d829720222f8433381e901061aba14bc0d9006202a2110c0e103320f648b6419980761212041c03b001a076c08c863901c20392006c08303b61c3c006803d007251c43e7917b2022001c110876d03322f02110c083052e048401c803d065e003480880390082002411082610841088601c80410a6a41b4110859f0841088601c803d08ae218c18f4083801a00f40418bc0828f114c09040838106003401e81db007251c43e7917b202201040048007028e4fa4035883f066a0e845674083807200f4a3881db2022001c9b9832d01060b1c1ba8220858f404438586bd0bd5003601c8407001a4dcc04181938d8e0aaa006c2c7080e010414b8039007a51c40ed87cf22f603940908335001a38940fa8192801b00e401e901128e2076c3e7917b001a002c203870b06b21afc1a8846d062d0b1e0048407008200e401e901126520a5c387812108523b04a3881db0f9e0dac08f4297807200f4a3881db0f9e45ec072901100820024203835d052e389499481f5023d0b169b9862f01050a5e01c803d03b60d5c1a18bc084af0b2c166801908bd08c6192934283930dec938835e82231e0c2cd40e989ba0d3a058c0730049005e20389f9002e27f43868015039227d42cc85e90b821a2c4f9840113e248744f580b10b7236ec4de948701d227fc41d86ff28020e244de948713f227fc02288010fc227cc41d847f058a2cfc22440e9802a1e341ae83590d9a097c09085d907be15b200bd121080e27e44de94d10ffa1f34400882d0e76521c01d811113e61c0c32c81c913ea4e2c43085b90b8a171c4f889eb17d60d9405892cd071208c41f8838d13da04ec6fa834b0f46005c4e5862d13fe077c4fb80e909a210341d7865b06de44ca118c3890e0627d42509221267204a44f682570c7a27da088c40713f21c0c0e489f5137a533c400873b0fc220b416384bb0c2a35fc14b8111046227b48cf840b0752112a25dc4071e290b1e21993b484af1c0c2878801105a27b4163933f074e095a23fc74b06ae15ba0e4c407039212ec4ff41c988fe1aa40e4912088ff101c38685e90b8a27c490e89eb08fe348c4f6447f865e11fa0e4c40713fe27f431d81c9106611fc18c94d68393101c4fe85c513e216e43f581c88977101c4de835d224211fc18c812d080e27542e085c3002a27e43a789f30976523223fc47f080e00ec4de94870efe15c425780248eff101c4fc85c713d617144f889ff0dfe30423a1c43527bd0b0e0778305058518062e886010cdf0d643a0460188021f7a117d09d1cee08bc7f4453384da39b2277c0550cdd0d0e3e780e5016e051a181c48f095d08e698885d10efd03fe5f0860081674dcc041c845016603fc20183d9048a3954809824503ca02d404141938f46043a05ac7cf28e2075c0c9943e810701fc1229471080e076c80880830686))))) (q (q (q (ReplayFast.packedGroup 6 0xf847048ccf1f8e1f6c3d6827f0e8618ec6f790551bfd0a7e03a83cf1c2506566e580751c260f6414f8db480eb34b403a819504e736d41d48e10832b06541ed8cce832b09cc6ba4075993201d413c8cce80eb00dc06f85070a06140413783d11ab2377c03a83db032206542c381711b6a38241d9863b20810a7e1d18e1082870184346872d028501e603c807b091103ee0358a8901f60d7457a810b003a281c1ac8b9f02a201841c640fb81f61c3c14f831917720b048f88af517722ed45d9801d252e281a160c29f05f60b0457a42fb863208ea160cbb3151200742b38a06853f2ecc00e8a07151203ec03081dd17720a347538bb5064a01cc73f801d01f62ecc5038a8900c207745dc828d1d4e2ed41928073299e1b3c0e893e5053e2e4c09592d90e6e1cf43c8872f05f644545d385c503f20b045cf429f865e39e2146c06103a22004401873b0e5e4c1a0b6c5af0b52194207dcbb715120074503806103a205b45d38bb3096203ec3818517267e2d044008b930fce4d645d785df244105b62008bb5176e2ecc00e8a0703aa2a24258806107560e240b686e1175e48845c9416d803a281c2bd81d50652282a07dcbb71766007450383ef07120c845c9858100c607543818a8909620cac8ce9221175d0266334819c803b0a7c0b681db012a143c04c89950e160d741ac832d15ea2e7c07d8b9300d6007204cc50f053e101c0b68bb5051a2edc3808095065218bc5dc86130b9215ec88d9049065a0b6c04c8b928a1f0a7c0b68095051a2edc194810702420d74317850f00b654145d9429f82da2d04167808302da2d0432c828d059e0cd41808bb7080e2ed42be806b0ee10a360b6937316821c3c0ed828d00d607ac8d48357172603ec5cf82c11fd10a369b9816d012a2bd40858121168201ac2d3416d83b602540b680b7051a0a7c0ed80b726e600ec072870f10be46a4757828d014a0f7c1e880fd0b221d3c34b85cf0b951d3e05b803b01ca217c1468817037e01542e592690bfa0d1c750835e8b97172c03581231f0254ac010459183b64dcc01d80b7235203941e883db07be0294286806b0b22553450a83590e9749c40104591807610868ba8ace858b015440b428d851a00e401e80e4853f05b43a584210c5e02dc16280df096216440c4874f053d1646399808b0b221572162c62f080e0664162885d0962215a210c06b132a0d6438580b703b61d4407280fd07be10842588d6916491d4605b818909620a7caa6874f811645b23a5c06b09623dfa37ec06b0b4a2c12378c34105851b967fa90d704f23bea21fc43f0dca3df421b85c885df52fc121415585de05542e482db0895055616e81548ddb0cf47a646e5887e10e422290d0899f490c20c8ba88043133c9ab8021185e137c61442c7814a0b1a31dc4430c751abe23292ba8d4f469c56746539ad2194a34ec03b159d1a560e089e48d1b0744959467f877a317217ad13f04c502ee388919301760bd232dd23b0d650a960fb82a501891966108803b139118f630793948c7711042e44639894a4302316c3a72185188604a811514b518569cf852724ed17ae1e583fe8aab121c253454d890e4f2a2a1c67b0a9114ae2038a7c8a2b005c4fd44dd8c06169437e91c481f7101c16582330c4203ec8bd4459807638ca218c443010d10ae0f3842a8503030c140411789b6045a1f3c6f109b900b6378802c85d3073c2a6408b880e022a150c6a70495060601e818082931c9c5e041378aa60f9a091c78d1d41045e0e992c08117048c3ef811701161afc362803b00ce100c1ec81e306f5048e0458122822f165428a81db01fb0f840724099a31e2fc2045c06b022e03f40c4808b01c602dc15080990716085a07ec11701c600ec03383d901fa022c05b80990d2e2afc37886ed0b6a0f742f581490a3214aca708019026e094a130c40304b3395456741cb891a02fa08bc84b011503f604587df0aaa03f41ee84030eba02dc30d8c0681fb022c05b83e1080603f430d901081fb13343ef8555011602dc04c81e703960964567803b01c605a4298814901ce03f408b847b27c9072e150835e8293038c05b81e704b205a4298869d04d203f408b8cc481170a842ca824d0b420ba43ef8e2504c24af43f285550022022c1ee927108060e742a183190862016ca6a80e304d204a40358c070282298ca9a814916222cd422c8af70c061ddc96541498396052439e881d0bba15ec9b885108a871654130801105d238943f287df0aaa0f7495e92710116006423a82a1013244fc2188269075e083c09d876f09510e8630f86d5095d0a861ae80990b2a18543ef82b908ea150c2aa83dd016e0294a1f80b7014a0a840f081d702e2031c0f381c700ee0964316843309fe01ac1d0462d83c2502a30ac3572579183625887ec8bd702dc346434d8b6a0d322efc32d062917260358f868b8701ac285c55110a20e8c28542298a2208a453141418282310a2dfca23186115e603585791dfa09e486e438788ce0482079c5bf08ce0e1c29193e5095200e453380f28b7f1e5ca0f459b93c201341d745718e1a19fc3238645271616c440f408981120bd22b7c65f243115b69b88b6c823b2ee461a8c3911b628fa07ac0f5023914e612380248a57165419e82628a1f02cc125450d82164fea129c253067913763728305099513660f88be48977) (ReplayFast.packedGroup 6 0x1174234822d233e00341fa86390936127437581bb098e2f8c017cc4b152a2b1a006c3cd004e1174234822d233e141c281850117a630544b7938307aa2fd40c5861f005e009c2348195045a141c280896f0a0630542049497001a03d445c4195832a08b683c907e832b14042838401004e11741e68503182a4e0c5fa83d508d2467c5e98407002a0f3c0c5861f1b76133a0c5c0270a0e140431386291832292460d40e1879a03840c5802700660dfca2c85fb22ce07a4975800700720654325822d0c661a6c38386ab0b2e2f241e786e8845b009c2a98e0d075232520cad32710b6154c25f86e883170f340c580e1804e51648b385030a0a140422e80e08317009c1e6945922ce140c282850103164e0c83b83f50f0a30f20c5c02700660a7c07b81e91a8a18141e2818b036e071c138945318e20ea46aa418b8242009c30291670bf640d409d81258316039a070c469233e4e0c61e407588ba17e44154035874600ce14f8321004e4bb41eb83cb07b200cc01a939d274a10cc03a85030a02375c6748fbf1b9d01d67e387c70e3601ac66b82730822379201ac02725da00d401bc2fb19f100d61eb8035006e09e469082731a2900de70282731bb500d60138557086645fc00580351a4209e470240358866009c21c803500ea17e440880e1090e00dc1d382792145038613c8dfa80eb09e46f5403784f2371a01ac02718d6347468c83a70bf220442438d108067383413c8d24805f1b8c26740298f761f147e54027846e009c014802f07ae330a017c237005200cc64e802f1996009c03a84451f420f2c65c4033805208dc0198cbd005e332c013807507ae1f646614033846e00a465082370052009c22d8041005e332c03a85030a020f2c1eb8cb919863f2c35887c70ff20b742738cad02e234c2014c3db004f08dc03a832b004e10cc0148cb11b5a1114a4f8ce08053009c219832b046e01d42208195293e330a013c32b006a00cc01483ab004e00dc01783d101c238141c98dd681c301d42a783810f5a1f6c017839f1bb60eec69b8d56806f0cac01a8033005200bc03a803701c20e943eb840f045a3f4a070c035006600a403a854f069500de017807519e60e7c67c4035865608dc0178075196236c401b8dac80670cac11b802f00ea00cc6588db11b5a00d401bcfa107a2368201ac03318fe0cac6d682371962009c03a8445086e36a467080351b4900ce013832b00ea03840198441087606548298c911bca00d68ff803108bd00ce070832b005e00cc7028d21006a0e4c1da403381c200bc03a812500660e7c64a802f00ea00cc1cf80271c1a00dc03a8033073e00bc1d192c51b8d049601380e1024a00bc03a8d2919a631ac7e691ff279a1fd40278cff0f6e0b046884125805e01d401a839f19f2049464a40e180ea0cac11b8cc308820eac01a8ca0804f0cac01380e1073208d41d98237005e332c66380750fb20e8c63143b381be01ac63a4235846e330c06f8c9081c3009c1958237046a32c40708ce0846b08dc03a823507660fbc220843b032a330c6f2803d04410fbe014807507560e4c1cf83b587a2375a1cfc54f073d0ece014807520a60eac1c983d11ba508d6017806b1ae1009e03a82e50766016c203832b005e009c6d88d8b0166357c6d785010bae08d45c24027804e01d408381950a9e00bc28183810f5a1f5c1d28415045a0ea4706422d80ea153c1c087b10ff20e4c7e68de51bae370c1168df28767041c195802f00ea0e640ca80330756037c64a839307a232121d5c0750a9e08dc0178ccb19860e7e1f88fcc873308dc65880df18fd0e4ea218fca865708dc017807507be0f346658cb119723f2c3ed87ad2342327411b9523197d0c9628385010b1a1064607432180d6357a160c5070a0a0e4a11bc2c1046d0bee13c8cd2858309e40358d0484e701ec28385031f4e0c9211bc02f1a5200bc81e422d890e0fd42c6407787463832017c3d9046e01d4017827307c232c403b8ce107ba36b47e387c70e3608b46d28437081d08b622980f9033a36746d783a7045909fe6d783a718fd06762299277090e09fc29785350a4e14f41cc83f9033a129a11bc273005e0f3c03a854f058208dc219843b08820f740ca8de501f20bec6e19277090e14bc29e839f0d6e20f217dc3a528163242160c3e1053f01ac6544273805e0f641f0807507ba36a42a79053046e32fa017c07707b20f3c1f0807519723684674802f07ba375a017c5030a0209ec22087ad0f621f5c3fc840f09ca373c0b882731b720e94642845f005d09ce139844104f61eb43eb840f1b9e1aa46e9827fa4ee121c29785f308e901de1ec83cf07c201d4281850100ee09fc6d08447053d09fe03a83e1079e0f6403b82fb0a8e09fc19082fb0a8e01dc13f82c0864b140c2808fb080ef141c2818cb1197246843d687db07760ed41d98ca700ee1614131834105be32b217dccc7064a140c28082fb1b420a7e1ee91a11bae0a7c3d84325888e0c8622283dd1b590bee160854f046d0b06281850107ba3f1c8268dac853f05d4812427f888e08da139c5030a0209ec22087f6846f3f1c8d58d26805f153c01783810f5a1f6c7e38dd2845b502c63f422b845631ac11b8d24845708b41158c92832b11042238cf280eb01d4709819519320f64139419580ea384c1ec8db5032a34b414f8ddf07ba)) (q (ReplayFast.packedGroup 6 0x5342fd8114829b17ec2ab86c303d21d4a08ac55703d2173420440f986b203e2086c1bf041503e61ae85fb05120b4207bc5cd077e03c207ac407002a183a070c243029a092a058d09f1ff60b6c7c24077895e195401f400d801a18da02dc00d230500fe36186bd01dd00f61d78538807336ec873403787ea2b3a01ac01f0602085a019c06b0ab500c625780b0805f0f843868623080e005421440298e1a19cc154867b0aa6101c00a861d0c1e1942013c185031d0036014800d004e00bc1ed8d9c805f00a401380371b89009e0188033006a00e4019802f0062016c013850701c200fc03b8e031b3237a411582e1086a33dc234803d1bb20fd42ed824716c100f60068d9905c233dc01e837d25d6361a03bc037006500fe019803f006100e60198031007200fe1d48d24807300cc017803100720ea46cc4039806600c40138039006a11442a6403981f2040c17082d519b500ce019803f1a1a00bc6c582e119c200e407b82d51af500e60138033007e33842348038805f00bc0198321007f00fc006402f806200d4013867b01c2474c01b8e0319ee00bc07a8de8805f3494017871b0f621d0a01bc3a90063009c2818501006e00c403b8c8d18d603848e98c9118ce110c9ef87ad0f621f5c3fc802f09c63224354845127b103d6228855480ef00a403b806b1ac500c6014800d006231ec9d78d8e806300c46358c8d001a009c17082d518ce31dc01e84691a7100c600680311a3a037c170837319dd00c6014800d004e01dc07a8ce508d24f24018883c81eb00a403b82e11a2101de9d7800c806f00a40068027006600dc9d093af1b3900de019800d004e12ec63f4035875237da019c00d07b636a2014c00d00520f8408680768053003401a80df022a04340198da1005203d2019c00d006a037c08a83a31bb23f2c3e18715006e0b040194035806a043413f407780ee36c208ac3d1001904361ed800c807f00fc357802681eb0b0469a800d1b5e0e9c5088c7e81c30f7c0064039801a31e400683db19c100de1d182c1006a003467b8d4301be4f3201ac3a50746324a019cd431e1234941708d98805f10f4208400d8a061404006802f1652141c60a829f0806025c523400d8066009c30486d90a0e06940cf81af0da6140401c84cd079a13ac27880e1211a00346078c3517f6100c2008a3918621ad4421883910821cc43ce881d067e093441180fb0b7e4e341d480d4801b00e41ee800d053e00dc08a803909e213ac1ee802f0a0e1414280803481c300e427884eb07ba00bc28385050a02038401acb2316222c6459a80350802169459840e1807213ac017829f0a02038419284030bc5038601c83dd001a0a7c08a8036807300e4203802f053e141c28084011622025c519403980660dfc013803924e60ef420183e9002a154c03884b72636130c0de85190bf217341ff807501c210642498e490e1e099a070c6d9034a14142808c011482310414091c7177501d62a986c10b5a0b4a01cc06b005e0a7c283850116222ac407083cf078a00e41388075064a1a846a540e18a0e14040178b11156200cc1bf80270c121b640d286d307d201c436384c318361d5c192407580d600340868cd68073003414f8cf902ea3812017c00d00720f740178163216900be01380390d8e168401784010c121b7c36c85030da614046248c4d0d66210440e8602807300bc200803306fe140c2828501007213cc27d84f9187a31246268c2900ea03842d28e0d214a0e8c2438dc681c316946fd4075801a169467c4039805e100c200800d00660dfc28186d30a024d041f483f5077a08b46248a47007239ac9108c4b17c615ec8498ac68073140c0178501077a1004624822d07ea0fdc0069341053e009c30486df0dba1b4c01c815d00ea312c2bd8665106220740f940758c9219dc2528293094500e600690b4806b0034019837f004e33e485284251bf6153403b8dc6805f00bc28185010a0e30540b1800d079a42d2017c5030a02141c60a81630b1a00cc1bf8027071e13cc26283e90832228a006c02f00720034019837f004e00d409084f300ea0fa201cc00d005e00d4019837f004e00e49f684c307d217dc9ed4039805e1b7c36c85070a02133427884f300722c4459a840109ba2cc201cc02f09e21334083829f004e182436c8507034a067c369850102f21d3442186b51836100c04b8a52806b00bc006802708de117423484c3098a1bac0dd92430b1a10040388456805f140c2808ac70a0e3054083819f035606bc2018a4700d6050a006c00d079a041c01385070a061404116802f182a03845e98035156203d432493bf02420e7495b81630cbe049c38380f9052500d6280802f0a0e03845e98503182a0f1411680270072474c558831d1b1e00d46cc40398a0e14040198ab10a0e14044b7810701ea19246df8789074a00e464640f58a02141c60c80270c12067c3698a9481c308b407080270e2603d48e9922081eb08b401780e109ad00be11680270a0614041fa802f077a35143c28be2805f009c01783bd1a8900be1fa83cd045a041c01783bd07ea08b400680270dbe140c0cf81af0da614044cb840308020f048e98a4718920aec5be93e5094606ec0da8135038e092a017c0270c12140c0cf86d30a02126c860849d0dd606ec263802e801b0f3408380270c12140c0cf86d30a02) (q (ReplayFast.packedGroup 6 0xcca43806113f201ac3de40fd866a0d9c1b48033137a29fc53680fd14f601ac66440fd8e020c6436d86d70b7619b4539882910464c4411c879d049a0d2407e92d114e1058601981f7040a05844de915f14f5058601981f700c227f4102828500d6058430989ff06b20d744f789d5049e042c8358f83227e09720b0c9fd06320582102c22514f907de019837705620abc03289ce83db073c26f85a50dfa1b5c3b441db8066525a0e2c4cb255d06ee04282bc837301ac547419f8aae0a1a0c9c3a9213905767f68e4d07523fe207ec30707a503963b98e8e81bb3ed48aa82e720710366383815901dd03169b9803a817b0ccc01d40b7802a07b420440b38022001c06e8317298e0712051c0331d5d02861469376810714dc01180bd072e15a41ff40799c7e3e7c1d48fb680bb2d6430c8b4e8067020c0198079010a036402e8335014250345f48204814300cc03c80d903b6020c02e833503ce0d1c35280e68107076c02e803b006601e406c806b065e1c3c041836304ea02840dd83b90ce619ec1d88af081430d8c04582a501ce07dc062819f068e1f0439191e707ca0f7c1ed80b680f3017401d803300d6076c3e7947120220d0c1b486ed03ee09048bd83f306820d6404180790e462bc203cc7f1003d01760ae80fd00f2091401981db065a02840728085155202cc1998369047a1df455b81db0372039404281e728fe028c29b86f300ba031412d842682bb03f403c824500d64bfc57840fd83b601ac0198079065a091405080b301ca12ec1308244818f39341d38fee80f30ccc19680330116079c03581db031201a406d80df054a201c03c916d095e12c429b808d10c6007a03cc40301be022c8b684af2742473c2458508806700cc03c84970ec62f041ed83a9066d01e601981db01fa03641ec855102ba01ac1d48850806b00d43d2403380d6076c20380c700760624196833328ee0da406d80df08062f0426a819307b20f741e780330aa21e1c089801f213601e413d836f04261ed2101c2ef00e507ce0a0857b0a210456027811483db02f42f541e9817e538c1e341838cfe1022092c1830249075e77d93a11e06044c764847f05ce3ad20e3c2791fe106f632080ee835f075c3fd407580e21b0411e8074830f01ac73c416d8e1a171c90e816d080e0054386921d030e16ac2b04187835e1c3490e8407002a16c43b385ab030d06be20380150e1a487429683d90ac20994242416d8b56101c00a816d0e1a16c415a8186835b06f417641ab80d63dd20d2c34102a905b60b6869280ab015432c416582e60a42097c12f003d02de142847d07d200741e4942880ab084401d80a7042201ac387836700aa0d5c0b281a5037a06b405b801e834b0844387836702ca01541ab9175058a02dc0358211007608bc00f83310f320b741c383ec82cb0d1411982c4816f08448ba803b00d606aa02ac36700d61c3c14e8055003e084401d844880ab0844387806b06ce02dc1ae917503ca060c162805509de059410691cd034a19ec32f93390e8e0a3a0d2c21106ce1c3c03580b7030600ec14e822f02ca064480881a5003502de14e81e506be08240d7801f00fe06b440b916f016e1afc3dc8bc0835f19cc01f861d0c4618aa0d6c07f227e205c7a6882e835719ec57840bb817621320d2c06500c627020cfc81710be081a013d4ed004d065602286ff0cb5063e9e682428317090c9e6824a82f304b40e88061035905d62f881f10b4502662da85ad013105760358e4d015238740458532816b029405a409b891612a202bc50d0c4100be02b806b07b600bc5674057880e09942cd40538d0218fc3258616805f10040c580130022101c00a802f18f2060403f402f82f200bc33d83db07be10040c5805300ae101c2f083191caa0f84386809b090e129413e83c90bd227241228d6516e62db453a959d15c1026e20083e10e1a026a017c175080200bc0c5805702ba197c01383db07be10040ae8e55005e101c2f081ed048a03a43c5415d8e1a057420383e1002a189c3a9418b87c21c340c2d2b70bd105e62008e5507b6101c2f0806e82eb1004276415d847a17e42e2849e829b1244131411580920ffa088c0191a75040e12884b081ef0f7c39240c18fae11aa05cc745057d02a6035820280ef021498f403d849a1684137841680331af436386c300ee00f4311814d043a3cac2fd834128a60064215403d829a02a401f830d060a01dc01e40a9815201dc36186c70d7a17ec0f480b9022a03042e6822306f50306363811501f201dc2fd94d30d9218a42168127018217ec1688019106a0fa2060c341155502e605485fb0d8e02e4314835905a200642158562817303dc36184070bf6044405c80c081ef17ec05b80c183b60d6427f40a980ee467c2fd8103294501de03b814d0bf6534c0f480c10d4a02a2060c0770d8603042ab8465050e525a060c077080e053436486c30d8e1af42fd840307d203dc311864b043a19ec53495b10b2e03045f240f78d8605342fd81e9095e12c432a8df50c5200fc2cb8bc880ef1b1c03b86290c4612c203bc11501f21b241f486c30d7a17ec0f4814d01ee01dc0ae821c80ef07a42fd86bd0d861b2407c811507d2053407b807702bb183c204407780ee05361ac93a8822b17ec1ac82d100161abc2fd8359059a045401f86c30d7a0b0c186803c822b) (ReplayFast.packedGroup 6 0x2d405d80ef007601ac99482190d3e0a0c33c409d813e1ab404e80bf0b060e6a064c67504ed02d601d809e815f0ba418d82f880cb04842ec81aa80af015c0328063138d015e4f9806114e900860108057066602ae01d864e80af0084019805d0b661c441ec83dd07c2179409e805703b20d5c03580ab026639a2055c19723da10ba02bc06b00ba16cc0108033079e0f741ec85b10156015c3af40aba1a61d2c1af405d87b20174363802100ba00cc1ae806b06b21024385836701560cb4057931107fa0914989842e815f08fc73440ab8076089c065405d87ba02ac010805d07c211b423a81d906ca065a055c05d032200143ef82fe80bb0084236802100660f641ee83e1000a10243ef882300d600cc3c9805d08fa436408e8efb0c26147202ec03300af4c4c734402180421b1c4ca831f049604cc0cc402180420174200831f0496008402e80052b0a16dc2c9811508061f7c4f082fe80430c7c7128523079e0f6410081b30496101c11d83dd00ae072401040798652144a02ec31f07b201ac125946f0fd9015e02b85530d05015e9b881b71d5e0054387824b00ae164c2c785ab055228a40f7402182661d7c17b802101b9015e387820c805303941d283a921e9005e00b804500ad005e01e80450076005c014802f00ba0f747b58ebb04e23ee202ec0e9080e1c7440d4029808a00f4254832f080e01cc33d85c900ba03a418c802f00520f5c27e83cd03be121c846816f25e22b9c3f98b8880531c743384017815600a40b68571002e4af42f283490bf9005e017803b01561c342cc85e9002e03240bb8057024203a438e83d700f100a61bc85710c4619cc2ce802901ea233c0fc825e815719d405581c306b2035c12f40ab8cea0cbc05584a506ce094c0b285c7052102ae03580e90242015c2038073015603dc7c040ab8cf20f8c7c04045807a07640358357008a02ac95e85951e1646a401d83d9084102ae02283e100d600ec1ec809f82f215ac0ae826d0be9011601e87a9008a00bc5e0404586ae076438691a90b32053429285350ea500f65c28a7d008a00f45b781170ffe46c405a89fb17ee027c5ae835715d1027e270809709e901160bd8b8c807b00f40d18044807b00f4022c06b02f62e3405a89fb170a075404f80d50e5e200c022409f816a081201ec17b016a27ec5c28b8d01a62ba427c81a7015a02bc5a48b650ba200f42688b7f24e60ef48fa818316ba195c3448389081610645bb92ff09021e9c0fb403d816a27ec0578b65015a2d242e880ab02f62e145c680d315d213e437f81d5245a1ff43ce81d9007a2dfc0b19273077a47d4073818316ba195c344849525fe07da01ecb8502f62e3437f80b513f6075491687ff102a1ff43f7879d015e2d940568b4901a62ba427c87a90d1e4d1493c84bd0d6a0eb4205860918ba027c1ab8b5d007a4a2204fc4f9013e0f6c0c0847a81a7137c069417b86ba0d645ae8ae902a202d44fd912f040a05ea05acb85016a2ba40a58b8d0a56076c387842301f902d60a58b8d0a561ea41ab8b5d00762e145fb80b516dd084682c817e80ff049403f41378aa604dc2db4161895e144a0aac1a7247104a60aa812905c60582098c13115a9083636a86848413275456d8ae315ba103456f41e383464dea05cc0150171051e0a38033227e4c240f14147895e01fc01991ff066a0e1c89f83cf028e0834108820928d2123412282910f1d0846035803323fe0e74567420d80d638940a4c40104b209120a3d197028e00cc1f0801506b24c5c2da85ad05ea49341d086070291082662e853e83c712bc03f803323fe01ac0a39227070e44fc1f4803708121c446dd912103c62eac41a41538e16054a0fbc0ab0346212415341cf889e18520bdc06b071905e6035885082ef079c0bd4133a3fe04cc03f416185b20b947a441298b92112c16b815482132a044ff8b6902f22dea07ecb8701fa04a43a48b8f15d605845c5840713fa034e069910d034604243ff416182522e3c07e81ed15d504a60a580fd15d627f404b806b02520a5c93f8a7e829700cc4ca4129880e27f407e8aeb012e01ac2008b6725c21cac8d881cf06b22d7c0a8821102ed03f607e8b8b029608ea07ec0fd02c22d2c16389fd0e0a01ac53f8129012249fa094ca7f02c22d2c16389fd0e0a076447e884f099a136c268835716e22e040d6816301ce065c9508129020e1d6c8f88319288d0586601835716bd052e53f8407056e0c644fe806b029629fc20389fd15d6025c15b901a82972e1c0ee80fd86ba2e3a067c09724fd032e019831901fa19f40658b8b13f607dc106835d00d619ac37d80a11709032e109820d041203f4065867d00660c6410e89fd056e052c0b087390e7a46c439780cf0e9108762bd80fc842703f433e8367006601cc1ab835d0cd616942bd806b06ba0adc74282ab08ea0f741f0801b28ae1eca106c20d01f9084653f810b15d5082601982090422215a106d12f0196042c1064211840a08342bd82b6841b15ec53f4209806601cc0358e7e83ef00cc18c80fd0af627ec1028a1f0e721cf439d91b10e5e2004067866b22e22e12067c35d019e032a0b0c03300e601ac71995231d0103f601d80fd00d63a0a07ec0fd00d60dda07ec1f7006608140b080fc83ef00cc15b8033040a1c0418c81f70db619b4419880529a21dd20fbc033040a)))) (q (q (ReplayFast.packedGroup 6 0x7403480df080e076c39986f9007e008c56a8bcd183a3154a6781d30ffa30448da87cd188a06e49668c09075a05a404782688047076c37186f9007600cc4ca93fd080600740338069080e01441ec83dd079e00847128023013a2154a3781f3180d014606f801d178100fe0ed86e30df2265400e803f01be2a14028857b0c16008e855803b27fa100c00e806700d2037c2d083dd079e177486d809d10aa208453188050046533c1144051807e2a14201801d01be101c76687dd00470c5425784b106d6113c285401d80d600cc011808b03ce00ec06f80db01c600740808531067a1b94227809a803b0ebc01183d70806022c01f803b00ce01a406f805100b245fc254852306d6083c142801d01e610fa02cc3cb10c6085a028c08b01be1b92011c06b0116014401190d704f23fd2011c0e301b6037c01d806900ce00fc011805908c600cc10b405980764dcc258405181c6036c06f803b00d2100c04580510c361bd48b6405181be01ac22640238806022c0f383e900460234a1784c10d4100fe032805f0312079402c814b00a200fc01d806700d2037c06d80e3292e1b8c011c40307d20234a178023020215da032c05101be2f0202fc033075d01660a580c50c5e11841ad8051818a052c2a983cf007600049fe808b007e019c03480df01b6038c31783750fe24c641ee85f9080602741ce838b0ebe12bc04786e6807f00cc2ab803b00d2037c03383d701c64bb49fe87fb274a0f2c0b393a107b2101c0628d3b0fc6050423c403580a201fa00dc6b9007d003600d809500b202bc0048035001a017c58a812d1d4e200439d823115c23a9c3fe91b50e0a025403292f915fd017e02c8095006a0484085805e80cb53842d180fb03e216f415985f080bf01ac2548f7e801b048404a80091632042c00681ab0fd20c745b68bd729c203ec2df85bd02ea2c6404a810b0ef61cec611812d220500d602c8121003602540578009006a2c64085800d03561fa418e8b6d17ae2f94a7081f101f616fc0309162801b042c199800d16d900d602c801b012a02bc004803500d61c1404a937725f202849698aff0fd203eca708ae0806b0024382809500d6033a00dc00900b228e44ef801b03da28fa00dc059024201ac00d85a318a207c400c80348037025450c831d00ca0ccc00d405983b201640ec805f0ada017c004835d08aa02540ec937103a22dcc03580570b4a028401682e528be1b5c0ca405f801201ac04a835d08aa01e402f857f0fd21e040f5876a80f330d43f480a080b341148d4801b80aa27ca006c06b0035002604f800d007a002451d806b157a1cd4090801b80be1162006c00d00f20ccc04f80c90035003605d8c39157a030c03c83331862027c58d80091476025c03581cd01f60034056819b0e521cbc8da88030286016409585f109b22f62064cabd29c20c745ec400d957a3094096809f1636002451d809700d6073407d800d02a20d645fe40c3957a027caa040bb9862027c58d800901a628ea03ccc31186e027c55e81210e6a0ca46bf80790355027e618806b157a0d7461c86ff001228eca67806103ba1ff4401802d05ae1e7439783570d1a078c5fe408383b241148d48055007901e61968bd880b31c1c0048a3b03aa209436885b9245a22a42668c2b0d3203bc06c86470c8a192409183c30fa100b60ea94cf02aa0c3a00dc1210e6a06aa004cabd00663abc61b84b100f10006041835707c200b402c83cf07ba020c1ae85ab07b210042f284070bce16c400d801500120ccc1968021027a12bc25883a10c22027c515880b0001027e72a820f0d0e473200dc009066600b4041806b0036171c2d5809f07b2101c1ab82630d5a3954353401b87ba0f8401680830b8e101c00a82a3035a006a04fc401005901660088009013e09140fe932900b20f6408f409f805a002411f804f080e00542d585b100420e84145833309621bbc2574083805a16cc004802d080e179c2f28333027a0f64041823f262600060048333005a17941ee8021096212bc000855f08f5020e004832d07b200b42f285e7066604f412283dd004210040a384b1095e395423d841d038901b68b2806c805b00cc00483dd07b2027c0168333065a008403584b102661c82016c033013e0f3c1ec83dd00120ccc016805d06660cb40358409002a12c425784b908f6051c0af811b0232020a016c03307ba102404f80bb00120cb40168e252652004429f40bb80120cb419983cf07b2030c62e80bf0042121c24784b108f604940a340b58d4205ac3b040a587523bd2016c02d013f1b1c236409d814a019c03482c901b606bc0f0864c805b16d42d983d900660054004832d06661b2c1ac805d095e12c4204834d0b9a106c23d924d0c0d006e2588020801300ec04e803300d6102400483cf0ba600b44118595002a174409b830107b20574175801b0ab20b740c9402d80d600241ec8be10d390026010836900760274019806b08124c441f083cf07b202d40da81c1005a0aa4156809f2652097c0c6800906ae04ba05ac03b013a00cc035840926220f841ec80b50cea0aa404f8367048102d604e80ab8cb2032a04ec06b07b20274568869c813b00ec03585e50bce02ac06480ef07b20f8404e8335095e199c05d8219013d02761f0840107b216c403585e70bca00cc05580c90076005433d809d094a) (ReplayFast.packedGroup 6 0xcd4005802300520d7c41f854122d9004600580230e2204641ab805b0e822f02003c1190e1a1004003832f0052008403580230baa016c02380550b82011400b80f7019e043c42c80d30211001e3868119004200fc0298011009a00bc0108011004a00a438686af08ca001c2b7820a807f004401085d5042a0114010801100de009402680290016008c02e846508ce00fc049405d80220854014802100de0f5c026806b01d215ca026c08b0e1a10042908ad100de008c03f81170309012e0058f0d074e3c4a017c00b004612b2008c0210075002e010803b00d60f6c73483db0022008400581b307be0f4420081d900d601342648acf0eba395432c80668017012c0178021066a00bc25781190802002c1ef83db096201ac56780c3005e0044010848701fe11ec1ba942b06ae0c9a025c06b07b601bc5688ace8043008404b802107b60524010802f00c5008603280230096053c02e8e85004218b202ec06d00ca053c025805d00d20e9c13c8fee80db053c02580651c3a0e9c0108ef680d309e4726405d8042012e02e808b01de012c04f8069017a042a034c02322d90176035805d0802008c3cf82f302ae09e41b04003812a10e428d851f0005019604e802302321d8c0348363010a030c0088cb302e609741a080651f1901a6011934e80cb17f43f8401b8f9211aa00ac06900ca0d3c3398015003602ea032c06500d315d430e8623019203d405d4065817a03b400a86230c3a189440c80cb000a1b2405d83bf0229005630e862300460052031c02303f50176011912080b7008c2f4404d804636ea023c0230b3100fe023812880432b44122400f8166018c540400580d60014011803f001e154cac2807103520082007c001042e046c026802301760fec01f83cf07ba389400080050d0653b431f83d9033a130c12580a700b900160268005004600fc71283fb03e90016010803f07b201340008005048609541ee800f021a0c2c01182aa801f00041258005809a00fc01184751c4a000405d83d900b603e441180bf001e1d9404d813b000a00ec12a80a707ba02d4258847b00bb049403580670eb9016e000831f007e008c0268be107b23894000803b29da01ac03e810517290136035800107b22b3c0868068807f01ac000803f048601ec02680230176019438b85ad0b6a016c35f86c501c206fc06b80b90c020db40d9806d067612bc02e407b80ca0f64567407595e205fc56740658b5a16d4000803f04864bfc06e802301760fe4393405b807e000438382430b6a16b404c806501cd00fe000803f01c61b1c2a5403f804601ac2da80bb007e196404d80d507b21a741fc8e0b102500fe01180bb007a03f403583d907c20f3c1f580010d96008c02d869d215635b485b90db21923bfc1fc807b00ea438c13d87ad0fb60edc2c4858b007d046e000810d042d046601188ce822f001c357401385960b3400993ea822b4e741f4401d904602ea00ac0150c79002e00e800a8037005400d4111803a080a006c01d0019043e00e8208821b0074099410b803a0842084c01d0211040e00e81ba816f007405b4075802a01d203bc01d00ed026600a8098820300740c54031803a00c207dc01d06a1015e00e805681f300742ff40f7803a1452078c01d023903be00e93d481db00742cd40e7802a1efa072c0150a75038e00a815881bf00743cb40dd802a187a06dc01d0511036600e942881af005407840d5802a056a068c01d2625033e00a868a8197005436a40c9802a1732062c01d234d030e00e87b88177007420440b9802a14a2059c01d13a502be00e89fe8147007452c4015803a0052033c067170609ac5be407f804601fa03ecbe5028a12ba039c01d20b1013e0278039803a47fa00bc5d50052011409080168053008c4678011052a19bc5e0401187be008c01c807d080e01cc35e8023080e03e401480d700fa1c241ed806f021a185c003801127160c4a014c0a307b600a2051c07d0ef100a603e802f01ae100420380f9066a03fc0878e470052474c16d81de80fb008c03e8294805300a487690eb074e3a2203ec02f0802101c00a802300fa03b41ed860d1caa2ef4122400b8016004c14481350171027e011938a813b022c125409b879e174a013cacf004e39a204bc0b32345025603d80eb25ee4f42047c03b003a063a045c40700e600540118dbb2716022c38693f7080240749ca802f0d221664a3785c10eb212a40708713107e0cea045c40700e6090c0268203004636ec00a88cf040207ec3889121036a1004070879f0fda0bc437b875280ff4e2c34240798aae044202fc465033d008e010805f000200ec121840707ba0f8409983d9004616ac03c81ff0bda170a03cc5e70bca101c00a80010b6205f406886a3020501a65e5835505c20d8202fc06b07b2017a032c6bb037d017e5678023804600ec200800107b23954037402395a2008a019c3450d990076201806b0066028c032801d172a2b3c72a831500bd019603280690082088400e83db0f9e01941ec83cb00d2218c25493e50c6a148c2018fcf0d2a0e74a1f883c80d3019401989951d5e15240cc40678966305c13584d315d90196019801d069d017e124810480b715ec2bf80fc805b01840164059849603f2028cde727b900fe32e86610cc6016a011c0010485007601d937300d600ec01993fd0806)) (q (ReplayFast.packedGroup 6 0x4d3a014c55d00d6002c006802f007600dc0048033083e004c358857908c6085a00ec033083e0034000806b0652007401482e31d91002600080210012169461d832317ba538402240378066107c0178003086603ec0154033801a0004019855d004b519c000800d0c5e000400680130bde1c9403580030e7e1e1c0058bc108c211442bc87ab05c21eb47648ff30fb61f5c16b80eb18de003c9f780248067004c000800d0bde1c9403580030e7e1e1c005802d0c5e003c21984510f561eb43eb803185b63fcca968412802f000c03580168023000c008402f8152000c018873e805b2f04000883f06be095c0ec81b0802f00b40054015aa46004a008c06b0016004c00884a0801b000c035800b26a61cfc00683a9015100365e08013001a19ec33b91f1002a00ec1d7835f06820d2462881a905320382006c00100061c3c035800b001a02f420f91f1021a0d7c392883f05be003a006c06b0016004c567801b001a005c1fa88630045003e035800e805b0fa4008c5a122da00b42d0806b043602342cf810d245e00441f6401b8b421cfc017801b0866110440785a10af100c61d4934e805f006c2d0802b8e4a111c39f401b8b42107a007cfe904f23bc2001c06b0016003c8b683d70af200042a1841f0d62000c1e580250036119c02092eb00221e6c0908fe91fe605c421b8dec803701ac005800f079600942c3916d07ae15e40008543083e1c94015844f05ce3b2400d8ff28057003c392916d07ae15e42588499083e1114006402580d6071c77c400380e6003c03581891782002c0eb810d01de031413c8725008601247f7940d06e220fc7f483cb1fe2000c1eb8578800700ac035800b04f24d3c2a2858700060b7c7f993a5083d003e088806b005e01ac00592ed0aba02a4392813f0002092c167803d0b4a003a010cac10b4a002200cc70524fd004e002916c80030014000801300320f6c03581070066008401283d107be007c7f688091fee06848d08ff301821eb200cc001020e01ac0098217003e2f0441f82570e160d9c18280890361004e0358001020e0d7400c86c701621dc4009827904de0b6c82f8ef100ee040c73b83a90e3d004e035803724ba00c41e8801900d600040838771006e10cc38f80870f5a1f5c7f486c91fee3fc49f18ff308a200040838012806f0d7401880db0d9201ac7fb80191fd2000408387710d520f441ed8ff10e3e10c422187ad0f621f5c3fc93e31fe61e84259880d09d100c6000806b0d921b1c00a8bc100624ba415c80370c62155c1ac8652806f1b240838b271fee00647f486c30d5208f42fc8ff3024e10e402884b51fe2023441a40318d8e1b2401883e908ca45b2018cbc106b2479a000c35d000200dc0258030806f000403581ab006e3d1c16a80191ee500de0cc8001800200dc392803700d60004005835d1e8e09bc7b18077020619e201bc35d006e00fa025c35d232e00fe0128120805b0ef400b401d86ba0074051804f009900761ae801d009600fa00ec01d00c207441ae80170e0a3e3c84180a1005a068c05687fd0f3a014c5e883571046302c12682d70671014e38280a1009f0c6472d401d86ba007462c404d86ba01340ec904523520154057404d80960134382801c809b028400ec35d03b241148d480551711001e003801c8097001c041400d800e0032004c007001100f6003803c808f001c0984045800e03c201fc00718b500de01b8121006e474c23880d1090900de0c8800123a645b201ac007048a02aa019c2e7004100be08883d9001600bc01983db0b42004410b40338d062a140538058805f3fd47fc802f1fe6085c0e7808f018d00be1eb8ff71ffa10dc10b810108ce023c02b8e4c8053209c0514025806a00a400284f7004a1c1c197806b0066007a012c029005e13dc035801f002e00dc0128476806f001c1c1838509ee00146b284af006e04d418180b6806f12bc002920102fe0e5438580e4806b00a40cc4031863e03441254029805e119c27b80051aca0d64385821f005100be27b8005005e2b1423980c310c60d7489f800501a201ac01b8152805f00bc0358022805f114c012802980d61592012c359108d008e00f87190fa6085c1d483a30f960c443cf80df07ce0da40de4021842e0004871802121760bac1d18311275e107a010c21707b63c0c000800b04f23ff200bc0070175004600582790022107ca1c856a802318240059353015209e4089847f0149002e87080111d0a002c86b804f218603cc1d190b88023002c00890b925da43940208ffb21ae119c16e92eb213d00461d490e080174384008800b0955004686b8ffb00223e1417380b100be4392008d0ad1f0a0b847fd400b9f0a3fec17380b121ca17ec06f8097107e0b42003c02100760044003800b0046046400b806b17c2190c5784023804200ec0088007060e0c242008e5500d601d200bc119000e00840088be100d6008c01d8217002e01e43f640238016001c38984af002701ac241400b804200ec0088007066a04148ba81870016004c01080230baa0b3c41b80f7019a012a009c00700420cd408281610022004c08c8206802704e401a400b800e008419a81050022002c011801306820bf200bcacf000e42c2008c011000e002c0108023007600c418f806f17ca12c4082846508ce0bf409481a504ad004600880070042) (q (ReplayFast.packedGroup 3 0x51a488c83528013002c00184bb00d60024202400b86320b3c001809100d6002c0008009007a16940578a8100322e22004c003012e092a001c001001a003c2ae80250006005c00a80038022107c007855d00060034035800b00021c940158009004200ec09f80a88023003c03582170026118c00b400f805e000c006806b0016000400784330c5e006a007c01300d6002c0008bc100220a6c0db81c10dda007c00780030e7e1e1c00687ab0f5a1f5c00e841f0bde18bc39284510061007e1b486f0803b004402482df00721c92008c06b006600740168011003d00762ae8033083e0034035800b000200a400e80470cc6) (ReplayFast.packedGroup 2 0xa0004001806b0186001c01140018006025c0008485000f0f6c00140018006025c00580090cf600041ba8003097601ac0138acf01b253b4a3482a103960d9c0408291000d002e004867b00020dd43f88003097601ac01d833506d20d9c01a8027159e0e4406c835f03d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35856 : (runProg 6 (evenMask 217) (s35856,get4 s35856 0) p35856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h36 h44 h76 h82 h88 h90 h94 h96 h100 h102 h104 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s35856 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3760,(R Z7217 u82 82),(R u1 Z9 1)⟩,⟨Z951,Z4800,Z951,Z951⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5694 u112 112),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2955 113),(R Z6688 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4034 u112 112),(R Z7450 u116 116),(R u65 Z221 65)⟩,⟨(R (R u22 Z1101 22) u30 30),(R Z4936 u76 76),(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨(R Z2211 u44 44),Z5992,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3119 u116 116),(R Z6802 u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4250,(R Z7626 u44 44),(R u65 Z450 65)⟩,⟨Z1369,Z5122,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6172 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),(R Z6957 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z702,Z4656,Z702,Z702⟩,⟨(R Z1737 u38 38),Z5305,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u36 Z2667 36),Z6420,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3543,(R Z7091 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3831,(R Z7253 u82 82),(R u65 Z32 65)⟩,⟨Z979,Z4835,Z979,Z979⟩,⟨Z2116,Z5838,Z2116,Z2116⟩,⟨Z2997,Z6721,Z2997,Z2997⟩⟩,⟨⟨Z284,(R Z4094 u76 76),(R Z7500 u88 88),Z284⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4988 u76 76),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2240,(R Z6035 u82 82),Z2240,Z2240⟩,⟨(R u127 Z3164 127),Z6855,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4355 u112 112),Z7739,(R (R Z508 u76 76) u90 90)⟩,⟨Z1403,Z5178,Z1403,Z1403⟩,⟨(R u49 Z2524 49),(R Z6219 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,Z7000,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z731 15),Z4706,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1817,(R Z5450 u112 112),Z1817,Z1817⟩,⟨Z2753,Z6539,Z2753,Z2753⟩,⟨Z3593,Z7133,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R (R Z7287 u82 82) u116 116),(R u65 Z70 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4890 u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2153,(R Z5857 u112 112),Z2153,Z2153⟩,⟨(R u63 Z3036 63),Z6744,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4124,(R (R Z7536 u88 88) u116 116),(R u79 Z344 79)⟩,⟨(R u26 Z1236 26),(R Z5041 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2338,(R Z6084 u44 44),Z2338,Z2338⟩,⟨Z3214,Z6899,Z3214,Z3214⟩⟩,⟨⟨Z586,(R Z4456 u112 112),(R Z7789 u44 44),Z586⟩,⟨(R u94 Z1478 94),Z5215,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2540 113),Z6280,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3439,Z7036,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z751 79),(R Z4738 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1901 102),(R Z5499 u112 112),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2834 127),(R Z6584 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3661,Z7172,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3981,(R Z7399 u88 88),(R u36 Z159 36)⟩,⟨(R Z1072 u86 86),(R Z4914 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2174,(R Z5934 u44 44),Z2174,Z2174⟩,⟨Z3084,(R Z6765 u88 88),Z3084,Z3084⟩⟩,⟨⟨(R u104 Z394 104),Z4188,(R (R Z7564 u88 88) u116 116),(R u104 Z394 104)⟩,⟨(R u26 Z1302 26),Z5066,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2367,Z6131,Z2367,Z2367⟩,⟨(R u63 Z3247 63),(R Z6932 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4508,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5285,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6364 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3505,Z7055,Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4763,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5640,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2884 u40 40),Z6628,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3710,(R Z7198 u82 82),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R (R Z7224 u82 82) u116 116),(R u65 Z20 65)⟩,⟨Z965,Z4807,Z965,Z965⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z5705,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨Z2965,Z6699,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z232 65),Z4044,Z7467,(R u65 Z232 65)⟩,⟨Z1135,(R Z4959 u76 76),Z1135,Z1135⟩,⟨Z2218,Z6007,Z2218,Z2218⟩,⟨Z3124,Z6808,Z3124,Z3124⟩⟩,⟨⟨(R u26 Z465 26),Z4322,Z7632,(R u26 Z465 26)⟩,⟨Z1376,Z5131,Z1376,Z1376⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6184 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),Z6969,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z708,Z4668,Z708,Z708⟩,⟨Z1765,(R Z5309 u112 112),Z1765,Z1765⟩,⟨(R u49 Z2712 49),Z6448,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3563,Z7095,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R (R Z7260 u44 44) u82 82),(R u1 Z39 1)⟩,⟨Z983,Z4844,Z983,Z983⟩,⟨Z2130,(R Z5843 u112 112),Z2130,Z2130⟩,⟨Z3008,Z6729,Z3008,Z3008⟩⟩,⟨⟨(R Z294 u86 86),(R Z4100 u76 76),(R Z7508 u88 88),(R Z294 u86 86)⟩,⟨(R u22 Z1183 22),(R (R Z4998 u76 76) u112 112),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6047 u88 88),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3177,(R Z6877 u44 44),Z3177,Z3177⟩⟩,⟨⟨Z512,Z4362,Z7758,Z512⟩,⟨(R u26 Z1410 26),(R Z5183 u112 112),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2528 113),(R Z6227 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3392,Z7008,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z736 15),(R Z4714 u112 112),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u36 Z1834 36),(R Z5484 u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2781,(R Z6551 u44 44),Z2781,Z2781⟩,⟨Z3613,(R Z7142 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R (R Z7291 u82 82) u116 116),(R u65 Z115 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z4895,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R Z2159 u44 44),(R Z5863 u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3050 127),(R Z6748 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z356,Z4142,(R (R Z7543 u88 88) u116 116),Z356⟩,⟨Z1277,(R Z5048 u76 76),Z1277,Z1277⟩,⟨Z2345,(R Z6092 u116 116),Z2345,Z2345⟩,⟨(R u94 Z3222 94),(R (R Z6903 u82 82) u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z590 u44 44),Z4464,Z7807,(R Z590 u44 44)⟩,⟨(R u94 Z1482 94),Z5219,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2544 49),Z6292,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3454,(R Z7040 u82 82),Z3454,Z3454⟩⟩,⟨⟨Z758,(R Z4745 u76 76),Z758,Z758⟩,⟨Z1923,(R Z5504 u112 112),Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z6596,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3668,(R (R Z7183 u44 44) u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z179,Z3992,(R (R Z7406 u44 44) u88 88),Z179⟩,⟨(R u22 Z1079 22),(R Z4919 u76 76),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2178,Z5960,Z2178,Z2178⟩,⟨(R Z3094 u44 44),(R Z6776 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z411 1),Z4204,Z7576,(R u1 Z411 1)⟩,⟨(R (R u26 Z1309 26) u30 30),Z5070,(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨(R Z2373 u38 38),Z6139,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3251 127),(R Z6941 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4626,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u96 (R u94 Z1645 94) 96),Z5291,(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨(R u49 Z2610 49),(R (R Z6384 u44 44) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3514,Z7072,Z3514,Z3514⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4767,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1975 102),Z5646,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6663 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3721,(R (R Z7202 u82 82) u88 88),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3774,(R (R Z7233 u44 44) u82 82),(R u65 Z24 65)⟩,⟨Z970,Z4811,Z970,Z970⟩,⟨Z2105,Z5821,Z2105,Z2105⟩,⟨Z2977,(R Z6707 u116 116),Z2977,Z2977⟩⟩,⟨⟨Z247,(R Z4054 u76 76),(R Z7486 u116 116),Z247⟩,⟨Z1153,(R Z4963 u76 76),Z1153,Z1153⟩,⟨Z2225,Z6015,Z2225,Z2225⟩,⟨(R u63 Z3128 63),Z6817,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u26 Z475 26),Z4343,(R Z7673 u44 44),(R u26 Z475 26)⟩,⟨(R Z1389 u95 95),(R Z5168 u112 112),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6199 u82 82),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z6978,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4680 u112 112),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1783,Z5431,Z1783,Z1783⟩,⟨(R u113 Z2731 113),Z6460,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3572,(R Z7104 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R Z7270 u82 82),(R u1 Z43 1)⟩,⟨Z987,Z4848,Z987,Z987⟩,⟨Z2135,(R Z5847 u112 112),Z2135,Z2135⟩,⟨(R Z3015 u90 90),Z6733,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4110 u76 76),(R Z7522 u88 88),(R u15 Z320 15)⟩,⟨Z1189,(R (R Z5032 u76 76) u112 112),Z1189,Z1189⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6063,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3194,(R Z6884 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z531 15),Z4422,(R Z7762 u44 44),(R u15 Z531 15)⟩,⟨Z1429,(R Z5187 u112 112),Z1429,Z1429⟩,⟨(R u113 Z2532 113),Z6244,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,(R Z7024 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z741 15),Z4722,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1886,Z5489,Z1886,Z1886⟩,⟨(R u102 Z2791 102),Z6563,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3637,Z7159,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R Z7329 u116 116),(R u65 Z126 65)⟩,⟨(R u22 Z1026 22),(R Z4899 u112 112),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2165,Z5867,Z2165,Z2165⟩,⟨(R u127 Z3061 127),(R Z6752 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4170,(R Z7556 u88 88),(R Z375 u40 40)⟩,⟨(R Z1286 u90 90),(R (R Z5052 u76 76) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2351,Z6100,Z2351,Z2351⟩,⟨(R u63 Z3234 63),(R Z6908 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4488,Z7839,(R u15 Z621 15)⟩,⟨Z1492,Z5241,Z1492,Z1492⟩,⟨(R u49 Z2551 49),Z6320,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,(R Z7045 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z763 15),(R Z4749 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5508,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2852 127),Z6608,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3684,(R (R Z7188 u82 82) u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4002,Z7415,(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1086 22),(R Z4925 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2182,Z5971,Z2182,Z2182⟩,⟨Z3100,Z6784,Z3100,Z3100⟩⟩,⟨⟨(R u1 Z426 1),Z4232,(R Z7600 u44 44),(R u1 Z426 1)⟩,⟨Z1341,Z5090,Z1341,Z1341⟩,⟨(R u102 Z2382 102),(R Z6152 u44 44),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3257 127),(R Z6946 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z671,(R Z4636 u112 112),Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5296,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6395 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3530,Z7081,Z3530,Z3530⟩⟩,⟨⟨Z917,Z4776,Z917,Z917⟩,⟨(R Z2001 u40 40),Z5650,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2927 49),Z6672,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3735,(R (R Z7207 u82 82) u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,(R Z7237 u82 82),(R u65 Z28 65)⟩,⟨Z974,Z4831,Z974,Z974⟩,⟨Z2110,(R Z5833 u112 112),Z2110,Z2110⟩,⟨(R u26 Z2984 26),(R Z6714 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4072 u76 76),(R (R Z7496 u44 44) u88 88),(R Z269 u38 38)⟩,⟨Z1168,(R Z4984 u76 76),Z1168,Z1168⟩,⟨Z2235,Z6027,Z2235,Z2235⟩,⟨(R u127 Z3153 127),Z6846,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z492,Z4350,(R Z7681 u44 44),Z492⟩,⟨Z1394,(R Z5174 u112 112),Z1394,Z1394⟩,⟨(R u49 Z2514 49),(R Z6211 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3323,Z6992,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z726 15),(R Z4696 u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1812 u100 100),Z5440,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2739 113),(R Z6483 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3578,Z7117,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R (R Z7283 u44 44) u82 82),(R u65 Z63 65)⟩,⟨Z991,(R Z4885 u112 112),Z991,Z991⟩,⟨Z2143,Z5851,Z2143,Z2143⟩,⟨(R u63 Z3023 63),Z6739,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4115 u76 76),(R Z7529 u88 88),(R u79 Z335 79)⟩,⟨(R u22 Z1198 22),(R Z5037 u76 76),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2304,Z6071,Z2304,Z2304⟩,⟨(R Z3203 u30 30),Z6891,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z556 79),Z4444,(R Z7767 u116 116),(R u79 Z556 79)⟩,⟨(R Z1468 u30 30),Z5191,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2536 113),Z6260,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3433,(R Z7031 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z746 79),Z4732,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1896 u38 38),Z5493,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2806,Z6571,Z2806,Z2806⟩,⟨Z3644,(R Z7165 u44 44),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3974 u76 76),(R Z7392 u116 116),(R u65 Z130 65)⟩,⟨Z1063,Z4903,Z1063,Z1063⟩,⟨Z2170,(R Z5871 u112 112),Z2170,Z2170⟩,⟨Z3071,(R Z6760 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u104 Z383 104),Z4178,(R (R Z7560 u44 44) u88 88),(R u104 Z383 104)⟩,⟨(R u26 Z1292 26),(R Z5056 u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2358,(R Z6116 u88 88),Z2358,Z2358⟩,⟨(R u63 Z3239 63),(R Z6915 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4500 u112 112),(R (R Z7847 u44 44) u116 116),(R u15 Z634 15)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5246,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6347,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3467,(R (R Z7050 u82 82) u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z4755,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5635,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2880 u40 40),(R Z6619 u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3701,(R Z7193 u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4024,(R Z7429 u44 44),(R u1 Z200 1)⟩,⟨(R u22 Z1095 22),(R Z4932 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2186,Z5980,Z2186,Z2186⟩,⟨Z3110,(R Z6794 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z441 65),Z4242,Z7608,(R u65 Z441 65)⟩,⟨Z1363,Z5099,Z1363,Z1363⟩,⟨(R u102 Z2392 102),Z6163,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3264,(R Z6951 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R Z694 u30 30),Z4646,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5301,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u36 Z2661 36),Z6404,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3538,(R Z7086 u88 88),Z3538,Z3538⟩⟩,⟨⟨Z941,(R Z4780 u112 112),Z941,Z941⟩,⟨(R u104 Z2009 104),Z5688,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2946 113),(R (R Z6680 u44 44) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3746,(R (R (R Z7212 u82 82) u88 88) u116 116),Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3761,(R Z7218 u82 82),(R u1 Z15 1)⟩,⟨Z960,Z4801,Z960,Z960⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5700,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2956 113),(R Z6691 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4036 u112 112),Z7451,(R u65 Z225 65)⟩,⟨(R (R u22 Z1102 22) u30 30),(R Z4953 u76 76),(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨(R Z2212 u44 44),Z5996,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3121 u116 116),(R (R Z6803 u88 88) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z452 65),Z4252,Z7628,(R u65 Z452 65)⟩,⟨Z1370,(R Z5123 u112 112),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6176 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),(R Z6958 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4660 u112 112),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u102 Z1755 102),Z5306,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2669,Z6428,Z2669,Z2669⟩,⟨Z3545,(R (R Z7092 u88 88) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3832,(R (R Z7254 u82 82) u116 116),(R u65 Z34 65)⟩,⟨Z980,Z4836,Z980,Z980⟩,⟨Z2121,(R Z5839 u112 112),Z2121,Z2121⟩,⟨Z3002,Z6722,Z3002,Z3002⟩⟩,⟨⟨(R u102 Z286 102),(R Z4095 u76 76),(R Z7502 u88 88),(R u102 Z286 102)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4989 u76 76),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2241,(R Z6036 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3165 127),(R Z6874 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4356 u112 112),Z7740,(R (R Z509 u76 76) u90 90)⟩,⟨Z1404,(R Z5179 u112 112),Z1404,Z1404⟩,⟨(R u113 Z2525 113),(R Z6220 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,(R Z7004 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z732 15),Z4708,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1821 36),Z5451,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u22 Z2762 22),Z6540,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3594,(R Z7134 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z88,Z3878,(R Z7288 u82 82),Z88⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z4891,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2154,(R Z5858 u112 112),Z2154,Z2154⟩,⟨(R u63 Z3037 63),(R Z6745 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4130,(R Z7537 u88 88),(R u79 Z346 79)⟩,⟨(R u26 Z1241 26),(R Z5044 u76 76),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2342,Z6087,Z2342,Z2342⟩,⟨(R u94 Z3216 94),Z6900,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R Z587 u44 44),Z4458,(R Z7790 u44 44),(R Z587 u44 44)⟩,⟨(R u94 Z1479 94),Z5216,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2541,(R Z6283 u116 116),Z2541,Z2541⟩,⟨Z3445,(R Z7037 u82 82),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z753 79),(R Z4739 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1905 102),Z5500,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2837 127),Z6587,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3663,(R (R Z7174 u82 82) u88 88),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3982,(R Z7401 u88 88),(R u36 Z160 36)⟩,⟨(R Z1074 u86 86),(R Z4916 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2175,Z5955,Z2175,Z2175⟩,⟨Z3086,Z6767,Z3086,Z3086⟩⟩,⟨⟨(R u104 Z397 104),Z4194,(R (R Z7565 u88 88) u116 116),(R u104 Z397 104)⟩,⟨(R u26 Z1303 26),Z5067,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R Z2369 u38 38),Z6132,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3248 127),Z6934,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4510,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5288 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),(R Z6367 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3506,(R Z7068 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4764 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1967 102),(R Z5643 u112 112),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2885 u40 40),(R Z6656 u44 44),(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3716,(R (R Z7199 u82 82) u116 116),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R Z7225 u82 82),(R u65 Z21 65)⟩,⟨Z966,Z4808,Z966,Z966⟩,⟨Z2083,Z5707,Z2083,Z2083⟩,⟨Z2966,Z6700,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z237 65),Z4046,Z7478,(R u65 Z237 65)⟩,⟨Z1141,(R Z4960 u76 76),Z1141,Z1141⟩,⟨Z2219,Z6008,Z2219,Z2219⟩,⟨(R u63 Z3125 63),Z6809,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u26 Z471 26),Z4324,(R Z7647 u44 44),(R u26 Z471 26)⟩,⟨Z1377,Z5135,Z1377,Z1377⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6188 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z6972,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4672,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u36 Z1770 36),Z5310,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2717 49),Z6455,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3564,Z7097,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R (R Z7262 u82 82) u116 116),(R u1 Z40 1)⟩,⟨Z984,(R Z4845 u112 112),Z984,Z984⟩,⟨Z2131,Z5844,Z2131,Z2131⟩,⟨Z3012,Z6730,Z3012,Z3012⟩⟩,⟨⟨Z300,(R Z4104 u76 76),(R (R Z7509 u88 88) u116 116),Z300⟩,⟨(R u22 Z1185 22),(R Z4999 u76 76),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6048 u88 88),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3183,(R Z6878 u116 116),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z518 15),Z4364,(R Z7759 u44 44),(R u15 Z518 15)⟩,⟨Z1414,Z5184,Z1414,Z1414⟩,⟨(R u113 Z2529 113),(R Z6228 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3393,(R Z7011 u44 44),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z737 15),(R Z4716 u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z5486,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u102 Z2782 102),(R Z6552 u44 44),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3620,Z7144,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R Z7292 u82 82),(R u65 Z116 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z4896,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R Z2160 u44 44),(R Z5864 u112 112),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u127 Z3051 127),(R Z6749 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z359,Z4144,(R Z7545 u88 88),Z359⟩,⟨(R Z1282 u90 90),(R Z5049 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2347,Z6095,Z2347,Z2347⟩,⟨(R u94 Z3223 94),(R Z6904 u82 82),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R Z591 u44 44),Z4468,(R Z7833 u44 44),(R Z591 u44 44)⟩,⟨(R u94 Z1483 94),Z5220,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2545 49),(R Z6295 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3455,(R Z7041 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z759 15),(R Z4746 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5505 u112 112),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z2847 127),Z6599,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3670,(R Z7184 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3998,(R (R Z7408 u88 88) u116 116),(R Z188 u76 76)⟩,⟨(R u22 Z1080 22),(R Z4920 u76 76),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2179,(R Z5963 u82 82),Z2179,Z2179⟩,⟨(R Z3095 u44 44),Z6777,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),Z4206,Z7588,(R u1 Z415 1)⟩,⟨(R (R u26 Z1310 26) u30 30),Z5071,(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨(R u102 Z2379 102),Z6140,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3253 127),(R Z6943 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4628,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u96 (R u94 Z1648 94) 96),Z5293,(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,⟨(R u113 Z2632 113),(R Z6388 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3515,(R Z7077 u44 44),Z3515,Z3515⟩⟩,⟨⟨(R u26 (R u22 Z875 22) 26),Z4769,(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,⟨Z1977,(R Z5647 u112 112),Z1977,Z1977⟩,⟨Z2912,Z6667,Z2912,Z2912⟩,⟨Z3722,(R (R Z7203 u82 82) u88 88),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R Z7234 u82 82),(R u65 Z25 65)⟩,⟨Z971,Z4812,Z971,Z971⟩,⟨Z2107,(R Z5824 u112 112),Z2107,Z2107⟩,⟨(R u26 Z2978 26),Z6711,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z258,(R Z4056 u76 76),Z7488,Z258⟩,⟨Z1154,(R Z4964 u76 76),Z1154,Z1154⟩,⟨Z2229,(R Z6019 u116 116),Z2229,Z2229⟩,⟨(R u63 Z3140 63),(R Z6824 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u26 Z476 26),Z4344,(R Z7678 u44 44),(R u26 Z476 26)⟩,⟨(R Z1390 u95 95),Z5170,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2477 u44 44),(R Z6200 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3318,(R Z6979 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u94 Z716 94),Z4684,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1791,Z5436,Z1791,Z1791⟩,⟨(R u113 Z2732 113),Z6464,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3574,Z7105,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R (R Z7278 u44 44) u82 82),(R u1 Z44 1)⟩,⟨Z988,(R Z4879 u112 112),Z988,Z988⟩,⟨Z2136,(R Z5848 u112 112),Z2136,Z2136⟩,⟨(R Z3016 u90 90),(R Z6734 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4112 u76 76),(R (R Z7526 u44 44) u88 88),(R u79 Z328 79)⟩,⟨Z1192,(R Z5033 u76 76),Z1192,Z1192⟩,⟨Z2295,Z6064,Z2295,Z2295⟩,⟨(R Z3199 u30 30),Z6886,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z550 79),Z4424,(R Z7763 u116 116),(R u79 Z550 79)⟩,⟨(R u96 Z1438 96),(R Z5188 u112 112),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u113 Z2533 113),Z6248,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3399,(R Z7027 u44 44),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z742 79),Z4724,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1892 u38 38),(R Z5490 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2793 102),Z6564,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3639,Z7162,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3895,(R Z7340 u116 116),(R u65 Z127 65)⟩,⟨(R u22 Z1031 22),(R Z4900 u112 112),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2166,Z5868,Z2166,Z2166⟩,⟨(R u127 Z3062 127),(R Z6754 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z377 u40 40),Z4172,(R (R Z7557 u44 44) u88 88),(R Z377 u40 40)⟩,⟨Z1287,(R (R Z5053 u76 76) u112 112),Z1287,Z1287⟩,⟨Z2352,(R Z6103 u82 82),Z2352,Z2352⟩,⟨(R u63 Z3235 63),(R (R Z6912 u44 44) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4490,(R (R Z7843 u44 44) u116 116),(R u15 Z622 15)⟩,⟨Z1493,(R Z5243 u112 112),Z1493,Z1493⟩,⟨(R u113 Z2572 113),(R Z6332 u44 44),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3463,(R Z7047 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z765 15),(R Z4750 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1957 102),(R Z5628 u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2855,(R Z6611 u44 44),Z2855,Z2855⟩,⟨Z3686,(R Z7189 u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4004,Z7417,(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 Z1088 22),(R Z4929 u76 76),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2183,Z5972,Z2183,Z2183⟩,⟨Z3101,(R Z6790 u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z434 65),Z4236,Z7601,(R u65 Z434 65)⟩,⟨Z1343,Z5094,Z1343,Z1343⟩,⟨(R u102 Z2383 102),Z6155,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3258 127),(R Z6947 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z680,Z4638,Z680,Z680⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5297,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6396 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3531,(R Z7082 u88 88),Z3531,Z3531⟩⟩,⟨⟨Z922,Z4777,Z922,Z922⟩,⟨(R Z2002 u40 40),Z5652,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2932 49),(R Z6675 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3739,(R (R Z7209 u82 82) u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3828,(R Z7248 u82 82),(R u65 Z29 65)⟩,⟨Z976,Z4832,Z976,Z976⟩,⟨Z2112,(R Z5834 u112 112),Z2112,Z2112⟩,⟨Z2986,Z6716,Z2986,Z2986⟩⟩,⟨⟨Z275,(R Z4074 u76 76),(R Z7497 u88 88),Z275⟩,⟨Z1171,(R Z4985 u76 76),Z1171,Z1171⟩,⟨Z2236,Z6028,Z2236,Z2236⟩,⟨(R u127 Z3154 127),Z6847,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z503,Z4352,(R Z7686 u116 116),Z503⟩,⟨(R u26 Z1396 26),Z5175,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u49 Z2517 49),(R Z6212 u82 82),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3324,(R Z6996 u44 44),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z727 15),Z4700,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1813 u100 100),Z5441,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2743 113),Z6492,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3579,Z7128,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R (R (R Z7284 u44 44) u82 82) u116 116),(R u65 Z65 65)⟩,⟨Z992,Z4886,Z992,Z992⟩,⟨Z2144,Z5852,Z2144,Z2144⟩,⟨(R u63 Z3024 63),Z6740,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4116 u76 76),(R Z7530 u88 88),(R u79 Z340 79)⟩,⟨Z1201,(R (R Z5038 u76 76) u112 112),Z1201,Z1201⟩,⟨Z2313,Z6072,Z2313,Z2313⟩,⟨Z3208,(R Z6896 u44 44),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z557 79),Z4448,(R Z7782 u44 44),(R u79 Z557 79)⟩,⟨(R Z1469 u30 30),Z5192,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2537 113),Z6264,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3434,Z7033,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z747 79),(R Z4733 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1897,(R Z5495 u112 112),Z1897,Z1897⟩,⟨(R u63 Z2814 63),Z6572,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3645,(R Z7166 u44 44),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,(R Z3976 u76 76),(R Z7395 u116 116),Z141⟩,⟨Z1064,(R Z4904 u76 76),Z1064,Z1064⟩,⟨Z2171,Z5872,Z2171,Z2171⟩,⟨Z3073,(R (R Z6761 u82 82) u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u104 Z386 104),Z4180,(R (R Z7561 u88 88) u116 116),(R u104 Z386 104)⟩,⟨(R u26 Z1296 26),Z5058,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2360,Z6119,Z2360,Z2360⟩,⟨(R u63 Z3241 63),(R Z6916 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z643,Z4502,(R Z7848 u44 44),Z643⟩,⟨(R u94 Z1536 94),(R Z5254 u112 112),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2594,Z6348,Z2594,Z2594⟩,⟨Z3498,(R Z7051 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4756,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5636,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2881,Z6623,Z2881,Z2881⟩,⟨Z3703,(R Z7194 u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4028,Z7432,(R u1 Z201 1)⟩,⟨(R (R u22 Z1097 22) u30 30),(R (R Z4933 u76 76) u112 112),(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨Z2187,Z5983,Z2187,Z2187⟩,⟨Z3113,(R Z6796 u88 88),Z3113,Z3113⟩⟩,⟨⟨(R u65 Z446 65),Z4244,(R Z7623 u44 44),(R u65 Z446 65)⟩,⟨Z1364,Z5100,Z1364,Z1364⟩,⟨(R u102 Z2394 102),Z6164,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3265 63),(R (R Z6954 u44 44) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4648,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5302,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u36 Z2664 36),Z6411,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3539,(R Z7087 u88 88),Z3539,Z3539⟩⟩,⟨⟨Z948,Z4781,Z948,Z948⟩,⟨(R u104 Z2010 104),(R Z5689 u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2947 113),(R Z6683 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3756,(R (R Z7213 u82 82) u88 88),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R (R Z7222 u44 44) u82 82),(R u1 Z18 1)⟩,⟨Z961,Z4805,Z961,Z961⟩,⟨(R u104 Z2066 104),(R Z5702 u112 112),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2958 113),Z6695,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4038,(R Z7458 u116 116),(R u65 Z226 65)⟩,⟨Z1129,(R Z4954 u76 76),Z1129,Z1129⟩,⟨(R Z2214 u44 44),Z5999,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3122 u116 116),(R Z6804 u88 88),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z455,Z4318,Z7629,Z455⟩,⟨Z1371,Z5124,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6179 u82 82) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),Z6961,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u94 Z705 94),Z4662,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u102 Z1756 102),(R Z5307 u112 112),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2700,(R Z6432 u44 44),Z2700,Z2700⟩,⟨Z3547,(R Z7093 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3847,(R Z7255 u82 82),(R u1 Z36 1)⟩,⟨Z981,Z4837,Z981,Z981⟩,⟨Z2122,Z5840,Z2122,Z2122⟩,⟨Z3003,(R Z6726 u44 44),Z3003,Z3003⟩⟩,⟨⟨(R u102 Z288 102),(R Z4096 u76 76),(R Z7503 u88 88),(R u102 Z288 102)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4990 u76 76),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2271,Z6040,Z2271,Z2271⟩,⟨(R u127 Z3166 127),(R (R Z6875 u44 44) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4358,(R Z7754 u44 44),(R Z510 u90 90)⟩,⟨(R u26 Z1408 26),Z5180,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2526 113),(R (R Z6223 u82 82) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3372,(R Z7006 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z734 15),(R Z4710 u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1822 36),Z5452,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u22 Z2768 22),Z6547,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3595,Z7136,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R Z7289 u82 82),(R u1 Z91 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z4892,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2155,Z5860,Z2155,Z2155⟩,⟨(R u127 Z3045 127),Z6746,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z349,Z4132,(R Z7538 u88 88),Z349⟩,⟨(R u26 Z1242 26),(R Z5045 u76 76),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2343,Z6088,Z2343,Z2343⟩,⟨(R u94 Z3218 94),(R Z6901 u82 82),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R Z588 u44 44),Z4460,(R Z7794 u116 116),(R Z588 u44 44)⟩,⟨(R u94 Z1480 94),Z5217,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2542 49),(R Z6284 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3451,(R Z7038 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z755 79),(R Z4743 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1906 102),Z5501,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2840 127),(R Z6591 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3665,(R Z7175 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3984,(R Z7402 u88 88),(R u36 Z161 36)⟩,⟨Z1075,(R (R Z4917 u76 76) u112 112),Z1075,Z1075⟩,⟨Z2176,Z5956,Z2176,Z2176⟩,⟨(R Z3092 u44 44),(R Z6774 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z400 u88 88),Z4196,(R Z7566 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1304 26),Z5068,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2370 u38 38),Z6135,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3249 127),Z6936,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4512,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5289,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2608 49),(R Z6368 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3508,Z7069,Z3508,Z3508⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4765,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1968 102),Z5644,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u104 Z2888 104),Z6659,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3718,(R Z7200 u82 82),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R Z7228 u82 82),(R u65 Z22 65)⟩,⟨Z967,(R Z4809 u112 112),Z967,Z967⟩,⟨Z2084,Z5818,Z2084,Z2084⟩,⟨(R u26 Z2972 26),(R Z6703 u116 116),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u65 Z239 65),Z4048,(R Z7481 u44 44),(R u65 Z239 65)⟩,⟨Z1150,(R Z4961 u76 76),Z1150,Z1150⟩,⟨Z2223,(R Z6011 u44 44),Z2223,Z2223⟩,⟨(R u63 Z3126 63),(R Z6813 u44 44),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z472,Z4340,(R Z7655 u44 44),Z472⟩,⟨Z1382,Z5165,Z1382,Z1382⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6195 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3295 127),Z6973,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z710,Z4676,Z710,Z710⟩,⟨(R u36 Z1771 36),Z5311,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2719 49),Z6456,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3566,Z7098,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R Z7263 u82 82),(R u1 Z41 1)⟩,⟨Z985,Z4846,Z985,Z985⟩,⟨Z2133,Z5845,Z2133,Z2133⟩,⟨(R Z3013 u90 90),(R Z6731 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4106 u76 76) u112 112),(R Z7510 u88 88),(R u15 Z308 15)⟩,⟨(R u22 Z1186 22),(R Z5000 u76 76),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6051,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3188,(R Z6881 u116 116),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z519 15),Z4366,(R (R Z7760 u44 44) u116 116),(R u15 Z519 15)⟩,⟨(R u96 Z1425 96),Z5185,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u113 Z2530 113),(R Z6231 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3394,(R Z7013 u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z738 15),(R Z4718 u112 112),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1871,Z5487,Z1871,Z1871⟩,⟨(R u102 Z2787 102),Z6555,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3632,(R Z7147 u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R (R Z7317 u88 88) u116 116),(R u65 Z117 65)⟩,⟨Z1023,Z4897,Z1023,Z1023⟩,⟨Z2163,(R Z5865 u112 112),Z2163,Z2163⟩,⟨(R u127 Z3056 127),(R (R Z6750 u82 82) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z365,Z4164,(R (R Z7552 u44 44) u88 88),Z365⟩,⟨(R Z1283 u90 90),(R Z5050 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2348,Z6096,Z2348,Z2348⟩,⟨Z3224,(R Z6905 u82 82),Z3224,Z3224⟩⟩,⟨⟨Z618,Z4482,(R (R Z7834 u44 44) u116 116),Z618⟩,⟨Z1490,Z5221,Z1490,Z1490⟩,⟨(R u49 Z2547 49),Z6304,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3456,(R Z7043 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4747 u76 76) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5506,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2849 127),Z6600,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3680,(R (R Z7185 u82 82) u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3999,(R Z7409 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨(R u22 Z1082 22),(R Z4922 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2180,(R Z5964 u82 82),Z2180,Z2180⟩,⟨(R Z3096 u44 44),(R Z6779 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z421 1),Z4224,(R Z7594 u116 116),(R u1 Z421 1)⟩,⟨(R (R u26 Z1311 26) u30 30),Z5072,(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2380,Z6148,Z2380,Z2380⟩,⟨(R u127 Z3254 127),Z6944,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4632,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5294 u112 112),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2633 113),(R (R Z6389 u88 88) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3527,(R Z7079 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u26 (R u22 Z881 22) 26),Z4771,(R u26 (R u22 Z881 22) 26),(R u26 (R u22 Z881 22) 26)⟩,⟨Z1989,(R Z5648 u112 112),Z1989,Z1989⟩,⟨(R u49 Z2920 49),Z6668,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3724,(R (R Z7205 u82 82) u88 88),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R (R Z7235 u82 82) u116 116),(R u65 Z26 65)⟩,⟨Z972,Z4826,Z972,Z972⟩,⟨Z2108,(R Z5828 u112 112),Z2108,Z2108⟩,⟨(R u26 Z2981 26),Z6712,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u22 Z259 22),(R Z4062 u76 76),(R Z7489 u88 88),(R u22 Z259 22)⟩,⟨Z1155,(R Z4965 u76 76),Z1155,Z1155⟩,⟨Z2230,Z6023,Z2230,Z2230⟩,⟨(R u127 Z3151 127),(R Z6826 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4346,(R (R Z7679 u44 44) u116 116),(R u26 Z478 26)⟩,⟨(R Z1392 u95 95),Z5172,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2478 u40 40),(R Z6203 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3320,Z6980,Z3320,Z3320⟩⟩,⟨⟨(R u94 Z717 94),Z4692,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1808,Z5438,Z1808,Z1808⟩,⟨(R u113 Z2733 113),Z6472,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3575,Z7106,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R Z7279 u82 82),(R u1 Z45 1)⟩,⟨Z989,Z4881,Z989,Z989⟩,⟨Z2141,(R Z5849 u112 112),Z2141,Z2141⟩,⟨(R Z3017 u90 90),Z6735,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4113 u76 76),(R Z7527 u88 88),(R u79 Z331 79)⟩,⟨(R u22 Z1194 22),(R Z5034 u76 76),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2300,Z6067,Z2300,Z2300⟩,⟨(R Z3200 u30 30),(R Z6887 u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z551 79),Z4438,Z7765,(R u79 Z551 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5189 u112 112),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2534 113),Z6255,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,(R (R Z7028 u44 44) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z743 79),Z4726,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1893 u38 38),Z5491,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2796 102),Z6567,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3641,(R Z7163 u44 44),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3922,Z7360,(R u65 Z128 65)⟩,⟨(R u22 Z1032 22),Z4901,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2168,(R Z5869 u112 112),Z2168,Z2168⟩,⟨(R u127 Z3063 127),(R Z6755 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4174 u112 112),(R (R (R Z7558 u44 44) u88 88) u116 116),(R Z378 u40 40)⟩,⟨(R u26 Z1290 26),(R Z5054 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2354,(R Z6104 u82 82),Z2354,Z2354⟩,⟨(R u63 Z3237 63),(R Z6913 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4494,(R Z7845 u44 44),(R u15 Z630 15)⟩,⟨(R Z1499 u95 95),Z5244,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2573 113),(R Z6339 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3464,(R (R Z7048 u44 44) u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z767 15),Z4751,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1960 102),Z5629,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2859,(R Z6612 u44 44),Z2859,Z2859⟩,⟨Z3688,(R Z7190 u82 82),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4018,Z7419,(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 Z1089 22),(R Z4930 u76 76),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2184,(R Z5975 u88 88),Z2184,Z2184⟩,⟨Z3107,Z6791,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z437 65),(R Z4238 u112 112),(R Z7602 u116 116),(R u65 Z437 65)⟩,⟨Z1356,Z5095,Z1356,Z1356⟩,⟨Z2384,Z6156,Z2384,Z2384⟩,⟨(R u127 Z3260 127),(R Z6949 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z689,Z4640,Z689,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5299 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2645 u116 116),(R Z6399 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3533,(R Z7083 u88 88),Z3533,Z3533⟩⟩,⟨⟨Z939,Z4778,Z939,Z939⟩,⟨(R u104 Z2004 104),(R Z5683 u112 112),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2940 113),(R Z6676 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3742,(R (R (R Z7210 u44 44) u82 82) u88 88),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3829,(R Z7251 u82 82),(R u65 Z30 65)⟩,⟨Z977,Z4833,Z977,Z977⟩,⟨Z2113,Z5835,Z2113,Z2113⟩,⟨Z2992,(R Z6717 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u102 Z277 102),(R Z4090 u76 76),(R (R Z7498 u88 88) u116 116),(R u102 Z277 102)⟩,⟨Z1174,(R Z4986 u76 76),Z1174,Z1174⟩,⟨Z2237,Z6031,Z2237,Z2237⟩,⟨(R u127 Z3162 127),(R Z6851 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4353 u112 112),Z7687,(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1397 26),Z5176,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2518 49),(R (R Z6215 u44 44) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,(R Z6998 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z728 15),Z4701,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1814 u100 100),Z5442,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2744 113),Z6535,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3589,Z7131,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R (R Z7285 u44 44) u82 82),(R u65 Z66 65)⟩,⟨Z996,Z4887,Z996,Z996⟩,⟨Z2145,(R Z5853 u112 112),Z2145,Z2145⟩,⟨(R u63 Z3025 63),Z6742,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4118 u76 76),(R (R Z7534 u44 44) u88 88),(R u79 Z341 79)⟩,⟨(R Z1207 u32 32),(R Z5039 u76 76),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2318,Z6079,Z2318,Z2318⟩,⟨(R u94 Z3210 94),Z6897,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R Z562 u76 76),Z4452,Z7786,(R Z562 u76 76)⟩,⟨(R Z1470 u30 30),Z5210,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2538 113),Z6272,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3436,(R Z7034 u116 116),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z748 79),(R Z4734 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1899 102),Z5496,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2815 63),Z6580,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3649,Z7169,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z146,Z3978,(R Z7396 u116 116),Z146⟩,⟨(R Z1070 u86 86),(R Z4906 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2172,(R Z5886 u82 82),Z2172,Z2172⟩,⟨Z3075,(R Z6762 u82 82),Z3075,Z3075⟩⟩,⟨⟨Z390,Z4184,(R Z7562 u88 88),Z390⟩,⟨(R u26 Z1297 26),Z5060,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2361,Z6120,Z2361,Z2361⟩,⟨(R u63 Z3242 63),(R Z6929 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4504,(R Z7850 u116 116),(R u79 Z645 79)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5255,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u49 Z2595 49),(R Z6352 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3500,(R Z7052 u82 82),Z3500,Z3500⟩⟩,⟨⟨Z811,Z4760,Z811,Z811⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5637,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z2882 u40 40),Z6624,(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3704,(R Z7196 u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4030,Z7433,(R u1 Z212 1)⟩,⟨(R (R u22 Z1098 22) u30 30),(R Z4934 u76 76),(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨Z2188,Z5984,Z2188,Z2188⟩,⟨Z3116,(R Z6797 u88 88),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z447 65),Z4246,(R (R Z7624 u44 44) u116 116),(R u65 Z447 65)⟩,⟨Z1366,Z5101,Z1366,Z1366⟩,⟨(R Z2397 u112 112),Z6168,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3266 63),(R Z6955 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4652,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5303 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2665,Z6412,Z2665,Z2665⟩,⟨Z3540,(R Z7089 u88 88),Z3540,Z3540⟩⟩,⟨⟨Z949,Z4782,Z949,Z949⟩,⟨(R u104 Z2013 104),Z5690,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2952 113),(R Z6684 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3758,(R (R Z7214 u82 82) u88 88),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R Z7223 u82 82),(R u65 Z19 65)⟩,⟨Z964,Z4806,Z964,Z964⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5703 u112 112),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2961,Z6696,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z227 65),Z4042,Z7459,(R u65 Z227 65)⟩,⟨Z1130,(R Z4958 u76 76),Z1130,Z1130⟩,⟨Z2217,Z6000,Z2217,Z2217⟩,⟨(R Z3123 u116 116),(R Z6805 u88 88),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z459,Z4320,(R Z7631 u116 116),Z459⟩,⟨Z1375,Z5125,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6180 u82 82) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3291 127),(R Z6968 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4664,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1762 u100 100),(R Z5308 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2706 49),(R Z6439 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3550,(R Z7094 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R Z7256 u82 82),(R u1 Z37 1)⟩,⟨Z982,Z4842,Z982,Z982⟩,⟨Z2125,Z5842,Z2125,Z2125⟩,⟨Z3005,(R Z6728 u116 116),Z3005,Z3005⟩⟩,⟨⟨(R u102 Z291 102),(R Z4098 u76 76),(R (R Z7507 u44 44) u88 88),(R u102 Z291 102)⟩,⟨(R Z1181 u95 95),(R Z4995 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R Z2289 u100 100) u112 112),Z6043,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3175,(R Z6876 u44 44),Z3175,Z3175⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4360,Z7755,(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1409 26),Z5181,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2527 113),(R (R Z6224 u82 82) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3380,Z7007,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z735 15),(R Z4712 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1828 36),Z5481,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u22 Z2771 22),Z6548,(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3596,(R Z7140 u44 44),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R (R Z7290 u82 82) u116 116),(R u1 Z104 1)⟩,⟨(R (R Z1020 u82 82) u116 116),(R Z4894 u112 112),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2156,Z5861,Z2156,Z2156⟩,⟨(R u127 Z3049 127),Z6747,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z353,Z4140,(R (R Z7541 u44 44) u88 88),Z353⟩,⟨Z1274,(R (R Z5047 u76 76) u112 112),Z1274,Z1274⟩,⟨Z2344,(R Z6091 u116 116),Z2344,Z2344⟩,⟨(R u94 Z3221 94),(R Z6902 u82 82),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R Z589 u44 44),Z4462,(R Z7795 u116 116),(R Z589 u44 44)⟩,⟨(R u94 Z1481 94),(R Z5218 u112 112),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2543 49),Z6288,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3452,(R (R Z7039 u82 82) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4744 u76 76),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1911,(R Z5503 u112 112),Z1911,Z1911⟩,⟨(R u127 Z2841 127),Z6595,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3666,(R Z7176 u82 82),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z173,Z3990,(R Z7403 u88 88),Z173⟩,⟨(R u22 Z1077 22),(R Z4918 u76 76),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2177,Z5959,Z2177,Z2177⟩,⟨Z3093,Z6775,Z3093,Z3093⟩⟩,⟨⟨Z406,Z4202,(R Z7573 u44 44),Z406⟩,⟨(R u26 Z1308 26),(R Z5069 u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2372 u38 38),Z6136,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3250 127),Z6937,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4624,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z5290,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u49 Z2609 49),(R Z6380 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3510,Z7070,Z3510,Z3510⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4766,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1970 102),Z5645,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u104 Z2899 104),Z6660,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3719,(R Z7201 u82 82),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,(R Z7229 u82 82),(R u65 Z23 65)⟩,⟨Z969,Z4810,Z969,Z969⟩,⟨Z2104,(R Z5819 u112 112),Z2104,Z2104⟩,⟨Z2976,(R Z6704 u116 116),Z2976,Z2976⟩⟩,⟨⟨Z244,(R Z4052 u76 76),Z7485,Z244⟩,⟨Z1151,(R (R Z4962 u76 76) u112 112),Z1151,Z1151⟩,⟨Z2224,(R Z6012 u44 44),Z2224,Z2224⟩,⟨(R u63 Z3127 63),(R Z6815 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u26 Z473 26),Z4341,(R Z7662 u44 44),(R u26 Z473 26)⟩,⟨(R Z1388 u95 95),Z5167,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6196 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z6977 u44 44),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4678 u112 112),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u36 Z1772 36),Z5312,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2727 113),Z6459,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3569,(R Z7102 u44 44),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R Z7264 u82 82),(R u1 Z42 1)⟩,⟨Z986,Z4847,Z986,Z986⟩,⟨Z2134,Z5846,Z2134,Z2134⟩,⟨(R Z3014 u90 90),Z6732,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4108 u76 76) u112 112),(R Z7511 u88 88),(R u15 Z309 15)⟩,⟨Z1188,(R Z5029 u76 76),Z1188,Z1188⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6056,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3189,(R Z6882 u116 116),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z525 15),Z4368,(R Z7761 u44 44),(R u15 Z525 15)⟩,⟨(R u96 Z1427 96),Z5186,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2531 113),(R Z6232 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,(R Z7022 u44 44),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z739 15),(R Z4720 u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1885,Z5488,Z1885,Z1885⟩,⟨Z2790,(R Z6559 u116 116),Z2790,Z2790⟩,⟨Z3635,(R Z7158 u44 44),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R Z7319 u88 88),(R u65 Z118 65)⟩,⟨(R u22 Z1025 22),(R Z4898 u112 112),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2164,Z5866,Z2164,Z2164⟩,⟨(R u127 Z3057 127),(R Z6751 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z374,Z4168,(R Z7553 u88 88),Z374⟩,⟨(R Z1285 u90 90),(R (R Z5051 u76 76) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2349,Z6099,Z2349,Z2349⟩,⟨(R u63 Z3233 63),(R Z6907 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4486,(R Z7836 u44 44),(R u15 Z620 15)⟩,⟨Z1491,Z5240,Z1491,Z1491⟩,⟨(R u49 Z2549 49),Z6312,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3458,(R Z7044 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z762 15),(R Z4748 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5507,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2850 127),Z6607,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3683,(R Z7186 u82 82),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4000,(R Z7410 u88 88),(R Z190 u100 100)⟩,⟨(R u22 Z1083 22),(R Z4924 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2181,Z5968,Z2181,Z2181⟩,⟨(R Z3097 u44 44),Z6783,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z424 1),Z4228,Z7596,(R u1 Z424 1)⟩,⟨(R (R u26 Z1314 26) u30 30),Z5089,(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨Z2381,(R Z6151 u44 44),Z2381,Z2381⟩,⟨(R u127 Z3255 127),Z6945,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z669,(R Z4634 u112 112),Z669,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5295,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),(R (R Z6392 u88 88) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3528,Z7080,Z3528,Z3528⟩⟩,⟨⟨(R u26 (R u22 Z882 22) 26),Z4772,(R u26 (R u22 Z882 22) 26),(R u26 (R u22 Z882 22) 26)⟩,⟨Z1990,(R Z5649 u112 112),Z1990,Z1990⟩,⟨(R u49 Z2921 49),Z6671,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3733,(R (R Z7206 u82 82) u88 88),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R Z7236 u82 82),(R u65 Z27 65)⟩,⟨Z973,Z4830,Z973,Z973⟩,⟨Z2109,(R Z5832 u112 112),Z2109,Z2109⟩,⟨(R u26 Z2983 26),Z6713,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4064 u76 76),(R Z7491 u88 88),(R u22 Z261 22)⟩,⟨Z1167,(R Z4983 u76 76),Z1167,Z1167⟩,⟨Z2231,Z6024,Z2231,Z2231⟩,⟨(R u127 Z3152 127),(R Z6843 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z481,Z4348,(R Z7680 u44 44),Z481⟩,⟨(R Z1393 u95 95),Z5173,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6204 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3321,Z6981,Z3321,Z3321⟩⟩,⟨⟨Z719,(R Z4694 u112 112),Z719,Z719⟩,⟨Z1809,(R Z5439 u112 112),Z1809,Z1809⟩,⟨(R u113 Z2738 113),(R Z6476 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3577,(R Z7113 u44 44),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R Z7281 u82 82),(R u65 Z62 65)⟩,⟨Z990,Z4884,Z990,Z990⟩,⟨Z2142,Z5850,Z2142,Z2142⟩,⟨Z3018,Z6738,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z334 79),(R Z4114 u76 76),(R (R Z7528 u88 88) u116 116),(R u79 Z334 79)⟩,⟨(R u22 Z1195 22),(R Z5036 u76 76),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2303,Z6068,Z2303,Z2303⟩,⟨(R Z3201 u30 30),Z6889,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z555 79),Z4440,(R Z7766 u116 116),(R u79 Z555 79)⟩,⟨Z1447,Z5190,Z1447,Z1447⟩,⟨(R u113 Z2535 113),Z6256,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3432,(R Z7029 u44 44),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z744 79),Z4728,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1894 u38 38),Z5492,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2801 u86 86),Z6568,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3642,(R (R Z7164 u44 44) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3959 u112 112),(R (R Z7389 u44 44) u116 116),(R u65 Z129 65)⟩,⟨Z1037,Z4902,Z1037,Z1037⟩,⟨Z2169,(R Z5870 u112 112),Z2169,Z2169⟩,⟨Z3068,(R (R Z6759 u44 44) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R Z379 u40 40),(R Z4176 u112 112),(R (R Z7559 u44 44) u88 88),(R Z379 u40 40)⟩,⟨(R u26 Z1291 26),(R Z5055 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2355,(R Z6115 u88 88),Z2355,Z2355⟩,⟨(R u63 Z3238 63),(R (R Z6914 u82 82) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4498 u112 112),(R (R Z7846 u44 44) u116 116),(R u15 Z632 15)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5245,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u113 Z2575 113),Z6343,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3465,(R Z7049 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z786 79),Z4753,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5634 u112 112),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2872,Z6615,Z2872,Z2872⟩,⟨Z3697,(R Z7192 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z194,Z4020,(R Z7420 u116 116),Z194⟩,⟨(R u22 Z1092 22),(R Z4931 u76 76),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2185,Z5979,Z2185,Z2185⟩,⟨Z3109,(R Z6793 u88 88),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z440 65),(R Z4240 u112 112),Z7604,(R u65 Z440 65)⟩,⟨Z1362,(R Z5098 u112 112),Z1362,Z1362⟩,⟨(R u102 Z2391 102),(R Z6159 u116 116),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z6950 u88 88),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4644,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5300,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u36 Z2655 36),(R Z6400 u88 88),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3536,(R Z7085 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z940,Z4779,Z940,Z940⟩,⟨(R u104 Z2006 104),Z5685,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2943 113),(R (R Z6679 u44 44) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3745,(R (R Z7211 u82 82) u88 88),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,(R (R Z7252 u44 44) u82 82),(R u65 Z31 65)⟩,⟨Z978,(R Z4834 u112 112),Z978,Z978⟩,⟨Z2115,Z5836,Z2115,Z2115⟩,⟨Z2994,Z6718,Z2994,Z2994⟩⟩,⟨⟨(R u102 Z282 102),(R Z4092 u76 76),(R Z7499 u88 88),(R u102 Z282 102)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z4987 u76 76) u112 112),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2238,Z6032,Z2238,Z2238⟩,⟨(R u127 Z3163 127),Z6854,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4354 u112 112),(R Z7736 u44 44),(R Z507 u76 76)⟩,⟨(R u26 Z1398 26),Z5177,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2522 49),(R (R Z6216 u44 44) u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3326,Z6999,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z730 15),Z4704,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1815 u100 100),Z5447,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2745 113),Z6536,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3591,(R Z7132 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R (R Z7286 u44 44) u82 82),(R u65 Z68 65)⟩,⟨Z1004,Z4888,Z1004,Z1004⟩,⟨Z2146,Z5856,Z2146,Z2146⟩,⟨(R u63 Z3031 63),(R Z6743 u44 44),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4120 u76 76),(R Z7535 u88 88),(R u79 Z343 79)⟩,⟨Z1235,(R Z5040 u76 76),Z1235,Z1235⟩,⟨Z2319,(R Z6083 u44 44),Z2319,Z2319⟩,⟨(R u94 Z3212 94),(R Z6898 u116 116),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z579,(R Z4454 u112 112),(R (R Z7788 u44 44) u116 116),Z579⟩,⟨(R Z1471 u30 30),Z5214,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2539 113),(R Z6276 u44 44),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3437,(R Z7035 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z750 79),(R Z4736 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1900 102),Z5497,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2826 63),(R Z6583 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3656,(R Z7171 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z158,Z3980,(R Z7398 u88 88),Z158⟩,⟨(R Z1071 u86 86),(R Z4908 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2173,Z5902,Z2173,Z2173⟩,⟨Z3080,(R Z6763 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u104 Z392 104),Z4186,(R Z7563 u88 88),(R u104 Z392 104)⟩,⟨(R u26 Z1298 26),Z5065,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2364,Z6124,Z2364,Z2364⟩,⟨(R u63 Z3244 63),Z6930,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4506,(R Z7852 u116 116),(R u79 Z646 79)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z5256,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u49 Z2596 49),(R Z6363 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3501,(R Z7054 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4761,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5639 u112 112),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z2883 u40 40),Z6627,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3706,(R (R Z7197 u44 44) u82 82),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4032,Z7444,(R u1 Z213 1)⟩,⟨(R (R u22 Z1100 22) u30 30),(R Z4935 u76 76),(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨Z2189,Z5991,Z2189,Z2189⟩,⟨(R Z3118 u116 116),(R (R Z6801 u44 44) u88 88),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z449 65),Z4248,(R Z7625 u44 44),(R u65 Z449 65)⟩,⟨Z1367,Z5120,Z1367,Z1367⟩,⟨Z2401,(R Z6171 u82 82),Z2401,Z2401⟩,⟨(R u63 Z3267 63),(R (R Z6956 u88 88) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4653,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1712,Z5304,Z1712,Z1712⟩,⟨(R u36 Z2666 36),Z6416,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3542,(R (R Z7090 u44 44) u88 88),Z3542,Z3542⟩⟩,⟨⟨Z950,Z4783,Z950,Z950⟩,⟨Z2029,Z5691,Z2029,Z2029⟩,⟨(R u113 Z2953 113),(R Z6687 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3759,(R Z7215 u82 82),Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35856 ok35856)
