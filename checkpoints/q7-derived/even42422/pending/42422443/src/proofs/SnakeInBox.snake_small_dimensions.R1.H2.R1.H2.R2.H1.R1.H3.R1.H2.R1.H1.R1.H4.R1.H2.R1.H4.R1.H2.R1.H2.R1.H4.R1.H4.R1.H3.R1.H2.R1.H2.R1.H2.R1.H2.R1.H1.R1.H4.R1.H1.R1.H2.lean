import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s38124 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249050817) (lf 1044943972181205062) (lf 57349)) (node (lf 990895282853224602) (lf 1008913530189774888) (lf 9002902918560800620594) (lf 990895282853224602)) (node (lf 139100906021021) (lf 7084306414808068325404) (lf 139100906021021) (lf 139100906021021)) (node (lf 843877) (lf 123159932829786) (lf 843877) (lf 843877))) (node (node (lf 84122371432583) (lf 3195187) (lf 7453250292487068925960) (lf 84122371432583)) (node (lf 8486322024707362447522) (lf 1597552) (lf 7969885260326791331908) (lf 8486322024707362447522)) (node (lf 15772278987) (lf 6715398561528040243240) (lf 15772278987) (lf 15772278987)) (node (lf 1117020816129425576) (lf 1004421473286946824) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5435957257) (lf 3277145) (lf 972885277557686284) (lf 5435957257)) (node (lf 7449468967) (lf 95667175669776) (lf 7449468967) (lf 7449468967)) (node (lf 14564352197) (lf 8043645201829859950636) (lf 14564352197) (lf 14564352197)) (node (lf 1675407239156768882) (lf 936853735786283028) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 12282159239) (lf 819744752043212816) (lf 8117513229723985657876) (lf 12282159239)) (node (lf 30239992635415) (lf 7895981166252251250712) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626206978123) (lf 117659958689846) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599019) (lf 1044957721042681906) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1204363) (lf 3211529) (lf 1098989367538212938) (lf 1204363)) (node (lf 1564823) (lf 878304193596047406) (lf 990895278289027128) (lf 1564823)) (node (lf 1564859) (lf 95667980976156) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 9150593980134220103758) (lf 1892515) (lf 1892515))) (node (node (lf 2885787659) (lf 3506491) (lf 8560262102494514708488) (lf 2885787659)) (node (lf 335881) (lf 1135024766928781398) (lf 8117504250012521594950) (lf 335881)) (node (lf 1695823) (lf 7084387486198430908456) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 105015306240012) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570453523) (lf 3514795) (lf 972892974139195404) (lf 5570453523)) (node (lf 3154452497) (lf 9150449830861283524624) (lf 3154452497) (lf 3154452497)) (node (lf 14832672917) (lf 9150566939844758159404) (lf 14832672917) (lf 14832672917)) (node (lf 16980549861) (lf 860290894061338662) (lf 16980549861) (lf 16980549861))) (node (node (lf 84628054252200188107194376) (lf 1116999919636250640) (lf 1044926379994841126) (lf 84628054252200188107194376)) (node (lf 66524279136297) (lf 7084369463003828371480) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605853) (lf 7600923351756606799930) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 122610042732600) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 565253) (lf 3490073) (lf 1099000918584492112) (lf 565253)) (node (lf 10805813401) (lf 1008913531129298998) (lf 945866977925742648) (lf 10805813401)) (node (lf 1614019) (lf 9150449837458353291292) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 122606687084582) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887652997286160605194) (lf 3162439) (lf 846767993437601804) (lf 9887652997286160605194)) (node (lf 25841543503883) (lf 7084234350616960499728) (lf 9002956978249003581520) (lf 25841543503883)) (node (lf 8781650092566125265038) (lf 136350717116456) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 114362027737100) (lf 16040943823) (lf 16040943823))) (node (node (lf 1243008891927830546) (lf 3178869) (lf 7674647256766074994708) (lf 1243008891927830546)) (node (lf 11216124835160998084624) (lf 1134986279256981520) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 103367511432038939215151126) (lf 102266258800686) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 1099000915765919782) (lf 2039929) (lf 2039929))) (node (node (lf 6107389979) (lf 981891931351760920) (lf 7453286339975785627690) (lf 6107389979)) (node (lf 103916399648939) (lf 864774698855563288) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980386013) (lf 113262583201856) (lf 16980386013) (lf 16980386013)) (node (lf 1007711) (lf 891820491177246788) (lf 1007711) (lf 1007711)))) (node (node (node (lf 9597689991) (lf 3309861) (lf 1099000919389798492) (lf 9597689991)) (node (lf 1315106069726691332) (lf 927848738507571264) (lf 7969876248729490063420) (lf 1315106069726691332)) (node (lf 12027736550504384708614) (lf 9150566931048665137180) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 1004400582565707784) (lf 16577781959) (lf 16577781959))) (node (node (lf 13892722831) (lf 3178833) (lf 107756703383564) (lf 13892722831)) (node (lf 8633913991695749628042) (lf 92368640737296) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026216531) (lf 8264925065921484406828) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255332403) (lf 860278798225293332) (lf 8255332403) (lf 8255332403))) (node (node (lf 1286293) (lf 3416479) (lf 8117450179329202356244) (lf 1286293)) (node (lf 12685041813) (lf 6420223625954293252120) (lf 12685041813) (lf 12685041813)) (node (lf 66526963769369) (lf 9150548926545760272430) (lf 66526963769369) (lf 66526963769369)) (node (lf 141303956283625) (lf 105015306289202) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51129505521677) (lf 1008913529384468508) (lf 7969930282029413957674) (lf 51129505521677)) (node (lf 33539064438813) (lf 9150548914451132366872) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555800657) (lf 9150593972437638709312) (lf 53332555800657) (lf 53332555800657)) (node (lf 1958111) (lf 990899676537126980) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 155655) (lf 1157563659344150720) (lf 936859779543466058) (lf 155655)) (node (lf 778273) (lf 1134999476013858856) (lf 7969930286427460468786) (lf 778273)) (node (lf 106115557073053) (lf 9150341751067296202780) (lf 106115557073053) (lf 106115557073053)) (node (lf 876647) (lf 15033303136) (lf 876647) (lf 876647))) (node (node (lf 92918464454789) (lf 3326259) (lf 936823494652919816) (lf 92918464454789)) (node (lf 1384489) (lf 963883583041880142) (lf 7969930296323065118788) (lf 1384489)) (node (lf 15772246155) (lf 7600842277067709333544) (lf 15772246155) (lf 15772246155)) (node (lf 7449960523) (lf 1044909887320743944) (lf 7449960523) (lf 7449960523))) (node (node (lf 936836693155233928) (lf 3539291) (lf 972886377069330444) (lf 936836693155233928)) (node (lf 131403384971431) (lf 9297942718657935556624) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443482323) (lf 9298023798844391161900) (lf 16443482323) (lf 16443482323)) (node (lf 139104933028083) (lf 972882532805312532) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1253401) (lf 864780748316999696) (lf 9003001981259928535060) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 9150359763266782461976) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357961242) (lf 136351656640566) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 107758515421240) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1597587) (lf 3178765) (lf 945870277333106768) (lf 1597587)) (node (lf 8191210140627507527822) (lf 927848737299611694) (lf 936856480001851448) (lf 8191210140627507527822)) (node (lf 4362575929) (lf 7084369465202851627036) (lf 4362575929) (lf 4362575929)) (node (lf 1990851) (lf 1008923971792142422) (lf 1990851) (lf 1990851))) (node (node (lf 5033517067) (lf 3375425) (lf 81367618715660) (lf 5033517067)) (node (lf 7046766601) (lf 123156241973344) (lf 9003002008747719229510) (lf 7046766601)) (node (lf 61028197556295) (lf 9150422822457658785832) (lf 61028197556295) (lf 61028197556295)) (node (lf 1925293) (lf 6375800844) (lf 1925293) (lf 1925293))) (node (node (lf 14161191059) (lf 3309923) (lf 1098997064119549964) (lf 14161191059)) (node (lf 7583686673) (lf 119856431841296) (lf 7583686673) (lf 7583686673)) (node (lf 990910679371776148) (lf 9298167914032467279916) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8121147447) (lf 1004411579695415334) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307280490633) (lf 878296495538143256) (lf 7969876236634862157862) (lf 119307280490633)) (node (lf 66524816023577) (lf 819738702581776408) (lf 66524816023577) (lf 66524816023577)) (node (lf 1567320846287716380) (lf 9298023806540972556346) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16980599005) (lf 134155384815672) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 107762072748165) (lf 3440925) (lf 1044950569250971730) (lf 107762072748165)) (node (lf 10805780625) (lf 13087752250) (lf 945870276460675128) (lf 10805780625)) (node (lf 1613893) (lf 119857237147676) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 122608834625599) (lf 1892455) (lf 1892455))) (node (node (lf 1140973579) (lf 3293511) (lf 801734195516096524) (lf 1140973579)) (node (lf 102816082665643) (lf 684626315713904656) (lf 9003002014245277368400) (lf 102816082665643)) (node (lf 53331750412305) (lf 8265123222106065813544) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040714415) (lf 122609640030220) (lf 16040714415) (lf 16040714415))) (node (node (lf 10268876947) (lf 3309941) (lf 909808493555810324) (lf 10268876947)) (node (lf 1378164162030911539) (lf 6715317487938654404632) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 119311441649815) (lf 8265006131814288850990) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926621122665) (lf 882810541734133802) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698127515) (lf 107212585173016) (lf 972870983906426922) (lf 14698127515)) (node (lf 138001394393259) (lf 117657945423896) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353181) (lf 12885819456) (lf 16980353181) (lf 16980353181)) (node (lf 2105595) (lf 909834883244310596) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208351879) (lf 3227943) (lf 909801896485683208) (lf 11208351879)) (node (lf 10846928735012546469894) (lf 107215269527616) (lf 7969903270327254335548) (lf 10846928735012546469894)) (node (lf 963883583311200390) (lf 1116978477548830748) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1908841) (lf 882780300131205128) (lf 1908841) (lf 1908841))) (node (node (lf 13892706439) (lf 3342673) (lf 115454224302092) (lf 13892706439)) (node (lf 3020251149) (lf 6715389541134645952528) (lf 3020251149) (lf 3020251149)) (node (lf 12470512451469747699730) (lf 6863008545114027376684) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662547) (lf 122605479067668) (lf 16443662547) (lf 16443662547))) (node (node (lf 1677910023) (lf 3383707) (lf 7969885233938512265236) (lf 1677910023)) (node (lf 12617924756) (lf 92369177608216) (lf 12617924756) (lf 12617924756)) (node (lf 16711885015) (lf 1116988373153480750) (lf 16711885015) (lf 16711885015)) (node (lf 1153058410315284712) (lf 1004410480989077554) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 51131384569869) (lf 774711505823563816) (lf 8117540263416377835562) (lf 51131384569869)) (node (lf 68723839311917) (lf 9150566928849641881624) (lf 68723839311917) (lf 68723839311917)) (node (lf 70925010313249) (lf 9298276011418640646208) (lf 70925010313249) (lf 70925010313249)) (node (lf 8658067577) (lf 1044957722250641476) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1138821) (lf 3260675) (lf 972888576092618815) (lf 1138821)) (node (lf 1319055) (lf 11544059948) (lf 9002983983354093436978) (lf 1319055)) (node (lf 16980091037) (lf 94568469331996) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 16912449648) (lf 1892581) (lf 1892581))) (node (node (lf 684626317392527492) (lf 3522871) (lf 7674692286165279014920) (lf 684626317392527492)) (node (lf 7046766631) (lf 113260637323342) (lf 7969939303522319876164) (lf 7046766631)) (node (lf 1712331) (lf 9297942731852075089960) (lf 1712331) (lf 1712331)) (node (lf 13355992209000575352874) (lf 105013292728332) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 114359947894920) (lf 3293533) (lf 945866977925742604) (lf 114359947894920)) (node (lf 1071961176664260750) (lf 7600878292670588829712) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443400341) (lf 123156845821996) (lf 16443400341) (lf 16443400341)) (node (lf 16980549875) (lf 1044957719029415956) (lf 16980549875) (lf 16980549875))) (node (node (lf 31337759285257) (lf 927831143100301328) (lf 9002812839971183280166) (lf 31337759285257)) (node (lf 1107989974220161190) (lf 95667712540696) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956933029675210) (lf 8043744286519220420662) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 111055640977464) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1409359877) (lf 3326221) (lf 1004421478118785104) (lf 1409359877)) (node (lf 4362346525) (lf 107214061568046) (lf 1098986069003108408) (lf 4362346525)) (node (lf 140750441922748) (lf 102265050841116) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876069) (lf 9150593986731289870426) (lf 1876069) (lf 1876069))) (node (node (lf 13624369291) (lf 3522881) (lf 909808493555515404) (lf 13624369291)) (node (lf 11342758024) (lf 136352529055856) (lf 9002947967751213940810) (lf 11342758024)) (node (lf 100949364644900102929432590) (lf 864783494948585512) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2072749) (lf 107758515421196) (lf 2072749) (lf 2072749))) (node (node (lf 14161240211) (lf 3309929) (lf 7674593213570546450452) (lf 14161240211)) (node (lf 4362444817) (lf 138548129792016) (lf 4362444817) (lf 4362444817)) (node (lf 1098999269854576788) (lf 6863008546213539004462) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16712130775) (lf 936839988334166054) (lf 16712130775) (lf 16712130775))) (node (node (lf 972865490711134356) (lf 864780748853870616) (lf 9002920926362240368678) (lf 972865490711134356)) (node (lf 11511308769138242289688) (lf 102264782405656) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 123709890977949) (lf 138550948364346) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050813) (lf 1004411581171810364) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 2617319431) (lf 3440927) (lf 990910678095855704) (lf 2617319431)) (node (lf 15100813457) (lf 1008913531397734458) (lf 1098992666072973368) (lf 15100813457)) (node (lf 1459221259480481796) (lf 138548935098396) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274535) (lf 134155384815679) (lf 7047274535) (lf 7047274535))) (node (node (lf 3154239499) (lf 3244363) (lf 972870983906312204) (lf 3154239499)) (node (lf 129205167038635) (lf 6862891436130552741904) (lf 129205167038635) (lf 129205167038635)) (node (lf 1513262256791076880) (lf 9298167911833444024360) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7584161873) (lf 120952655151116) (lf 7584161873) (lf 7584161873))) (node (node (lf 1220755) (lf 3424633) (lf 7305757411287486660628) (lf 1220755)) (node (lf 12282388627) (lf 7600761203478323494936) (lf 12282388627) (lf 12282388627)) (node (lf 8191327264458147414166) (lf 117659421818926) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528305946681) (lf 1004413778987139114) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698111115) (lf 878296495806578716) (lf 7674728333653995716650) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 138548666662936) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778331) (lf 8043708263219759530048) (lf 778331) (lf 778331)) (node (lf 2105535) (lf 936856481008582724) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13356032135) (lf 3162411) (lf 1098953083653816328) (lf 13356032135)) (node (lf 100617059377319) (lf 13826023502) (lf 8560226102284798001212) (lf 100617059377319)) (node (lf 1663051) (lf 6715389554328785485864) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040680) (lf 909832137216704520) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9346855575561) (lf 3277139) (lf 134148203675660) (lf 9346855575561)) (node (lf 368653) (lf 8043555114444149587984) (lf 368653) (lf 368653)) (node (lf 14430134419) (lf 7896026213243641315372) (lf 14430134419) (lf 14430134419)) (node (lf 16846315731) (lf 882786897200971796) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838659603) (lf 3506559) (lf 7748542319452104507412) (lf 5838659603)) (node (lf 134153036513428) (lf 9150341748868272947224) (lf 134153036513428) (lf 134153036513428)) (node (lf 16711950553) (lf 837769593765707830) (lf 16711950553) (lf 16711950553)) (node (lf 1153058410180968664) (lf 936853737799548978) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 85837127663781805736280076) (lf 878301994170105896) (lf 945853783786061874) (lf 85837127663781805736280076)) (node (lf 12953559227) (lf 9298167903037351002136) (lf 12953559227) (lf 12953559227)) (node (lf 106390194929471083827036192) (lf 13825343566) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658034801) (lf 909835989198389318) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1138823) (lf 3326211) (lf 990902975072010314) (lf 1138823)) (node (lf 1269903) (lf 981891932693938220) (lf 909830483788398648) (lf 1269903)) (node (lf 516155) (lf 9150359765465805717532) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 9298122896727891165262) (lf 1876131) (lf 1876131))) (node (node (lf 756688309946753156) (lf 3326265) (lf 7969930263337716285448) (lf 756688309946753156)) (node (lf 31338833174537) (lf 981902379597906006) (lf 7969903275824812474438) (lf 31338833174537)) (node (lf 1712325) (lf 8264961092519480180776) (lf 1712325) (lf 1712325)) (node (lf 1925291) (lf 91265840758796) (lf 1925291) (lf 1925291))) (node (node (lf 5570207763) (lf 3408225) (lf 972891874627551244) (lf 5570207763)) (node (lf 4362461229) (lf 102264245534736) (lf 4362461229) (lf 4362461229)) (node (lf 16443449541) (lf 9150512896649229615148) (lf 16443449541) (lf 16443449541)) (node (lf 16980582645) (lf 860285396503117862) (lf 16980582645) (lf 16980582645))) (node (node (lf 84626873552489231146975240) (lf 1008895936393117712) (lf 909818389160460326) (lf 84626873552489231146975240)) (node (lf 35737953558569) (lf 783709905562746904) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956382669815962) (lf 9150593966940080570422) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889558109) (lf 114355585286200) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 106501) (lf 3293461) (lf 1044949475577888848) (lf 106501)) (node (lf 6509830169) (lf 878307492667850806) (lf 972886377069330488) (lf 6509830169)) (node (lf 565315) (lf 105563585773596) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 9298276029010826690656) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957921293) (lf 3227973) (lf 990873288056143884) (lf 24740957921293)) (node (lf 127554691580040) (lf 6198790635077291409424) (lf 8117540281008563880010) (lf 127554691580040)) (node (lf 113813078204559) (lf 117659019165736) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 122608834625548) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944596496403) (lf 3285391) (lf 7453250299084138692628) (lf 15944596496403)) (node (lf 7583834153) (lf 9150548910053085855760) (lf 7583834153) (lf 7583834153)) (node (lf 48934106488855) (lf 8264961095818015064110) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 1004421475300212774) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 927848735823216664) (lf 9002947947960004640806) (lf 1269787)) (node (lf 67623924949035) (lf 105563317338136) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832853149) (lf 9298167921729048674362) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345000124) (lf 1004418178241675324) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2617434119) (lf 3178789) (lf 1098997069152944216) (lf 2617434119)) (node (lf 1400995) (lf 1135014320964337722) (lf 1044953867785797688) (lf 1400995)) (node (lf 47834057990151) (lf 8043744272225569259548) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257863) (lf 1004384089891045384) (lf 15638257863) (lf 15638257863))) (node (node (lf 5301985295) (lf 3359055) (lf 936846584397053964) (lf 5301985295)) (node (lf 6862972516324592599178) (lf 6346436645261274316816) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123709085573265) (lf 6715398563727063498796) (lf 123709085573265) (lf 123709085573265)) (node (lf 8255348851) (lf 127558314950668) (lf 8255348851) (lf 8255348851))) (node (node (lf 10268876933) (lf 3187075) (lf 7969840197942238478356) (lf 10268876933)) (node (lf 16308920467) (lf 702645112269930520) (lf 16308920467) (lf 16308920467)) (node (lf 1777753) (lf 136351119769646) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950812216) (lf 1004421475568648234) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 33537051025429) (lf 13087506460) (lf 7748542331546732412970) (lf 33537051025429)) (node (lf 1548349) (lf 9150512885654113337368) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 8043744292016778559552) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 972885284470063172) (lf 2056383) (lf 2056383)))) (node (node (node (lf 79790579942186610048679940) (lf 3359023) (lf 7674593206973476683784) (lf 79790579942186610048679940)) (node (lf 127005875314855) (lf 15033720928) (lf 8560262131081817030716) (lf 127005875314855)) (node (lf 12175328513094792527882) (lf 8264916056523206393896) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136904835899561) (lf 1004417075240370184) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1140957193) (lf 3424599) (lf 936852081955274764) (lf 1140957193)) (node (lf 1433647) (lf 9297933711458680799248) (lf 1433647) (lf 1433647)) (node (lf 133605361377491) (lf 102266124582956) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007157) (lf 909808493555867668) (lf 2007157) (lf 2007157))) (node (node (lf 12282175639) (lf 878287698908119056) (lf 7748569341049868779540) (lf 12282175639)) (node (lf 31339772796951) (lf 6862963498122637312024) (lf 31339772796951) (lf 31339772796951)) (node (lf 1117015867454570648) (lf 864791191529979958) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8389615675) (lf 1004418177570586674) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730837) (lf 11275624488) (lf 7674728338052042227762) (lf 121508719730837)) (node (lf 12685107373) (lf 6346436651858344083484) (lf 12685107373) (lf 12685107373)) (node (lf 8302034753247350751392) (lf 123159664394326) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 8657969217) (lf 1004418178912763974) (lf 8657969217) (lf 8657969217)))))) (node (node (node (node (node (lf 90117) (lf 17249018081) (lf 1044957722384859206) (lf 90117)) (node (lf 990895282651873428) (lf 92369916395560) (lf 7748542335944778924082) (lf 990895282651873428)) (node (lf 12953559213) (lf 92369446043676) (lf 12953559213) (lf 12953559213)) (node (lf 876645) (lf 14630649946) (lf 876645) (lf 876645))) (node (node (lf 92918464454791) (lf 3227955) (lf 7674647250169005228040) (lf 92918464454791)) (node (lf 8486285992611741450374) (lf 16644333688) (lf 7674755369545411149892) (lf 8486285992611741450374)) (node (lf 13893197963) (lf 6862972514117985091624) (lf 13893197963) (lf 13893197963)) (node (lf 136355080093864) (lf 990896930509520904) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 114908697059465) (lf 3359067) (lf 909835981346619404) (lf 114908697059465)) (node (lf 61026049777679) (lf 8264925050528321617936) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443449555) (lf 8265006130714777223212) (lf 16443449555) (lf 16443449555)) (node (lf 1675405039932162148) (lf 936830092729516052) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 14429642887) (lf 878301992559493136) (lf 9002956945263654748180) (lf 14429642887)) (node (lf 65424633258023) (lf 8043555118842196099096) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398212635) (lf 119858981978166) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599003) (lf 1099000916571226162) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1335435) (lf 3260681) (lf 1099000918181838922) (lf 1335435)) (node (lf 1826967) (lf 878307492130979886) (lf 1044938474622779448) (lf 1826967)) (node (lf 1564855) (lf 783712104586002460) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 8265123247394833252438) (lf 1990891) (lf 1990891))) (node (node (lf 5033271307) (lf 3522875) (lf 747678904554258444) (lf 5033271307)) (node (lf 860201) (lf 1008926176385433690) (lf 9002947965552190685254) (lf 860201)) (node (lf 44535523139655) (lf 102265856147496) (lf 44535523139655) (lf 44535523139655)) (node (lf 15772246187) (lf 97862910623756) (lf 15772246187) (lf 15772246187))) (node (node (lf 10134659219) (lf 3539297) (lf 990907372917112844) (lf 10134659219)) (node (lf 7583686697) (lf 9298023783451228373008) (lf 7583686697) (lf 7583686697)) (node (lf 16443482261) (lf 9298140892434703007788) (lf 16443482261) (lf 16443482261)) (node (lf 2072821) (lf 882810541465698342) (lf 2072821) (lf 2072821))) (node (node (lf 84122774184073) (lf 1134996725959720976) (lf 7674692302657953431590) (lf 84122774184073)) (node (lf 66524279136281) (lf 100065759117336) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057693) (lf 8265006138411358617658) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227422780) (lf 122610311200824) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 10000343173) (lf 3522841) (lf 972892981051457618) (lf 10000343173)) (node (lf 10805813393) (lf 107214598438966) (lf 972888576092618808) (lf 10805813393)) (node (lf 1630403) (lf 9298023790048298139676) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 105014501302310) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887652997285959254020) (lf 3211591) (lf 909818389160312844) (lf 9887652997285959254020)) (node (lf 32438747488267) (lf 83572547584016) (lf 8117540284307098763344) (lf 32438747488267)) (node (lf 8781650092016033906830) (lf 138549740404776) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 114355585286156) (lf 16040943791) (lf 16040943791))) (node (node (lf 1243006692703223812) (lf 3195253) (lf 7969795161945964691476) (lf 1243006692703223812)) (node (lf 1466419) (lf 6198808653873847435288) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 837765195719196718) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393833) (lf 860285396771553322) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537361555) (lf 1008895936929988632) (lf 882798990016839722) (lf 10537361555)) (node (lf 103916399648923) (lf 9150449835259330035736) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101304989) (lf 117660629778496) (lf 15101304989) (lf 15101304989)) (node (lf 974959) (lf 891820484734795844) (lf 974959) (lf 974959)))) (node (node (node (lf 10134560903) (lf 3326245) (lf 1099005867393450088) (lf 10134560903)) (node (lf 160535408869380) (lf 1008911880586788928) (lf 7674737350748855124028) (lf 160535408869380)) (node (lf 98531217821735768159698950) (lf 1008892085954936860) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 105012487716872) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222795) (lf 3211601) (lf 108856349229068) (lf 11745222795)) (node (lf 1417261) (lf 756683909751963664) (lf 1417261) (lf 1417261)) (node (lf 50033618214931) (lf 783720900679024684) (lf 50033618214931) (lf 50033618214931)) (node (lf 7718199347) (lf 1004393986301149204) (lf 7718199347) (lf 7718199347))) (node (node (lf 1220741) (lf 3506557) (lf 7453376399873705295892) (lf 1220741)) (node (lf 16443220147) (lf 6715371531134182948888) (lf 16443220147) (lf 16443220147)) (node (lf 1549304248956297302) (lf 8265123225404600696878) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 136905641238745) (lf 122607492333618) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 33537050976269) (lf 107212853608476) (lf 8117504234619358806058) (lf 33537050976269)) (node (lf 68723570860077) (lf 9298122867041077215256) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010313305) (lf 9298167925027583557696) (lf 70925010313305) (lf 70925010313305)) (node (lf 1958079) (lf 1004423676336767044) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 155659) (lf 3162371) (lf 1004417079669555274) (lf 155659)) (node (lf 86441664369572614215221262) (lf 1135014319756378152) (lf 8560226096787239862322) (lf 86441664369572614215221262)) (node (lf 139101174472877) (lf 9297915703657241051164) (lf 139101174472877) (lf 139101174472877)) (node (lf 942183) (lf 136354475212896) (lf 942183) (lf 942183))) (node (node (lf 92919001325701) (lf 3359031) (lf 972852292208754696) (lf 92919001325701)) (node (lf 335911) (lf 981897981551394894) (lf 8117504248913009967172) (lf 335911)) (node (lf 129207314800843) (lf 8264925063722461151272) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960491) (lf 1044957718224109576) (lf 7449960491) (lf 7449960491))) (node (node (lf 114358941237384) (lf 3178845) (lf 990900775847247884) (lf 114358941237384)) (node (lf 131403384971407) (lf 6863008529720864587792) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832787605) (lf 113261241024556) (lf 14832787605) (lf 14832787605)) (node (lf 16712114419) (lf 1004421474092253204) (lf 16712114419) (lf 16712114419))) (node (node (lf 31337759301653) (lf 878307490117713936) (lf 765703199876530214) (lf 31337759301653)) (node (lf 100617327796375) (lf 9297933715856727310360) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357895706) (lf 138550679928886) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 122608700391480) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 7158066364012550996100) (lf 3244301) (lf 1004418179583852624) (lf 7158066364012550996100)) (node (lf 1318945) (lf 963877534318641198) (lf 945863679390810168) (lf 1318945)) (node (lf 96718788228421268288241696) (lf 100066027552796) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990819) (lf 9298167937122211463254) (lf 1990819) (lf 1990819))) (node (node (lf 11476787339) (lf 3408193) (lf 846758097832804364) (lf 11476787339)) (node (lf 7046897705) (lf 123158389456992) (lf 7748569370736682729546) (lf 7046897705)) (node (lf 43435743043599) (lf 9297996775047603634216) (lf 43435743043599) (lf 43435743043599)) (node (lf 2072805) (lf 14965735436) (lf 2072805) (lf 2072805))) (node (node (lf 12013723795) (lf 3342691) (lf 1098999263142838284) (lf 12013723795)) (node (lf 4362444841) (lf 123154966773776) (lf 4362444841) (lf 4362444841)) (node (lf 1098999269854691476) (lf 1116987273641852972) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7986667575) (lf 909832139229970470) (lf 7986667575) (lf 7986667575))) (node (node (lf 119307817394313) (lf 878297595049787416) (lf 7674737338654227218470) (lf 119307817394313)) (node (lf 66524279021593) (lf 9150404799263056248856) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101305051) (lf 123157785346106) (lf 15101305051) (lf 15101305051)) (node (lf 16980598973) (lf 882810542942093372) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1105927) (lf 3490077) (lf 1044957723190165586) (lf 1105927)) (node (lf 12953329817) (lf 927848738104918074) (lf 972891874627551288) (lf 12953329817)) (node (lf 178127595151426) (lf 123155772080156) (lf 178127595151426) (lf 178127595151426)) (node (lf 7449944167) (lf 122609103093823) (lf 7449944167) (lf 7449944167))) (node (node (lf 1140973575) (lf 3342663) (lf 93462246801420) (lf 1140973575)) (node (lf 96218878664843) (lf 9150269686876188377104) (lf 9003056057440805912656) (lf 96218878664843)) (node (lf 62127843434513) (lf 9298140890235679752232) (lf 62127843434513) (lf 62127843434513)) (node (lf 1076488969238724782) (lf 118760074313740) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10268876947) (lf 3342709) (lf 936830091722686484) (lf 10268876947)) (node (lf 1378164161762451474) (lf 6862891440528599253016) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 135804116164807) (lf 864786793483468846) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926621122617) (lf 882798991828877354) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12550627475) (lf 1116999920173121560) (lf 7674692304856976687146) (lf 12550627475)) (node (lf 102816351084699) (lf 123155503644696) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353181) (lf 136352327729216) (lf 16980353181) (lf 16980353181)) (node (lf 2105591) (lf 1004413780731969604) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355835527) (lf 3260711) (lf 936823494652559368) (lf 13355835527)) (node (lf 10847144912193109426215) (lf 1116999922857476160) (lf 7748569363040101335100) (lf 10847144912193109426215)) (node (lf 1035941177349128326) (lf 1134992876326748188) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642341) (lf 1004410478170505224) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13892968591) (lf 3162451) (lf 118753161838604) (lf 13892968591)) (node (lf 4094009387) (lf 6862963493724590800912) (lf 4094009387) (lf 4094009387)) (node (lf 12470512453668770955282) (lf 7084369473998944649260) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443662515) (lf 846758098034458644) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691192343) (lf 3408255) (lf 8117459186528457113620) (lf 3691192343)) (node (lf 16376103090) (lf 8043537104443686584344) (lf 16376103090) (lf 16376103090)) (node (lf 14564384921) (lf 1135002771931398190) (lf 14564384921) (lf 14564384921)) (node (lf 1153058410315284696) (lf 891817741525762098) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85835946946058649289785356) (lf 878296496611885096) (lf 8560262121186212380714) (lf 85835946946058649289785356)) (node (lf 68723839311901) (lf 9298140881439586730008) (lf 68723839311901) (lf 68723839311901)) (node (lf 106390194929471084095537232) (lf 117661569302606) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658067569) (lf 1098986074036666436) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 972888583004946506) (lf 1204357)) (node (lf 1564833) (lf 11543273516) (lf 9003001997752602951730) (lf 1564833)) (node (lf 9298023808194401632412) (lf 8043555121041219354652) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1925349) (lf 138555109113976) (lf 1925349) (lf 1925349))) (node (node (lf 756683911430455428) (lf 3178809) (lf 7674728314962298044424) (lf 756683911430455428)) (node (lf 3825541159) (lf 113262784806990) (lf 8117540277710028996676) (lf 3825541159)) (node (lf 1663173) (lf 6863008542915004121128) (lf 1663173) (lf 1663173)) (node (lf 1958123) (lf 81370235961356) (lf 1958123) (lf 1958123))) (node (node (lf 1204243) (lf 3342685) (lf 972888576092618764) (lf 1204243)) (node (lf 1071961176664227982) (lf 819734304535265296) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832836805) (lf 11543642156) (lf 14832836805) (lf 14832836805)) (node (lf 2007283) (lf 1098983322371915796) (lf 2007283) (lf 2007283))) (node (node (lf 48929945329673) (lf 927848735286345744) (lf 846767993437749286) (lf 48929945329673)) (node (lf 1107989974220161174) (lf 7600842268271616311320) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8191345281055680184474) (lf 8265123229802647207990) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 111057050353720) (lf 2072701) (lf 2072701)))) (node (node (node (lf 73733) (lf 3178773) (lf 990906280049344592) (lf 73733)) (node (lf 6509830173) (lf 1116999921649516590) (lf 909835981346619448) (lf 6509830173)) (node (lf 1153027620231151776) (lf 8264979100320919928860) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852597349) (lf 9298276025712291807322) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 3547567) (lf 936830091722391564) (lf 13624500363)) (node (lf 15570641062) (lf 138551552344176) (lf 7969939306820854759498) (lf 15570641062)) (node (lf 100949364644899552838074382) (lf 9150449844055423057960) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 138554170441900) (lf 122608700391436) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 14161436819) (lf 3342697) (lf 7969741118750436147220) (lf 14161436819)) (node (lf 7583834157) (lf 8043708236831480463376) (lf 7583834157) (lf 7583834157)) (node (lf 1761367) (lf 7084369475098456277038) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 945860936248999974) (lf 16712130743) (lf 16712130743))) (node (node (lf 972861642219094152) (lf 878307490654584856) (lf 7748569350945473429542) (lf 972861642219094152)) (node (lf 1531963) (lf 837753101091291160) (lf 1531963) (lf 1531963)) (node (lf 1810651) (lf 8043744288718243676218) (lf 1810651) (lf 1810651)) (node (lf 16980549853) (lf 1004413780195098684) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 4764803079) (lf 3473695) (lf 1004423677678944344) (lf 4764803079)) (node (lf 15101075617) (lf 102265521045562) (lf 972892974139195448) (lf 15101075617)) (node (lf 1459221259480481796) (lf 7896134290838605381660) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 6912794663) (lf 105012487356424) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301723147) (lf 3260747) (lf 1044928579017981964) (lf 5301723147)) (node (lf 129204227498123) (lf 7084252365015470014480) (lf 129204227498123) (lf 129204227498123)) (node (lf 1513271052884099088) (lf 1116985074618597416) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 13577380161132323209296) (lf 122610311200780) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10537345173) (lf 3449251) (lf 7453331363877431509012) (lf 10537345173)) (node (lf 16308953267) (lf 7895909108658213191704) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061571222) (lf 119858445107246) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926621024313) (lf 936853737262678058) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14698373275) (lf 878297595318222876) (lf 7969876238833885413418) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 7896134288639582126104) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778327) (lf 8265069192104676802624) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 1004417079266902084) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7305658333200028598407) (lf 3195179) (lf 6272559592575707807752) (lf 7305658333200028598407)) (node (lf 96218610196615) (lf 14362894422) (lf 9002947960054632546364) (lf 96218610196615)) (node (lf 58829979639883) (lf 6862963506918730334248) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196222757368004648) (lf 1004413776705437704) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1140973581) (lf 3293523) (lf 882808885621522444) (lf 1140973581)) (node (lf 4094009357) (lf 8264916043329066860560) (lf 4094009357) (lf 4094009357)) (node (lf 16309248211) (lf 8043600165833586163756) (lf 16309248211) (lf 16309248211)) (node (lf 16846315699) (lf 1004410478975811604) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838921751) (lf 3539327) (lf 7969903248337021779988) (lf 5838921751)) (node (lf 16376103060) (lf 9297915701458217795608) (lf 16376103060) (lf 16376103060)) (node (lf 15101272217) (lf 9150422830154240180278) (lf 15101272217) (lf 15101272217)) (node (lf 2056315) (lf 936846585403932722) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230805) (lf 878304193193394216) (lf 1098976173398360114) (lf 121506572230805)) (node (lf 106115557187757) (lf 1116976278525575192) (lf 106115557187757) (lf 106115557187757)) (node (lf 141302345441489) (lf 136353267253326) (lf 141302345441489) (lf 141302345441489)) (node (lf 8658034785) (lf 1004413780866187334) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1004423676739420234) (lf 1204359)) (node (lf 1564827) (lf 1008913530458210348) (lf 936852081955274808) (lf 1564827)) (node (lf 516151) (lf 9297933718055750565916) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 8265123242996786741326) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3359035) (lf 8117504215927661133832) (lf 1138699)) (node (lf 57728185999399) (lf 1008923977362178134) (lf 9002920943954426413126) (lf 57728185999399)) (node (lf 1810641) (lf 819747498674798632) (lf 1810641) (lf 1810641)) (node (lf 16040943819) (lf 122606686879756) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570224147) (lf 3440993) (lf 990906273405468684) (lf 5570224147)) (node (lf 3154485265) (lf 837748703044780048) (lf 3154485265) (lf 3154485265)) (node (lf 14564237461) (lf 8265105209906579554348) (lf 14564237461) (lf 14564237461)) (node (lf 16712114405) (lf 1004400584578973734) (lf 16712114405) (lf 16712114405))) (node (node (lf 84628054144109948558278664) (lf 1008913528579162128) (lf 936839987327336486) (lf 84628054144109948558278664)) (node (lf 35737953558553) (lf 9150368770466037219352) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 1116992771199991862) (lf 1810525) (lf 1810525)) (node (lf 68727329235005) (lf 122609505796152) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4630618117) (lf 3326229) (lf 1044949469739343952) (lf 4630618117)) (node (lf 4362346513) (lf 13087719478) (lf 990900775847247928) (lf 4362346513)) (node (lf 581699) (lf 7600923335263932383260) (lf 581699) (lf 581699)) (node (lf 958565) (lf 1135043453861691504) (lf 958565) (lf 958565))) (node (node (lf 80999653353768227677749252) (lf 3260741) (lf 1098959680723648524) (lf 80999653353768227677749252)) (node (lf 15570641032) (lf 6346364587667236257808) (lf 9002983996548232970314) (lf 15570641032)) (node (lf 8781650092566125297862) (lf 119858042454056) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449960527) (lf 111063492804620) (lf 7449960527) (lf 7449960527))) (node (node (lf 15944596496389) (lf 3457393) (lf 7674611227969055965204) (lf 15944596496389)) (node (lf 7583637521) (lf 1008885488885170192) (lf 7583637521) (lf 7583637521)) (node (lf 65426781003847) (lf 819750797209681966) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781943) (lf 990896932522786854) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959660571) (lf 963859940656201752) (lf 7969939287029645459494) (lf 3959660571)) (node (lf 94905178124558541550665770) (lf 7896071238244798824472) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843421) (lf 1116994970223247418) (lf 1843421) (lf 1843421)) (node (lf 1056863) (lf 972882535489667132) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4764917767) (lf 3195173) (lf 1099000919121363032) (lf 4764917767)) (node (lf 1466531) (lf 12886237248) (lf 1098997064119550008) (lf 1466531)) (node (lf 12027736550504854511682) (lf 8265105201110486532124) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257831) (lf 1004393985495842824) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956875) (lf 3457359) (lf 972875381952888844) (lf 9731956875)) (node (lf 8633913991695816810658) (lf 6420223621556246741008) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15101206673) (lf 6862972516317008347180) (lf 15101206673) (lf 15101206673)) (node (lf 7852679251) (lf 134153237331980) (lf 7852679251) (lf 7852679251))) (node (node (lf 1253525) (lf 3219847) (lf 8117414150532183326740) (lf 1253525)) (node (lf 133603213631667) (lf 9150287705672744402968) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526963769431) (lf 138550143057966) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445145505848) (lf 1004423674591936554) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 51129237069845) (lf 927848736091652124) (lf 7969903260431649685546) (lf 51129237069845)) (node (lf 35738222026797) (lf 8043744270026546003992) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827031) (lf 8265105220901695832128) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 972885278027612228) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9740061023700435124228) (lf 3211569) (lf 7969741112153366380552) (lf 9740061023700435124228)) (node (lf 100617059360903) (lf 15033983072) (lf 9002983988851651575868) (lf 100617059360903)) (node (lf 12175328519691862294538) (lf 774711502401011752) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136355080093924) (lf 945860934235734024) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 44531361882121) (lf 3490135) (lf 972880879511109644) (lf 44531361882121)) (node (lf 3154468903) (lf 6715398548333900709904) (lf 3154468903) (lf 3154468903)) (node (lf 120410953375891) (lf 837764096207568940) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867123) (lf 909808494965243924) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429659287) (lf 756694357259911184) (lf 7969930269934786052116) (lf 14429659287)) (node (lf 65424767508531) (lf 7084324427007554584600) (lf 65424767508531) (lf 65424767508531)) (node (lf 1794139) (lf 9150449851752004452406) (lf 1794139) (lf 1794139)) (node (lf 8255266907) (lf 972882534818578482) (lf 8255266907) (lf 8255266907))) (node (node (lf 846764701413228692) (lf 13087604776) (lf 7969876243231931924530) (lf 846764701413228692)) (node (lf 12685107357) (lf 6420223628153316507676) (lf 12685107357) (lf 12685107357)) (node (lf 9445746397716005191840) (lf 14362214486) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8657838145) (lf 1004421477447696454) (lf 8657838145) (lf 8657838145)))))) (node (node (node (node (node (lf 155653) (lf 17249018049) (lf 1099000917913403462) (lf 155653)) (node (lf 990895282853224596) (lf 107213658914856) (lf 9002920932959310135346) (lf 990895282853224596)) (node (lf 12953559197) (lf 8264898035527627112476) (lf 12953559197) (lf 12953559197)) (node (lf 942181) (lf 136354072559706) (lf 942181) (lf 942181))) (node (node (lf 92919001325703) (lf 3277107) (lf 9002812823478508863496) (lf 92919001325703)) (node (lf 8486322021408760414342) (lf 16644595832) (lf 7969903274725300846660) (lf 8486322021408760414342)) (node (lf 15772377291) (lf 7084333443002902364200) (lf 15772377291) (lf 15772377291)) (node (lf 136355080077480) (lf 1004423672310235144) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 114909770817673) (lf 3391835) (lf 936857579513495564) (lf 114909770817673)) (node (lf 91277957943849737030778894) (lf 783705507516235792) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564352149) (lf 864785693971841068) (lf 14564352149) (lf 14564352149)) (node (lf 1675407238955417700) (lf 1004417076045676564) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 14429905047) (lf 837759150552727568) (lf 8117540251321749930004) (lf 14429905047)) (node (lf 93696104730989123407855638) (lf 8264916047727113371672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626072694859) (lf 123157516910646) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980598971) (lf 105015977410616) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597579) (lf 3293449) (lf 945870276460675135) (lf 1597579)) (node (lf 1564815) (lf 11678277678) (lf 1098981670956531768) (lf 1564815)) (node (lf 1564847) (lf 9150368772665060474908) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 9150566962934502342742) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 3326269) (lf 765693303332175884) (lf 2885804043)) (node (lf 3825541129) (lf 1117012567442522202) (lf 7969939304621831503942) (lf 3825541129)) (node (lf 61028331806791) (lf 8264979106917989695528) (lf 61028331806791) (lf 61028331806791)) (node (lf 2072811) (lf 122607492284428) (lf 2072811) (lf 2072811))) (node (node (lf 10403094675) (lf 3162467) (lf 1098993765584617484) (lf 10403094675)) (node (lf 4362461201) (lf 113259361976336) (lf 4362461201) (lf 4362461201)) (node (lf 16443285653) (lf 1008900882047959084) (lf 16443285653) (lf 16443285653)) (node (lf 2007269) (lf 882796792805621798) (lf 2007269) (lf 2007269))) (node (node (lf 119307280507017) (lf 1135014318145765392) (lf 7969840207837843128358) (lf 119307280507017)) (node (lf 35737953443865) (lf 8043600154838469885976) (lf 35737953443865) (lf 35737953443865)) (node (lf 1567320846489067610) (lf 864793390553235514) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 14020102025498824769596) (lf 127558314950712) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 1004421478253002834) (lf 13221568645)) (node (lf 12953329821) (lf 1116999922186387510) (lf 990902974870536248) (lf 12953329821)) (node (lf 1663171) (lf 113260167282716) (lf 1663171) (lf 1663171)) (node (lf 2007269) (lf 122608700391487) (lf 2007269) (lf 2007269))) (node (node (lf 9887652997286160605188) (lf 3227975) (lf 936839987327189004) (lf 9887652997286160605188)) (node (lf 10994736874783114616842) (lf 7895891089861657165840) (lf 8560262142076933308496) (lf 10994736874783114616842)) (node (lf 1712209) (lf 8265105207707556298792) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 122609505796108) (lf 16040911055) (lf 16040911055))) (node (node (lf 1243008891726479364) (lf 3228021) (lf 8117369114535909539860) (lf 1243008891726479364)) (node (lf 32439284424723) (lf 6346382606463792283672) (lf 32439284424723) (lf 32439284424723)) (node (lf 119311441748167) (lf 9150422825756193669166) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393785) (lf 1004400584847409194) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10537361547) (lf 1008913529116033048) (lf 909820588183715882) (lf 10537361547)) (node (lf 138001394393267) (lf 9298023787849274884120) (lf 138001394393267) (lf 138001394393267)) (node (lf 2072797) (lf 119859653066816) (lf 2072797) (lf 2072797)) (node (lf 974943) (lf 1004411581708681284) (lf 974943) (lf 974943)))) (node (node (node (lf 11208302727) (lf 3162407) (lf 666607512983797768) (lf 11208302727)) (node (lf 160535408902148) (lf 1008913531800387648) (lf 7674755365147364638780) (lf 160535408902148)) (node (lf 127008023109831) (lf 9150593952646429409308) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 122604673761288) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892706443) (lf 3244369) (lf 111055640920076) (lf 13892706443)) (node (lf 368683) (lf 9150341744470226436112) (lf 368683) (lf 368683)) (node (lf 12470512453668972421186) (lf 9150368781461153497132) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577896691) (lf 1004400583371014164) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 3539325) (lf 7674737328758622568468) (lf 1237015)) (node (lf 16443138197) (lf 6862945483724127797272) (lf 16443138197) (lf 16443138197)) (node (lf 1549291054346977304) (lf 1008901981559586862) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 141303956185305) (lf 1004406082942500914) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 51129237020685) (lf 1116999920441557020) (lf 8560226092389193351210) (lf 51129237020685)) (node (lf 68723570860061) (lf 8265123213309972791320) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555800609) (lf 1116998268758130752) (lf 53332555800609) (lf 53332555800609)) (node (lf 9445859000902036996286) (lf 1044942878508122180) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 9518817189505810874372) (lf 3187075) (lf 945866978798223434) (lf 9518817189505810874372)) (node (lf 1319067) (lf 878304193461829676) (lf 9002947954557074407474) (lf 1319067)) (node (lf 12684992669) (lf 6420241642551826022428) (lf 12684992669) (lf 12684992669)) (node (lf 942187) (lf 138553498501216) (lf 942187) (lf 942187))) (node (node (lf 92919001391241) (lf 3424567) (lf 1044909887320424456) (lf 92919001391241)) (node (lf 3825541159) (lf 1008919577168183374) (lf 8560226106682844512324) (lf 3825541159)) (node (lf 8634058124478159274122) (lf 783718701655769128) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255266891) (lf 1098983321566609416) (lf 8255266891) (lf 8255266891))) (node (node (lf 114359947894926) (lf 3244381) (lf 1098987168514752524) (lf 114359947894926)) (node (lf 855780147877691534) (lf 7084369458605781860368) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443400389) (lf 117659287601196) (lf 16443400389) (lf 16443400389)) (node (lf 16712114419) (lf 1004423673115541524) (lf 16712114419) (lf 16712114419))) (node (node (lf 31338296188949) (lf 10939924496) (lf 7453250308979743342630) (lf 31338296188949)) (node (lf 135801968418983) (lf 6862972505321892069400) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139091) (lf 927841586313281590) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250171) (lf 108864469516344) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1089541) (lf 3260685) (lf 972891874627551295) (lf 1089541)) (node (lf 2214830105) (lf 981891932828155950) (lf 972885277557686328) (lf 2214830105)) (node (lf 141300197728417) (lf 819740901605031964) (lf 141300197728417) (lf 141300197728417)) (node (lf 1597603) (lf 1117010363386036310) (lf 1597603) (lf 1597603))) (node (node (lf 13624270987) (lf 3440961) (lf 882786895388639244) (lf 13624270987)) (node (lf 7046766601) (lf 1117015865977405536) (lf 7969930299621600002122) (lf 7046766601)) (node (lf 61028197523471) (lf 105564391079976) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980418733) (lf 103360468844556) (lf 16980418733) (lf 16980418733))) (node (node (lf 14161207443) (lf 3178857) (lf 1099005860212703244) (lf 14161207443)) (node (lf 3020234769) (lf 9664593936) (lf 3020234769) (lf 3020234769)) (node (lf 1098997070428668052) (lf 1135001672419770412) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16712130803) (lf 1004413778718703654) (lf 16712130803) (lf 16712130803))) (node (node (lf 720660063086346376) (lf 878301993096364056) (lf 7969885243834116915238) (lf 720660063086346376)) (node (lf 11511308769138242404392) (lf 9297978751853001097240) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 15101305051) (lf 12483166266) (lf 15101305051) (lf 15101305051)) (node (lf 17249050869) (lf 882808887433527356) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1006706695) (lf 3522845) (lf 1098993770618060882) (lf 1006706695)) (node (lf 15100813465) (lf 963877535123947578) (lf 990906273405468728) (lf 15100813465)) (node (lf 178125514752004) (lf 10469900316) (lf 178125514752004) (lf 178125514752004)) (node (lf 7986815079) (lf 122609640030271) (lf 7986815079) (lf 7986815079))) (node (node (lf 3154255887) (lf 3162443) (lf 846770192460890124) (lf 3154255887)) (node (lf 129204361732267) (lf 6420169578360718196752) (lf 8560262143176444936274) (lf 129204361732267)) (node (lf 62128917192721) (lf 1008898683024703528) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211049) (lf 118753631862796) (lf 7584211049) (lf 7584211049))) (node (node (lf 10537312403) (lf 3252619) (lf 945837291111645204) (lf 10537312403)) (node (lf 1378164162030886930) (lf 7084252369413516525592) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 118211661586583) (lf 9150449847353957941294) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306077785) (lf 1004410480452206634) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698111123) (lf 1135014318682636312) (lf 7969840210036866383914) (lf 14698111123)) (node (lf 138001260109995) (lf 10201464856) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826911) (lf 138551351017536) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 936856480001851455) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208417415) (lf 3309863) (lf 945830694041518088) (lf 11208417415)) (node (lf 10847144907794660253702) (lf 1135012667535679552) (lf 7969930291925018607676) (lf 10847144907794660253702)) (node (lf 1035945575395639430) (lf 9298275991627431346204) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642281) (lf 891817738707189768) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7600842263877932630150) (lf 3195219) (lf 120952453529612) (lf 7600842263877932630150)) (node (lf 3020251149) (lf 7084324422609508073488) (lf 3020251149) (lf 3020251149)) (node (lf 14698602707) (lf 100067101294636) (lf 14698602707) (lf 14698602707)) (node (lf 16577880275) (lf 1004406080929234964) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838675991) (lf 3441023) (lf 9002902902068126203924) (lf 5838675991)) (node (lf 134153036513428) (lf 8264898033328603856920) (lf 134153036513428) (lf 134153036513428)) (node (lf 123709622509721) (lf 7084387493895012302902) (lf 123709622509721) (lf 123709622509721)) (node (lf 1121531563521933528) (lf 1004411580500721714) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 85837127537679366701088780) (lf 783718705078321192) (lf 846774590507515954) (lf 85837127537679366701088780)) (node (lf 68723570745373) (lf 1008889886931681304) (lf 68723570745373) (lf 68723570745373)) (node (lf 106390194929471084095537184) (lf 119860592590926) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067553) (lf 1098986069003329604) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 972888576562495562) (lf 1335429)) (node (lf 1826977) (lf 13087637548) (lf 9003056040948131495986) (lf 1826977)) (node (lf 1564735) (lf 8264916049926136627228) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 8265105228598277226574) (lf 1990885) (lf 1990885))) (node (node (lf 756688309476966532) (lf 3211577) (lf 7969876220142187741192) (lf 756688309476966532)) (node (lf 2751782921) (lf 1117005970372755534) (lf 8560262135479863541828) (lf 2751782921)) (node (lf 1810635) (lf 7084369471799921393704) (lf 1810635) (lf 1810635)) (node (lf 2056427) (lf 122605478772748) (lf 2056427) (lf 2056427))) (node (node (lf 1812111379) (lf 3318163) (lf 1098989367538040844) (lf 1812111379)) (node (lf 8781505959233624260750) (lf 9150404794865009737744) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443482329) (lf 136350985551916) (lf 16443482329) (lf 16443482329)) (node (lf 139104933028069) (lf 1099000914557960212) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 48932092846101) (lf 963877532305375248) (lf 882796790993584166) (lf 48932092846101)) (node (lf 1107989974220062870) (lf 7895990173451506008088) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9224371956933029675162) (lf 9150566945342316298294) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732084829) (lf 122609103093816) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 4630585349) (lf 3227925) (lf 990906273606893648) (lf 4630585349)) (node (lf 2214797329) (lf 1135014320159031342) (lf 936857579513495608) (lf 2214797329)) (node (lf 140750441922720) (lf 837755300114546716) (lf 140750441922720) (lf 140750441922720)) (node (lf 7047258181) (lf 1117015860944175200) (lf 7047258181) (lf 7047258181))) (node (node (lf 909820593553129611) (lf 3178821) (lf 945837291111350284) (lf 909820593553129611)) (node (lf 127554691580040) (lf 1135043458626453624) (lf 8117513259410799607882) (lf 127554691580040)) (node (lf 114912858300615) (lf 9298023796645367906344) (lf 114912858300615) (lf 114912858300615)) (node (lf 1957999) (lf 108864469516300) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 3457387) (lf 765693304271880212) (lf 7748434236364146507923)) (node (lf 7583670289) (lf 927820695592353808) (lf 7583670289) (lf 7583670289)) (node (lf 48934106587207) (lf 100067235512366) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 1004418176765280294) (lf 16577880279) (lf 16577880279))) (node (node (lf 972865490711134344) (lf 10939990040) (lf 7969930279830390702118) (lf 972865490711134344)) (node (lf 33539064487979) (lf 9150422813661565763608) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832853149) (lf 1008908578629353530) (lf 14832853149) (lf 14832853149)) (node (lf 16980549821) (lf 936853738470637628) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 2617368583) (lf 3490079) (lf 1044953867785855064) (lf 2617368583)) (node (lf 8265006124671490523280) (lf 107214866874426) (lf 1098993765584617528) (lf 8265006124671490523280)) (node (lf 1876165) (lf 8043708243428550230044) (lf 1876165) (lf 1876165)) (node (lf 16040927463) (lf 122604673400840) (lf 16040927463) (lf 16040927463))) (node (node (lf 3154239495) (lf 3293515) (lf 1098971775351734284) (lf 3154239495)) (node (lf 102816082649227) (lf 85771570872336) (lf 102816082649227) (lf 102816082649227)) (node (lf 15101206735) (lf 1134999473396514856) (lf 15101206735) (lf 15101206735)) (node (lf 1990771) (lf 127556167467020) (lf 1990771) (lf 1990771))) (node (node (lf 10537345173) (lf 3506553) (lf 7674692292762348781588) (lf 10537345173)) (node (lf 12550824083) (lf 8043483061248158040088) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061472918) (lf 123156980039726) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66527500640313) (lf 1004418177033715754) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8043618171440365453450) (lf 878301993364799516) (lf 7453376411968333201450) (lf 8043618171440365453450)) (node (lf 9224227824150619963546) (lf 8043708241229526974488) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 927847083871420480) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 945863680263340100) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1122313) (lf 3244331) (lf 7674512142180183867400) (lf 1122313)) (node (lf 127005338443943) (lf 14631067738) (lf 7969939299124273365052) (lf 127005338443943)) (node (lf 12175328519692063694914) (lf 7084324435803647606824) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13282196226605860044840) (lf 936853734980976648) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1140973577) (lf 3342675) (lf 891816085010481164) (lf 1140973577)) (node (lf 12684992683) (lf 774698308261478416) (lf 12684992683) (lf 12684992683)) (node (lf 14698569875) (lf 9150404810258172526636) (lf 14698569875) (lf 14698569875)) (node (lf 16309182643) (lf 891817739512496148) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268893331) (lf 878285499884830736) (lf 8117477200926966628372) (lf 10268893331)) (node (lf 1499191) (lf 6420241640352802766872) (lf 1499191) (lf 1499191)) (node (lf 16711884953) (lf 105565330604086) (lf 16711884953) (lf 16711884953)) (node (lf 8389615723) (lf 1004417078058942514) (lf 8389615723) (lf 8389615723))) (node (node (lf 103914654638229) (lf 864783498371137576) (lf 7674692309255023198258) (lf 103914654638229)) (node (lf 106115557187741) (lf 1134990677303492632) (lf 106115557187741) (lf 106115557187741)) (node (lf 141302345441441) (lf 138552290541646) (lf 141302345441441) (lf 141302345441441)) (node (lf 8658034753) (lf 936857586962661446) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1335431) (lf 3457287) (lf 1044946177043005514) (lf 1335431)) (node (lf 1826971) (lf 94568939651116) (lf 945859281344233528) (lf 1826971)) (node (lf 516143) (lf 6862972507520915324956) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 981897975981359182) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3391803) (lf 8560226073697495678984) (lf 1006739467)) (node (lf 57727112241161) (lf 117660831318102) (lf 7748569368537659473990) (lf 57727112241161)) (node (lf 1810629) (lf 9150404808059149271080) (lf 1810629) (lf 1810629)) (node (lf 16040943787) (lf 105014769303564) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422773267) (lf 3473761) (lf 1044949469739221004) (lf 3422773267)) (node (lf 7583686701) (lf 105562780467216) (lf 7583686701) (lf 7583686701)) (node (lf 16443449493) (lf 9150548925446248644652) (lf 16443449493) (lf 16443449493)) (node (lf 16712114405) (lf 105014500982822) (lf 16712114405) (lf 16712114405))) (node (node (lf 84628054252200188107210772) (lf 89619862257680) (lf 945847186716295206) (lf 84628054252200188107210772)) (node (lf 66524816023607) (lf 9297942723055982067736) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057755) (lf 1135007169977909302) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227619420) (lf 122609640030264) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 172037) (lf 3375385) (lf 1044957723055947856) (lf 172037)) (node (lf 6509830161) (lf 927848737836482614) (lf 1098987168514752568) (lf 6509830161)) (node (lf 614467) (lf 8265006121918684200988) (lf 614467) (lf 614467)) (node (lf 827461) (lf 122604673818632) (lf 827461) (lf 827461))) (node (node (lf 9887580933094851559428) (lf 3293509) (lf 765703198936973324) (lf 9887580933094851559428)) (node (lf 1400875) (lf 6420151563962208682000) (lf 7969939310119389642832) (lf 1400875)) (node (lf 8191291231262545068174) (lf 123156577386536) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449960495) (lf 111057050353676) (lf 7449960495) (lf 7449960495))) (node (node (lf 10182728842672787832836) (lf 3482023) (lf 7969759133148945661972) (lf 10182728842672787832836)) (node (lf 7583834129) (lf 9150593946049359642640) (lf 7583834129) (lf 7583834129)) (node (lf 47834326425623) (lf 9297978763947629002798) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 1004423674323501094) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107144219) (lf 963877532842246168) (lf 8560262118987189125158) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 8043645190834743672856) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980386013) (lf 1135009369001164858) (lf 16980386013) (lf 16980386013)) (node (lf 1007735) (lf 1004423675799896124) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4765048839) (lf 3227941) (lf 1044956072647655516) (lf 4765048839)) (node (lf 160531650772996) (lf 12885450816) (lf 1098999263142838328) (lf 160531650772996)) (node (lf 12027664488512300269574) (lf 9298122869240100470812) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911047) (lf 860280996443275272) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956871) (lf 3490127) (lf 1098976173398310924) (lf 9731956871)) (node (lf 8633859947400709554314) (lf 6715371526736136437776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123159329751184) (lf 7084333445201925619756) (lf 123159329751184) (lf 123159329751184)) (node (lf 7852679219) (lf 134148203995148) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537312389) (lf 3375485) (lf 7674728321559367811092) (lf 10537312389)) (node (lf 133603213598867) (lf 9297861658262689251352) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332287348761) (lf 927837188266770478) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905775554793) (lf 1044940128319766570) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51129237069837) (lf 963877533110681628) (lf 8560199070791429079082) (lf 51129237069837)) (node (lf 35738222026781) (lf 8265105198911463276568) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827023) (lf 9150548936441364922432) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 1004421477313478724) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9740061028098481635332) (lf 3244337) (lf 8560036922513145774088) (lf 9740061028098481635332)) (node (lf 127005875364007) (lf 1335408) (lf 9003056046445689634876) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 9150359772062875484200) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117020816129425576) (lf 1004418174752014344) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 2214731789) (lf 3539287) (lf 1044938474622779404) (lf 2214731789)) (node (lf 3154468879) (lf 6862972500923845558288) (lf 3154468879) (lf 3154468879)) (node (lf 8929206034056095482002) (lf 9150422824656682041388) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250681444) (lf 1004413777510744084) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282159251) (lf 774708755769425936) (lf 8117504222524730900500) (lf 12282159251)) (node (lf 31339772698647) (lf 94568200896536) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398278219) (lf 9298023804341949300790) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 1004421476105519154) (lf 8255135803) (lf 8255135803))) (node (node (lf 990879889489084564) (lf 927848736896958504) (lf 9002893911361545863218) (lf 990879889489084564)) (node (lf 16980091067) (lf 6715371533333206204444) (lf 16980091067) (lf 16980091067)) (node (lf 9445746397716005126304) (lf 136353804124246) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17249050873) (lf 1004423676470984774) (lf 17249050873) (lf 17249050873)))))) (node (node (node (node (node (lf 90119) (lf 17248821441) (lf 936859785985917002) (lf 90119)) (node (lf 270351) (lf 1116999921246863400) (lf 7748569357542543196210) (lf 270351)) (node (lf 16980123837) (lf 756690506821730332) (lf 16980123837) (lf 16980123837)) (node (lf 827459) (lf 138553095848026) (lf 827459) (lf 827459))) (node (node (lf 84122371432581) (lf 3309875) (lf 882780298319167496) (lf 84122371432581)) (node (lf 8486322024707295297670) (lf 16913031292) (lf 7748569367438147846212) (lf 8486322024707295297670)) (node (lf 14698504331) (lf 95668786282536) (lf 14698504331) (lf 14698504331)) (node (lf 1925227) (lf 1044940126038065160) (lf 1925227) (lf 1925227))) (node (node (lf 87970662170760) (lf 3440987) (lf 945864778902454284) (lf 87970662170760)) (node (lf 96218744414351) (lf 9150368766067990708240) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832787653) (lf 9150449846254446313516) (lf 14832787653) (lf 14832787653)) (node (lf 1675407239156768868) (lf 1004418175557320724) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 7896026202252887867526) (lf 878304191582781456) (lf 9002983966861419020308) (lf 7896026202252887867526)) (node (lf 93696104730989123407757334) (lf 774702706307989528) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626072629275) (lf 12214730806) (lf 67626072629275) (lf 67626072629275)) (node (lf 16846315739) (lf 107764957872184) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1335443) (lf 3326217) (lf 945870283775557712) (lf 1335443)) (node (lf 1826959) (lf 13087653934) (lf 891820483057057848) (lf 1826959)) (node (lf 1581121) (lf 9297942725255005323292) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 9298140915524447191126) (lf 1925283) (lf 1925283))) (node (node (lf 5033287691) (lf 3350935) (lf 801722100888010764) (lf 5033287691)) (node (lf 7046897705) (lf 1135026965952036954) (lf 9002956972751445442630) (lf 7046897705)) (node (lf 44535523106831) (lf 837761897184313384) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980467885) (lf 12818251788) (lf 16980467885) (lf 16980467885))) (node (node (lf 12013707411) (lf 3260771) (lf 990910671452045324) (lf 12013707411)) (node (lf 7583834159) (lf 117657408552976) (lf 7583834159) (lf 7583834159)) (node (lf 1098999269854691524) (lf 9150593961442522431532) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8121147479) (lf 1004410480183771174) (lf 8121147479) (lf 8121147479))) (node (node (lf 88520954912905) (lf 878287699444989976) (lf 7674728331454972461094) (lf 88520954912905)) (node (lf 66524816023593) (lf 8264961083723387158552) (lf 66524816023593) (lf 66524816023593)) (node (lf 1567305453124927516) (lf 9150449853951027707962) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16980599029) (lf 134153237332024) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 13221666949) (lf 3391773) (lf 1004423677276291154) (lf 13221666949)) (node (lf 15100813469) (lf 1135014320695902262) (lf 1098989367538040888) (lf 15100813469)) (node (lf 1728707) (lf 117658213859356) (lf 1728707) (lf 1728707)) (node (lf 1876165) (lf 107764958093380) (lf 1876165) (lf 1876165))) (node (node (lf 1171471) (lf 3260743) (lf 972868784883023884) (lf 1171471)) (node (lf 10994736881380184383498) (lf 8264825971336519286800) (lf 9002983999846767853648) (lf 10994736881380184383498)) (node (lf 62128917192783) (lf 9298122875837170237480) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911023) (lf 115455096930316) (lf 16040911023) (lf 16040911023))) (node (node (lf 1243008891927830532) (lf 3277173) (lf 891794094777892884) (lf 1243008891927830532)) (node (lf 1378133375436873746) (lf 6420169582758764707864) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 135804250415303) (lf 105564793733166) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440295481) (lf 105014769418282) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12550643867) (lf 89620399128600) (lf 936842186350592042) (lf 12550643867)) (node (lf 103916399583387) (lf 113259898847256) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810589) (lf 123158187999296) (lf 1810589) (lf 1810589)) (node (lf 115457138689183988937637950) (lf 909834889686761540) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13355786375) (lf 3211559) (lf 882780298318807048) (lf 13355786375)) (node (lf 1368103) (lf 105564055928896) (lf 7748542341442337062972) (lf 1368103)) (node (lf 1035945575865442498) (lf 9298167905236374257692) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9076870068535266164902) (lf 882810539452432392) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11745222791) (lf 3293521) (lf 114354578456588) (lf 11745222791)) (node (lf 4094009387) (lf 6420241635954756255760) (lf 4094009387) (lf 4094009387)) (node (lf 12470404365078690807826) (lf 9297942734051098345516) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846332147) (lf 105013293023252) (lf 16846332147) (lf 16846332147))) (node (node (lf 1677910035) (lf 3359103) (lf 7748524305053594992660) (lf 1677910035)) (node (lf 16443220117) (lf 7084306412609045069848) (lf 16443220117) (lf 16443220117)) (node (lf 15101272279) (lf 9150593962542034059310) (lf 15101272279) (lf 15101272279)) (node (lf 9445854497302812360920) (lf 882810542271004722) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 51131384569877) (lf 1135014318951071772) (lf 7969939289228668715050) (lf 51131384569877)) (node (lf 35738221912093) (lf 981868289167409176) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332555735073) (lf 1135012667536048192) (lf 53332555735073) (lf 53332555735073)) (node (lf 2105473) (lf 1044942872669577284) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1004418179181199434) (lf 1106053)) (node (lf 1319063) (lf 864785697394393132) (lf 8117540267814424346674) (lf 1319063)) (node (lf 16980091053) (lf 7084324429206577840156) (lf 16980091053) (lf 16980091053)) (node (lf 13060808272824844976194) (lf 16643981424) (lf 13060808272824844976194) (lf 13060808272824844976194))) (node (node (lf 6198790635083801870468) (lf 3506487) (lf 1098953083654176776) (lf 6198790635083801870468)) (node (lf 2751782921) (lf 1008919579315667022) (lf 9002947964452679057476) (lf 2751782921)) (node (lf 14027415749) (lf 9150368779262130241576) (lf 14027415749) (lf 14027415749)) (node (lf 7181262891) (lf 1099000913752653832) (lf 7181262891) (lf 7181262891))) (node (node (lf 936836693155233928) (lf 3277149) (lf 936859778536783884) (lf 936836693155233928)) (node (lf 1071961176664260774) (lf 100065222246416) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14161584277) (lf 119858310889516) (lf 14161584277) (lf 14161584277)) (node (lf 16980549875) (lf 1044916484390510612) (lf 16980549875) (lf 16980549875))) (node (node (lf 48930482233365) (lf 13087408144) (lf 7969759143044550311974) (lf 48930482233365)) (node (lf 855784546461073558) (lf 7084333434206809341976) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 138003407855819) (lf 9298086854736732602422) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 122608834625592) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 872488965) (lf 3293453) (lf 972891881539829840) (lf 872488965)) (node (lf 2214830097) (lf 1008913530592428078) (lf 990899676335603768) (lf 2214830097)) (node (lf 106115624304800) (lf 9150404801462079504412) (lf 106115624304800) (lf 106115624304800)) (node (lf 8929278100447367282850) (lf 1008926170815397978) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476885643) (lf 3506497) (lf 891794094777597964) (lf 11476885643)) (node (lf 128104447402121) (lf 1135030264486920288) (lf 8117504252211544850506) (lf 128104447402121)) (node (lf 100949364644900102929465358) (lf 8265006128515753967656) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1876141) (lf 107764957872140) (lf 1876141) (lf 1876141))) (node (node (lf 12013756563) (lf 3211625) (lf 7453232284685629177876) (lf 12013756563)) (node (lf 7583670313) (lf 136349106503696) (lf 7583670313) (lf 7583670313)) (node (lf 1098999269451923604) (lf 9298276000423524368428) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712130791) (lf 936853736994242598) (lf 16712130791) (lf 16712130791))) (node (node (lf 7969714099905612644488) (lf 878304192119652376) (lf 7969903258232626429990) (lf 7969714099905612644488)) (node (lf 11511308765289750265880) (lf 7084387477402337886232) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 139103322218715) (lf 136351925076026) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050845) (lf 1004410481660166204) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1543577607) (lf 3359007) (lf 1099000918718709842) (lf 1543577607)) (node (lf 12953329809) (lf 981891933633462330) (lf 1044949469739221048) (lf 12953329809)) (node (lf 1459221259480481796) (lf 136349911810076) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274567) (lf 127558314950719) (lf 7047274567) (lf 7047274567))) (node (node (lf 5301739535) (lf 3195211) (lf 936842186350477324) (lf 5301739535)) (node (lf 102815948431499) (lf 6715317483540607893520) (lf 8560280160873489334360) (lf 102815948431499)) (node (lf 1513271053890756686) (lf 9150593959243499175976) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7584211025) (lf 122610042732556) (lf 7584211025) (lf 7584211025))) (node (node (lf 10537312403) (lf 3375481) (lf 972858889278521364) (lf 10537312403)) (node (lf 12550856883) (lf 85772107743256) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571270) (lf 9298023799943902789678) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306077753) (lf 891817740988891178) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627467) (lf 878294296783290396) (lf 7453367404769078444074) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 136349643374616) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 7896134310629814681664) (lf 794719) (lf 794719)) (node (lf 2105567) (lf 936856487451033668) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13355901063) (lf 3326247) (lf 990866690986311688) (lf 13355901063)) (node (lf 10847144912192706764806) (lf 13825761358) (lf 8117504244514963456060) (lf 10847144912192706764806)) (node (lf 8486466157489704943750) (lf 6420241649148895789096) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205487820840) (lf 1004411577682149384) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1187857) (lf 3227987) (lf 127550328602636) (lf 1187857)) (node (lf 499757) (lf 94567664025616) (lf 499757) (lf 499757)) (node (lf 16309215443) (lf 7600878308063751618604) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 882810540257738772) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691175955) (lf 3473791) (lf 7674755343157132083220) (lf 3691175955)) (node (lf 16376021140) (lf 756688307798474776) (lf 16376021140) (lf 16376021140)) (node (lf 136903762043033) (lf 102266795671606) (lf 136903762043033) (lf 136903762043033)) (node (lf 1153058410315186392) (lf 1004413779524010034) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 85837127663781805736280084) (lf 878297596123529256) (lf 936846584397103154) (lf 85837127663781805736280084)) (node (lf 11658900736126696652828) (lf 9150593950447406153752) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 106390194929471084095471648) (lf 123159127523406) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067521) (lf 1099000917779185732) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1004421477716131914) (lf 1597573)) (node (lf 1269911) (lf 963877534184423468) (lf 882808885621522488) (lf 1269911)) (node (lf 532543) (lf 774704905331245084) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 9150548944137946316878) (lf 1876163) (lf 1876163))) (node (node (lf 756688309946753158) (lf 3277113) (lf 7674737322161552801800) (lf 756688309946753158)) (node (lf 7046766631) (lf 1135020368882270286) (lf 7748542346939895201862) (lf 7046766631)) (node (lf 14832771269) (lf 100066832859176) (lf 14832771269) (lf 14832771269)) (node (lf 1925323) (lf 105014500835340) (lf 1925323) (lf 1925323))) (node (node (lf 3422724115) (lf 3375457) (lf 945870276460675084) (lf 3422724115)) (node (lf 3154485289) (lf 9297978747454954586128) (lf 3154485289) (lf 3154485289)) (node (lf 14832836757) (lf 138550008840236) (lf 14832836757) (lf 14832836757)) (node (lf 16980582645) (lf 860280998456541222) (lf 16980582645) (lf 16980582645))) (node (node (lf 48932092846089) (lf 981891930814890000) (lf 891803990382542886) (lf 48932092846089)) (node (lf 9076653868811560468630) (lf 8264925054926368129048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 1008906379606097974) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084797) (lf 114362027737144) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1409392645) (lf 3277077) (lf 1004423677142073424) (lf 1409392645)) (node (lf 4362346521) (lf 878304194132918326) (lf 945864778902454328) (lf 4362346521)) (node (lf 1597507) (lf 9150422815860589019164) (lf 1597507) (lf 1597507)) (node (lf 860261) (lf 1135030259722092640) (lf 860261) (lf 860261))) (node (node (lf 15944059559947) (lf 3195205) (lf 972858889278226444) (lf 15944059559947)) (node (lf 127554691580040) (lf 5756068777307456864272) (lf 9002956974950468698186) (lf 127554691580040)) (node (lf 114912858267791) (lf 113260972589096) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 108858027065356) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220629) (lf 3506539) (lf 6936741465019331723284) (lf 1220629)) (node (lf 4362412049) (lf 8265105194513416765456) (lf 4362412049) (lf 4362412049)) (node (lf 65426915254343) (lf 7600878309163263246382) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880247) (lf 972882534013272102) (lf 16577880247) (lf 16577880247))) (node (node (lf 972865490711117960) (lf 13087473688) (lf 8117504232420335550502) (lf 972865490711117960)) (node (lf 32439015923739) (lf 9297996766251510611992) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353243) (lf 9150593969139103825978) (lf 16980353243) (lf 16980353243)) (node (lf 16980353213) (lf 936852082962071612) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 4764852231) (lf 3522847) (lf 1044957723592818776) (lf 4764852231)) (node (lf 1368227) (lf 1116999922454822970) (lf 990910671452045368) (lf 1368227)) (node (lf 1613957) (lf 9150512887853136592924) (lf 1613957) (lf 1613957)) (node (lf 16577798375) (lf 860268901815189512) (lf 16577798375) (lf 16577798375))) (node (node (lf 5301723143) (lf 3342667) (lf 97860293378060) (lf 5301723143)) (node (lf 129205167022219) (lf 702640714223419408) (lf 129205167022219) (lf 129205167022219)) (node (lf 14027448465) (lf 9298275998224501112872) (lf 14027448465) (lf 14027448465)) (node (lf 7986913395) (lf 127550328922124) (lf 7986913395) (lf 7986913395))) (node (node (lf 10268876933) (lf 3539321) (lf 7748479269057321205780) (lf 10268876933)) (node (lf 16308986035) (lf 8264843990133075312664) (lf 16308986035) (lf 16308986035)) (node (lf 9076798001593970114710) (lf 11677859886) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943320) (lf 972882534281707562) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1286173) (lf 878304192388087836) (lf 7969885246033140170794) (lf 1286173)) (node (lf 9224227823600260169882) (lf 8265069170114444247064) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 9298086860234290741312) (lf 1843423) (lf 1843423)) (node (lf 2056415) (lf 1004418178778546244) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13745036271623) (lf 3309867) (lf 747672308692598792) (lf 13745036271623)) (node (lf 100616656707719) (lf 14631329882) (lf 8117540273311982485564) (lf 100616656707719)) (node (lf 12175256455500754599946) (lf 94569274638376) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136904835915945) (lf 936823495659749384) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 18143082815497) (lf 3359063) (lf 909830483788398604) (lf 18143082815497)) (node (lf 12617883818) (lf 9150359758868735950864) (lf 12617883818) (lf 12617883818)) (node (lf 16309182611) (lf 7084387488397454164012) (lf 16309182611) (lf 16309182611)) (node (lf 9224480056519836713138) (lf 1004411578487455764) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893319) (lf 734172510832263184) (lf 9002920916466635718676) (lf 10268893319)) (node (lf 31339772796967) (lf 6715389545532692463640) (lf 31339772796967) (lf 31339772796967)) (node (lf 136904298930329) (lf 8265006136212335362102) (lf 136904298930329) (lf 136904298930329)) (node (lf 8389615707) (lf 945860937054306354) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506840682645) (lf 878307491728326696) (lf 7969840214434912895026) (lf 121506840682645)) (node (lf 139101174472891) (lf 9298275989428408090648) (lf 139101174472891) (lf 139101174472891)) (node (lf 9445746397716005191888) (lf 119861129461846) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 8657969249) (lf 1004417079401119814) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 1044957722653294666) (lf 1597575)) (node (lf 1237135) (lf 878301994572759086) (lf 972880879511109688) (lf 1237135)) (node (lf 1581247) (lf 7084333436405832597532) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 1008919573745631310) (lf 1892547) (lf 1892547))) (node (node (lf 1812045835) (lf 3440955) (lf 9002947931467330224136) (lf 1812045835)) (node (lf 466985) (lf 1117010368419266646) (lf 7969930297422576746566) (lf 466985)) (node (lf 120960239354052) (lf 9297978760649094119464) (lf 120960239354052) (lf 120960239354052)) (node (lf 16846250187) (lf 93464864047116) (lf 16846250187) (lf 16846250187))) (node (node (lf 5570256915) (lf 3490145) (lf 1098992666072973324) (lf 5570256915)) (node (lf 4362461225) (lf 864770300809052176) (lf 4362461225) (lf 4362461225)) (node (lf 16443482309) (lf 8265123224305089069100) (lf 16443482309) (lf 16443482309)) (node (lf 2040053) (lf 122606687027238) (lf 2040053) (lf 2040053))) (node (node (lf 84628054252200188107210760) (lf 107212048302096) (lf 972868784883171366) (lf 84628054252200188107210760)) (node (lf 31339772715033) (lf 6863008534118911098904) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555816989) (lf 105565599039546) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227619388) (lf 118760074313784) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 4630683653) (lf 3424537) (lf 1098992666073096272) (lf 4630683653)) (node (lf 6510092321) (lf 981891933365026870) (lf 936859778536783928) (lf 6510092321)) (node (lf 680003) (lf 864776897878818844) (lf 680003) (lf 680003)) (node (lf 1908965) (lf 122605479125012) (lf 1908965) (lf 1908965))) (node (node (lf 9887652990688889487364) (lf 3342661) (lf 91263223513100) (lf 9887652990688889487364)) (node (lf 32438747504683) (lf 6715299469142098378768) (lf 8117513262709334491216) (lf 32438747504683)) (node (lf 8781650092566125297806) (lf 11275206696) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449731119) (lf 122609103093772) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182728842672787832836) (lf 3539313) (lf 8117333085738890510356) (lf 10182728842672787832836)) (node (lf 11215908652483279650832) (lf 1116971880479064080) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 103367511432038939215151174) (lf 7084387489496965791790) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9150697582724241866934) (lf 1098983323579875366) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3959644171) (lf 981874339165716504) (lf 9002983976757023670310) (lf 3959644171)) (node (lf 94905178124558541550600218) (lf 8265006119719660945432) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101304989) (lf 9298276008120105762874) (lf 15101304989) (lf 15101304989)) (node (lf 1007727) (lf 1044940129527726140) (lf 1007727) (lf 1007727)))) (node (node (node (lf 79187223900077411688054791) (lf 3260709) (lf 1044957723861254236) (lf 79187223900077411688054791)) (node (lf 160535408902184) (lf 13087801408) (lf 7674728343549600366652) (lf 160535408902184)) (node (lf 12027736546106338197510) (lf 8265123215508996046876) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911015) (lf 860285394489851912) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745239183) (lf 3539279) (lf 103358120001548) (lf 11745239183)) (node (lf 8633913990596238000266) (lf 7084306408210998558736) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1728595) (lf 95669054717996) (lf 1728595) (lf 1728595)) (node (lf 7986896979) (lf 134155384815628) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537312389) (lf 3391869) (lf 7969876226739257507860) (lf 10537312389)) (node (lf 8929061901273685835922) (lf 6346436649659320827928) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426882073) (lf 8265105211006091182126) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775456473) (lf 1044957720505810986) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 18143888187405) (lf 981891931620196380) (lf 9002920928561263624234) (lf 18143888187405)) (node (lf 68723839311931) (lf 963853890657894424) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 1008911877164236864) (lf 1843297) (lf 1843297)) (node (lf 2023615) (lf 990899682979577924) (lf 2023615) (lf 2023615)))) (node (node (node (lf 9740061028098951421956) (lf 3162419) (lf 765686707202113544) (lf 9740061028098951421956)) (node (lf 6715398561535624495238) (lf 917571) (lf 7674737355146901635140) (lf 6715398561535624495238)) (node (lf 14698537163) (lf 9297933724652820332584) (lf 14698537163) (lf 14698537163)) (node (lf 128108541542568) (lf 972882532000006152) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5435957261) (lf 3227993) (lf 936856480001851404) (lf 5435957261)) (node (lf 3154436111) (lf 7084333429808762830864) (lf 3154436111) (lf 3154436111)) (node (lf 14832836819) (lf 105564659515436) (lf 14832836819) (lf 14832836819)) (node (lf 13724936103172250681444) (lf 936830091722743828) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14429642899) (lf 878297594512916496) (lf 9002947938064399990804) (lf 14429642899)) (node (lf 65424767508519) (lf 7600833261072361553944) (lf 65424767508519) (lf 65424767508519)) (node (lf 51133398278171) (lf 113261912113206) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599027) (lf 1004423675128807474) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117414157133615939732) (lf 981891932425502760) (lf 7674737345251296985138) (lf 8117414157133615939732)) (node (lf 103916399599773) (lf 6862945485923151052828) (lf 103916399599773) (lf 103916399599773)) (node (lf 9445746397715736690848) (lf 138552827412566) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 17249050849) (lf 1044943978019749958) (lf 17249050849) (lf 17249050849)))))))
set_option maxRecDepth 524288 in
private def p38124 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x177426142d984b20b6216ec25905b90b6e12c82da8b2317642c8448d888a123225ec5dd097912ee2ee84ba89831774260439188460e421cac42307290e5e211839687af10841eb43d188420f421e7c421079d0a1612b82848503095c140428784ae0a1a16fc25905bd4b7605592dc89fb111c27e427f84ae09fa236c44308d9155e2ed85568aab176c2aa45538bb6154a1c7c423071d0e4e2118392a5bf038c96f435f84b60d7a170c25905c111ae221846a88cf110c2334469888611a22a7c5db0a9d15462ed85508863107c218442f883e10ba2fdc5d70bf516662ec85988b2b17642ca45938bb2164a2cbc5d90b2d17e62eb85f88bef175c2fb45fd8bae17f2237c44308dd4e3e12c938e9af718b46bd531b8bb64c6a992c42326494f8e087806905054f864a08702a7bf06749eec91b107f254c41f431184fe0a1432f8310a6ef4ddc22948fb924223ea446c95311194f6e124810ea7b31c0c22988bd12914f5e08b8450a7ab20e44a453d38cc6196c3b4446f80e2199423753d184b61e143bf835ea79f039c071802aa79b187c00f8282a797108c399817907254f262e787fb0bd94f1e196832f163d4e7e9e3939f16d20e6c64b539f874a4e7a9e3cbb91aea0e7c65653c584620f749e1c1bb03dd4f060e880db04514efe31f8680a77b08cc49181ef109b22cc42653bb849206b29dcc78507a117c62e785f0a76f108c0bc838e9743246c4a8c95312a12d8e5d093b716ce0e745b153b787520e8c64a4ba187560e841d38ba0993b196c33e4451887200fc0a1937708a12eae64e8baaa76b111c220852ca7474e8c6208c3707b630629d9c1c503f54ec622286a30c5d4e8e9d18d0707ba33f26bdc61f003e0a121e9c42107a532ce10682170359327665983a507363272659ccb3073e35ea9d7c215044606b25d5cbab16e20e645e153ada74e4ea29d5c35f00560b540e783d4a753019414253a78cc6197c3f253a5848206b26a6c3291a994e8e1f083e71b4d4e863c283d2a73f2e8c1cc8bb8904b2454412539d808606a404a539b872a05e40c08094a733110c32c846aa72f443488a84a3223d4e5612b865b0501100612184010b964e421eac42107a94e4e210878507a94e460e38200a71f1a8c05982dea71b090c0864313884a0c4a9c5c41f048a10ba9c4c6350ce54e1e18793858d8e1b0c31753838abe15747054435900e10d289ac63508a141fe83f9135032647229c0c17b0aa54dfe1068217035d22f648a88bca6fb083410b81b4a6f7046401e931d262a050a41cc91510714de61d58702a6ef22fc41dc8a710754dd630d861d0f214b9633292e4a6e718fc32d9358a6e3201c1298432a6df037c086536d900210ca9b5c7ef08554da62e787f7099a17ba9b3c87110b14d969ac87fd0fc94d8e22185dd0bb611ba0dbc807036d21fe05482c48223256443f410b8222084408545ff86460ce457f41b78bae094c2ff41b38366083c0db5361826613f21c2c41b07094d7e41088b6889f00d4227487992d221e29aec919108f2584423535b82f606d204cc56101314d663c0877f0c5d0a0e12b8282a5cb095c9725357883e201421a5355883e10d225fc5dd01d612fa9a9c78709e616529a8c0df02154d3e457891f9242247a9a6c77d03820ef29a5c5d908421e3c3f253498e2e1ee29a3c0df040b093c0834203840608341025345822e05129a1c63704c54d06329805d08c14cfe130933d80f64cae42d882192b620823b8d32b0c7e49623b6c7710f961db299dc2a904c54ce6156908aa66f23dc4b4883ca66b0aa4130533385460b94130444b8872112a997c6170c2211aa995d32f008218c440bc453117a205c430932a88a710e42295331849606c241bc2410361204e45d8813106e0512997c64724594cb617d91c8a6570a8c131532985460982993c813128e1c12992c73d030a0e4a466c8cd12b222d2991c0f92115069e0d381a304514c8631c803f08a54c7e08c8144a63b18ec132531b8e7a06142a953198466082c2f6884f12d2245a98bc145262b217c989c939106d4c46466895910514c3e3ae87610fc94c360b68727033e1d6c985c841124225524a7c211041e0c4c3ed83948133106c0b58729070e1d6c4458969129d025e04c800f012d4c262eb85fea60f19ec982c75f0eca1f92981c00525f904960928123045112fe36484bea603109418852ff8bba1b2426152fd8dba0d2a97dc179035921be2ee84be9037206c43748c9922a232297cc94111832564466480d901a230297bc001119f1944136487192b221c2461c8c3119d4bd60bd82289133206c44c52f391260eba478c81311e124be327845e901f203c497488590262212461c80f11854bc6468894d11dd219e433895b110121de46a8876a5df256c433430d884a0c3246ac81711a94bb6433895b10e5220e3f8875890cb256443248759106253443a52eb82fe060c01552e9830205f401552e782ee05d40154433883e10ca972c07105094b8e44d896912b94b86041808900554b7e3e887cd05960c4296ec257060e0b6296dc7cf0f9a110c22284c2a5b3095c00f861f050d0d6e12b861d06b60a1a96bc7d10f92071c1e9498ba5ae29a44c5832914454b5e96b8a31064a267a96bc327067a25fa96ac06900da08a2969c327067a2c1a226c43908994196019803d00724192968c23f0855) (ReplayFast.packedGroup 6 0x7d409254c9913a22aaa63cd27099a2bda9a2c69905b91a167058b2f099237ca341c6830c221a12424c0e704f60c4a0acc14b02b200aa422c4ed0aa506662e7855d02da4d142f840f58376106411780f503d603cc07c881d107e066207ac849108a20fc40c80f503315316028826ea95b1b24a5654c3861a530610f8396a97f1a8416f54bd8eee1e8aa49d49303dd52ee021809091b712bc46d891ca973070c0a781fca96f06142aa54b582f615529c3c5ed270e1e82a59c273285950163f69404a9634f3c18954af888e11142c954ad81d60c4aa55c72b070952a625f938f27cd529e24381d10b2d5296a5281b50366056497354a5810a022c973936b0055527e23f949e91bf213c46f54a382e61cac98654a1839a08a2a4fc7c90f9a52762cb949b843221baa4cd355292f1f2c3e69484a92b25940f8549390962282a48c8070b7617f2a06c1bb0ef250340f8548f8b5a4f82a46c63508a5522e1659300a913106444d8819077a05941a18392a90f08642cb548384e20c3c18687db2905521613883132907087c1ca54818cca01c4236540f87e6503aa3fc2c927cf03ac9f3547d817e20c445f547b80ea099c33482b8a8f3010c98e802aa8ef4e1c2f6547581b60432a39d11b05e649ba482c905123151c642588aea89b5094229540fa81e0b24219820d04225132408c8f7122e17c20b4c1c3038a4b820b3c16902ce0d2c4428810a88f06eca23546f83860714015544787ca511aa36c24f26d951ae0e48200834317c49ee81a0a8d31cd43f254678d7e12ba377c6ef0fc951961229390a8c719cca30c80f10b5517e3e68312a8bb22bca2dc91f0be1513e0e3944ea8b3019c0485457901621641325455845e5144a29c3e5283151462d187ed0bdd503e16487c90f9a0f5410c940ea89f0b24a26d40f28971f541ea54498376511e3bc83bea88b1a6416d544385e2433a97ac5db25e951063d1943f928e22aaa1ec4f5005550ee49488f90a8550e62b6935aa86f201c98c54358be24f740cf54338f921f342cb8595271e13d49e79300a863057c0fe539b8fee4e6c9b4542f80ea099c15a45c18ffe17049f5542d861a0c4c36182dea85718f4a14c041284f112c131942590c622faa11c21f03595086044810aa7d310ac9f4819ea83f4ba41ca541d81b212c2a0dc78f0b3150663bc85a30fda4e6aa0bc08d282b0924083541382f20e4aa08c0df281f0b24980540d8f4625964268964a81705e41ca540980ca0a0aa03c2dd07ad50169cd85eea807196c14154018cb212ea9ffc7b50a614ff612093fb82aa07f29fcc48301694fde23f84bea7eb074c3c78596a7e7038408653f181be4c029f7d34f0bdd4fb60dd81f0a7d7094426d85fca7d3210445753e78d924c029f0c5730bf54f1e32d93a8a78323c445d53ad91d64f829d5c7770b114e6e3d19387928e24629b9c41f08694dae0a581b0a693249c48b53459032245a999c24526a94c76030806304514c661259354a61b082c49552d18c724f6289ac7ed1757168c2f64b639146248a4b9c25b275525c62e793188623095c188496f88464e6a4b6c425270d25ae12b93ac92d3157c9864099874602624b3c32b278d25862ec93c092bf00d489a495b96c62eaa2ffc33b0bfd256612b937292a7105c9b5444f8872113a43fc68f10fd253e109894e925f10ec497494d807a4c7249ec03f268924863fe9348922b18dc999447d887a11f22f7c5cf0bdd116e21d845a88c310ec230438788360e1a23cc43d08f10e2620d8388877710641dd4305883a0c1246ec41725a110ae20b842a916700fc22644e9887e13a222ec43b08b9117e21d845e88c710ec23144e5887e1392273c43f09cd162e2e8858a895f1754257484f9166213a458c8b31161228e45988a2912322cc44848439166210a105c9210415212e490884a914f248446e484192422102006c8a70019229645388a490c7229c4314831914e20c2413c8a7104d22264538888902b245440a4911922a2442473c91511cd20be48a882e91e724544794925927a249202fc93d00bd24ee49e893a91b724f446d48f992a623e24a3c96112bd24164b08904913b258444e492792d2249a40cc9691031240e4b4890291ef25a447b48d992d2236244dc9691135222e4b4888a927324e44a3490f9272243a480c9391201225e49c8896921b253448648e5929a2392468c94d11a121f64a6887c9057253441548e392b6238a44ac95b112921ee4ad887a90af256442b480b92b2202a475c95911d51f1e4b787c6926f25cc3e3493592d61f1a495c9710f8d24a64b687c6924f259c3e34691926e1a42492c9350d21183e493860e90af249430748559256183a429c9290c1d082e42a820a90a3214c105484f90ae082a40ec85104152066427820a80bf207402f400d9032003240ac81500192046408800c9017202c00643bd88320ef21dfc419077d16262e885888a7f174c29f45418ba615022a1c5d30a8512ce2ea84b2896317542584477887a11da23dc43d08f511d621e847489d710fc27545ed8b9e17b22f5c5cf0bd54f2611f93c8a77310849dc443584a610d29d4c25727514e062ed9380a76309649d853a188424e829b4c23d26d14f96127936ea6c31bd49b0532188724c82997c067265d4d3620c934ca68310ec9a053538bb24d4a187c425061d0c5621283148987)) (q (ReplayFast.packedGroup 6 0x218441c944c902b00f406888151e4618f441a886104ca36a61958262906b18f401e8da8902b166c3ec821b0e3e14642868f371e66165440a957d007a0514419883511d624342498f2b0afa169c273855b1c09513640a81449e331d343814e43a89a09926d4c8bd08a5310e430882f01850346ab780d094db0b8cab140d1aa9655f401e813701a2181431e863b1e463cfc5368145106623ac28f8da90e46310a6d4c213043607f2621cf3b0fa2084c20f8c430a3214342fd8f33187a16742754a6d81a218f4791954b102a127479d481583ca3a5a06ac63d093a3c8a068d54b007a0994430957b1e7e3c6441c803d2afa05140a1822d1c86108420a8423084a107c38f87231bd229b46d48d7d1a9e0e1c0dd816b111e082c06a80d110293c66abd8f3f2a9600f41328861107255f4210841f02860514abf8f191e420f946cf4f1986c63c7478c81950dc63cdc2818f32aaff55ec79f954b007a099443088bd10722164475957d02860514abf8f1d032a145479b557faa9655f401e8f3b0b42114c2758f230a1a3ccaabdd5732a9600f4132885f1272218441c957aaae71b74ab98f18aaf7552cabe8423083e55ec6ba557d8232045c79995791e3155ee381803d02860e8c78e55798842108cabbc1330dea0d7aab9c42108461b5436d835f02663ccaaa5cee12a9655be171956305ca3c5aaa5d5752a960d8478c83671e7e1b7431d826510be24e438195752a960d9c79f8f1d0ea23cdc31d826510c222f428d84531e45552e21084231e425594aa58f1906ca049c78e8f3f06be18ec36a957504ca217c49c956f2ae61c0aabac0391d2d55ce3cd8f3b0ea2145c79b556f8842108c093835f0daa0d9479f863b0e09552e790956508421094aa586991d2e0b8401c809b2ae22184417956eaae3097414f8f1caadf00e4ab280c3017e07a407f8f3b09363cbaab6c25d2ad720ac05f554b9e420bdcaa548758006001416388750699552eab28421083e33dcab1954aaacb0b8c1759564aad337941d18d78aacf341c1cd8cf4aacb3c5cab1c421084a51129bcc6dd022e558c1a58887022220e44a093790285558e1cf83a102864f5438155618142030a415c82b10b9557e0a1931526855576327805308c1556e01e955982864c5413155578c9e4e22aaac65908d9554e371812109d15546132954f8e06553649c885eaa970ed478b55498dba1c0aaa3c15b0361551621184252a87019413f550b8abe542aaa0c4190ef2249aa9fc88b115154f6a9e953f1bde132c595553f899a131c592553d965a37c42648e08aa770104225942504c154e612c8257061d1bbe37986eeaa6f1de43d1553586b204d4374836ea91700ac9e7948aaa6700f412e5531a6020c4c16682750c5d54be3e58554aa5b0844437546781b2519a46dc23d019e236c2f8552b84860802a94c24b085d549e01982a50c76549603e932b04c5548e028803500fa4d7c226552183a61e3c2ca47178ffa1c5c3b553878fda4e1aa8fc8030ed5547606d80dd0055546e0438081005554660dd95178ef20ef2a8ac7ed0b3a17baa89c5bb0bf554461279356aa1f0fb415f9448aa1b168c0f8550b82da1c9c2a0550987ca51241c39507911a227aa7fc24f085d53f61a186f906e153a6369893b0f8d50361f2940ca9b30fc4217508d85420a8c84648919122248aa67d2e900560d441c94db786aa0f4a5fbce0b299e383a21ac4c718990756a6a80df049e107c9f29347098a01d4a6c81d52932505c9aa8435085e1f9c3e487cf100a0f6420283f108062fdc6db8e0d17a250f46c54db7898a36dc625941700ea2d3c262943d185536dea0b80751b6e36ac6b78bb1287b0e8ca744db7857a1de4a24889b12ba1e8c2d1859b0b4238049c7808901060964a7e8597088e04b405792e097ef022404182bd04b22fdc6db8e3918ca2ab43bc9449113625743d1859b0b4238c4a7e94a728792fdea7f8bb516b62fdca82c7792a0708cca80c5a3280953fe15e8e13189e08e4a288917113651246d74387874605ac3948386a7072f2c691d3831bf107569a394df01be1f34189824f29b2348c0ea842ea9f7079c0f490b683ab107c12787cf025a111c03287c90f96096420283f108060754a7d8087005616cca5354fb80ca025400894f883ab04b403294fb012a004416f81d50c36188c1148285030a13f2a7dc12d00ca53fc114817b02f213f430e93a89a474d1ca6f80df0f9a0c4c03287cf0f921f2c12794d929aa107ca7d8087085e10141f8840329fa0194a7f822902f24ea460dc61b0c221aca609cc131a46167c60d4c138b3a168c60954ff815e0b7c0ea861b025e504c14254fda71e09642cc80af039a0b7c312802aa9f71f34189806529b20254008842f07e2100ca7cc69905bd53dea768cb8a9eb06142ab5435847250d25aec59d16b953ce3bb9404a9e308e40cf54efa9da37f42b08bc8a9db156c2ae8bcea9d71c9c3ac54e982d6536aa73c405271504c60e181fa825b04c40968228a9cb011404a54e389da153aa70c2012722071416f54df849e4d52a6ec01100320252a6dc7f304721584a1a54d9a602535e3e69354a9ab101ca3654d3965e383c2658df2a9a32fdc2ce8be8a863171ca1894b90055533e2638df2a99b1b2407584c0a98f531c69554cb965e532c70753f981ca4fe2a55c1732955532e2668e0a83eb) (q (ReplayFast.packedGroup 6 0x3dda461c07f1d0e3b547b0860311853d8603f8ed51f0a3a1c0198f610d0e3e347ae868f203a124c7f28265284a113a7c6cf850066108421282e101360a8407c956b04c13e1603f80d105c60bb47bbc0d51eb9230e03f80d11dc23ffc02986012b4612642499039203a128c05188c308bd3d8603f8ed51d0e00cc132807f01a23b847ff885910c2230445e844f1fca12642499039203a128c05184789e27114c7f24ef585420982773c0f9017d394e7298035005e3aba729ce670076394a746c31b0662352a33ac423083e19d458f839d16253a0e0688ee11cda3d3c07c957f017e028c7f84e7f8c9e19c2738c0652b2d395e41488c108f133de73380531f812cd611287e3098239b473a8e710da203fc2518b34971f043436880ff1669230e46184788d0b0ca419e8d468c0f0ca419e8b8e80ff33dc0688423084a196c143804b272a0a24157868500fe18f431d8e7b04ba218430388251dde395c7738f130a323cdc7844e7b81a2398e17180d505e20b9474e460781a233dc2118425272a01fc31d8e630c7a181c15786850cb60a1c00d804b051221644308e7b1d06399c40584931ca6028c7384e7b904a5612731c423084a4e5414482af1cc656a473d932b2a6501fe21180d1084a4e541578cf70d0a0a2403f82628d0b00f40198e5680ff1a1467b80d10846109432d828700364e541578861107222f403f8e631cae3a3401e84531cce3a0c28c8e7f1db706540a14e83822e04648268e5e80ff034467b8861104a39ec2118425272a00cc1448ee100fe03e477a4e7b884610949ca803305123b847c6468588460344212939505121a1401982630d0a218445e844f104a108c0688425272a00cc1448ee11f1a217c49c8e7b0d0a33dc0688423084a196c143804b2b1a3bba73dc49d0df233dc73d836f2af214aa73dc64308460344212865b050e006c21085590cf61d0438186d506be3dda342ccf701a2108c212939505120abc72b803d04c62164430885f11d620e445e89392642399c34285010a2639ec74186db02324c7c38285a109d533de21180d1084a4e5414482af19ee18ec76d8f612852399a7b0c0331db633dc31d80d10846109432d828700964e54144826310c2209445e807b089e03e47574edb99ee18ec0688423084a196c143804b272a0a2428d8685006612641318861104a01ec03e8edb032e04048174edb82023e5a342c42301a210949ca82af1cfe398c3a887d10fbe1be43b58ee109321f8c11287d10426130408793090d0a39d267bd5bb19ee14941788eda99ef108c0688425272a0abc1128213020e088432d82872b76146c0da801919ee3e147b095bd06ce3a3482c8edb032e03e45614f859f4e0d9c7c24f6188463d84adf8325157657061cd8ae8ab7f108c2128b75073633627b0c425083e56fa67bc423084a4e5415782250426041c32d82870032107c1ec95bd01aa33dc7b084292b7f337457683291a093d867d383651ec133de2108cf70852398c7538f4701f20ed45754cf78442084c0da8421083e33dc5bd83b51e8e39740cb8f56ab7b108421295acab7756ec0688423084a196c143801908423e1c7f595b506ca3d9c1b38fab085256b4210841f01aa33dc1da8f48ab7718f421180d1084a4e54ad2c0412b4956e66ba83a31b9556de31182e0ab6b0b8c17280d51e9156ce3b1867aa09b1084211957906be1bac82655b18af21b6c3a08702ab5f02840518f492afe3f1a9afc03508a64d7c03d55ad85ee56ae34c82e0ab530b8c17280d51e8d569e020863d2b4b0a24a135587a64e231a675c3a3075233aa77ace912b0e3ad203fc07b00fe014c0c88ef49f1b3e3475380532b1503562108423084a0b6c06a82d8ab4718dc31e8fe4ab43223440e559f98de0c9463a559d86e60dacacdc42108465666093835eab2f010c0d48090ab2b05b4a759593a6160672ac8c9390e05563e029807cab1b00f40c882a52a49562e07c807aab1314743b74f4384c2245417195631e85561e0299585832201f2ac1c0a1017d56067708423084a1924327828700ca39b2abfc421084a55f635180b305c155ee47d892aaaeb00cc9a14f778dba1b6c7bd85011eed55cea308670a8b71a3c23c488fa8b6223a813c4a3206615f48134f01a06607947805571850e18741af556f8ac2388a78cc6331e31559623084e911e2231aaafc63728c64d0aaa5c55d1c613cfe31d82629e5f157c2b08b3696732ce4565855d16793cae99582609e47175406c820a957f2afc1ce8ac09e43045caaf4f198dba3c6278ec7e3098a08942608ed51d6a3aec25186d116693b8621184251d2f1994038828694db00f40c8955e81ab186c00c828681a355d406a8f2f01a23c8c2498e971e56028c5368ee110c220bc78bc0ff017d3b8674b957114db29b41768f1681ab034424c8f2281a3010431e80d51dc2034422988bf1176218c49c826304ca559479083671e3a3cfc1d395730e05513631e8f3b8082390a79bc19700f93cce0518c429b53193c22d483580ce11b240ac0a90d1e11ea06ad57d102a3cec41a885f127200f44308839028603547998da91e7d3cce06895730e060ea478e4da9807a55f440a8f3b106a218441c81431b523cdc0ca8f1c9b53205428a8f3a81ab205406a8f3a906b55bc01e80d504c9205601e80d1102a3cfc31d88351b52253241ad57d007a) (ReplayFast.packedGroup 6 0x42404084692006128c6f54c5d8bae176c2ec905f18ba388cac58c5b0b425494715558b843a4ff262ec21d27fa417c62e952582b61c8c2ed85d92a4a0dbc24c9581a0ba14ba62ed5810bb6176462e5585a6aa376a62ece270b3e3172ac0c5db0bb216742d18c58aae3175c2ee85db164e37e42648deaaac3175c2ed8df8aa4b175c2ed8df9207a176c2ee95250bb637eaa92c4c71bd5348e3a085d70bb6158469154c980ca02529d0c2fb04d94d0e09484fca0cf176c2ec81130232045c7648ea50dea13f2826c0411db20a8c826505d888e4d82826c635284d3a6e75c846f1d3540e60338468a0673b4c82f8fe305e218d4151953a8f4b1fb43d2502f8f1e074c1ea46e18dc21de41a6502784ae0aca80ec3fd274110d621a8c4496bb2d545ae8b56a00f1d5414d86729e5f200c9f54b399e5e2ce27ffc3b305bd3fd602e826c9f6b183427548f385e63ed2428c145262620b202fc05f10a1221e75388f3110d3fc6274800908c13f7e17982649f7f1e0c2c84fb583c64c5c1324fa7a8c209827cbc0a3017d3e36327805308bd3e1632894c49ee3193c3394f6ba8921fbca64842a9ec356443074f539076050a7a7c73d29e921d601c803320cd0b1e43a860504be21644388111058d21d61a48875110a3d1e42f825c9e874f042294f1d851609821a3d2ef10b50b1e1a483470c1a002c1634f0187ca1c12770c42b1dab3a1c3ac4ec18c761b74131834b1ceb044442c426b9cea216413186050c020d2c433826a9ceb21940888e749d073a0c7a44ea782423a9a75dc63d1d6b01041324ea78dc613aa750cf2312553a761bb83ae9cbf010431e8e5e9d2318f42254e879162255a42ac34d11122152741c2fb00fd02960528055001939ee2be84ea9ceb09ac736c60b0695398e0c884509187219413642e780fe109420f82e7118519d633a863d1d5d397e22988bf10c6010459a82629cbb014414795249abb02441584cf78c7e19ea59ac28b00fd19d633a8eae91870bec2148cdc8ceb010403f8ea7051a509a06ac74f0e05034636a870280ff230c31b867500fe00cc6ae80d12686218445e844f1d5d03466ae807f006601d433a88c30c6e0344770934310c2209445e844f19ee562a03fc67501aa0344211842500fe2cd40208e5d2b36187414380650932399a72ec039007a3a42723c0a30afa11ea59ac67501aa126433a88c32686218445e8b351ec252344614b358cea230c9a18861117a0344461863708a656d203fc67500fe230c31b8b351aba3d9c22988bf10c63d0a6aec6750932035259ac07f00723a8206ace7b00fe230c31b80d1084610946ae80d51ee2097c42c8861101a20bc45e8e87166a39d403282870c3a566c72384531f9d391e24e8ec11e02558259ac0d5118618dc068825f10b22034743885b101e218445e882510e23b847fa864f1aba014c227867100f63f3c249832910fe401a06ac8c30c6e03547438b351195375630e828681ab230c6ae8dd50c6e03541304dd5918618dc068825f10b2218442d880d105e203c7438dd52b023d726eac0d11dc23ad407d95829abb230c31b80d11dc2357403a803304c22164430885b101a2094417880f1baa391c7418eb49c8f193c029867100f6132c22f4dd5806603447708ff500a601ec07c8ec09abb01fc0688421084610947238e5d1baa3dc473a8d5d1ea53976723807f01a23b842108423084a3dac7368d5d1e9d391e03f80d10842108c212861b0c460a1c00d806506be397a6eac8c30c6e097c06ac85b101e03526aec2e100ca0084ab8493392662cd6431825e8ceb0a8c46140d58c9e3d7203fce47118601fc0688ee10fc608941098425083e126424984c1021a035475a8ec11d763c7436884a31baa0c946ae40d5844a084c7238499021a124c24e8e7b1daa230c31b80d11dc2108c21292d904ae086c59a80752a8a0194022958105120a1c130861b10b2218442d88c1105e203c06a80b5005619d405095832ac203fc7fa90071e021a3c094847b204e11e233ac8c31ea63d1c07f86d10ce903567238499093a39ec76a80d10842109406a82f505c2026c05f80c301fe398a59ace4709320894109810d092639ec76a88c30c6e03447708421084a2cd415480f904c221844179583017e397404d95aa9cc740cc0f48fb49cbb39ec76a88c30c6e03447708e9d1e9e39747a98053055203ec99f4e4781a2398c7234f779d5e0bb47a44e479daa230c31b80d11dc210547bb80750552098442c886110b6203441288bd101e113c7238fc11d5e33dc21d864f2b1e56bc230807b0ce608d40b6880b01e20474090884f11fa542a7bbced5118618dc1328ed5118618dc43088bd08a63d8642d880f10c220bc06888c32b0218dc7578e672b5e551403280bf01860a247c380ef01fe3f3c24d8fdf03ca3bbcacb8fd90eaa19ca7aec6d10ce13c4e15493429dab39ec01c88c30c6e3a1c465886304be0a9c7534e878072010475780d1118600ccac0803900023b8424c84931d6a3b0475d84a308bd230e461807f00723b52461ce8701a2230caa2828900fe097476a807f1ec23d7405080391d0e218441788bd017e03fc81c84992b463c4a7b0ce8701a2108c21288c300ca0a1c30d807f2a8a0a2421080d505ea0b847df809b1daa00e412e8861105e02fc06180ff03d240e424d905c9d0f01fc06882e305ca)))) (q (q (ReplayFast.packedGroup 6 0x1045ec4bbd977a04fa5eccb531fd218f42c4813f0312088c3e782150fba0d9c1b2871f04c63e9421983930512256a5ebcb531d223fa25a9c5890a1a412c28c9057027e149478881931d1606bc80185350a3e417c2ed8215043a3b640fe81e5188d26fe02e865308bd207636d89bf263d16262c48fe9103a2d4c82b87dd0f9e1d9ca748bd70926407a5ebc1af200604fc5eb905f0a0e412c29a8bd90946125c81e4bd98bb617746918e1697af04fc2be904b0a1e2ef678881951f492d4e76c8215043a176428985010a36417c8258f1103fa0794249901f121315f462448a38bb21774251857d18a920762c48fe9103a407c451881d203e16247f487cf0fba415c3b3848f1d163b6409f8189044e175c2ed8215207a042407d8b3891473a2c451905f1db2089c10a821d0a363c440fe81e5091e40f408480fb15a9207676c8e8b0b123fa410a821d0bb22074484905f177a140428d904b1e2207f42be8b52977b04fc82b94e9032615f4788850f209524262c48bbc9147242409f481d9d163b642c48fe9044e085481e810901f6228c40e849d20bd2426289852120ae064c788481d8afa207482548a38bb22ca240ec13f0a1e3c440c9850120ad162602090630c72114c45d89390b121b6c38190630b12228c40e49078fe617b45d0875a9147175c2ed813f03121d0436d863908a622d4475811909d2157c5ee481da0c6162436d881d0c72114c45d8939117e20c478889070e0a228c82f851717b2415a02bc0571015241e83185890db64b42451c5d90bba15f42d0901f287e1a5c2468f5f1db2026c17680c28b132074831863908a622ec49c88b5022222fc09f8e4f0bb617342ec904b088e4d847c086dd014a3c44282850b20ae1c0c82f90630dba04fc2af85610bae176c38285a102c2316a052c6dd107618e421c893d022e1c14381822d037a1b841a6834b0b4216241f2816b120e242444688a3109e0e1c0529448903b418c31c8453117624e445f883b116a044421c813f1c9e176c2ec8bd72096111c9b08f810dba534482f94e90a0a3c4449e81170e0608b40ed834b103a168c382481d8bae176c2e685d90bba388c70d81732a16035c47c881ca9d304fc3e785d70bb61f742ec90570ece390caa58e249c87175c2ed85d91c85534683185db0bb2111c9b08f810dba22ec49c8639027e175c27f90570e06390e2af956e97af418c31c8453116a23ac36d84e509d604647888bd720be3e94831813f0f9e1f743b48e430aba145c82b4e438bae176471885170ea2415a715c16d047215743f693df0bd92f5e83184df0b361124293863908a61b6c45d8939027e06242eb85db0e062d463a08578905b019c9b147d780a2202a0d7c5db0bba40e209fced9105a06bc7f4803b16a2417c2ed85d90fae412c22393610a223e047888117027d1f5e3eb8b5102b6417c715901f0afa1f5c10e93fd0bb23c445a9c1e5189106be3eb8b530446176c10a85dd0a1a1464292904b20ae06bc29a903920052d4672185231e2200dc2849525209520b6416905f16a2056c3eb4b51a0c6176c2ec8f11006e2d4422393610a0e3e047f4811717ad2d468318f11006e412c08c849d16a1390e24e8fe8905b38ac80f80a32ae20bc47218f1103ca030c416931329a1390eab882f120c653a47f486391c8555c601b803b1e223fa4a74ce2b203e143c825857d0bae176428d90571c02178424c903c98bf175c2ec8c5f0ab63182a68c03703ca051a715ce2b1db150fe2ec85dd27ab02cc351848c9c5717642ee84910d2e124c81e848d1fd2026c059803b1ebe113445f883105da3c5a09fc1e5027e4c4c5f5c8bb08992d465eb8fe88faf1f5c5a890570a2e144c27f85151e223fa4825906317c704645f0c03f17af38ac990453b8a7a14ec25584a926192d463eb849d0ab22d4c3e787dd1fd22f5c8318b510ece18e45f0855b1396112c45d89390e06176c2ec84e10dba412c9b08f8097c32f5c83187dd0ab21f3c3b385d717de2f663a88fa497af3fa4ab887d6974f175c2ee8ba6977b125c7f440d781a6035c4054ba797ae156c5ec4b518bae17645f28b530f9e1f7482b876716a12e96a1f879e96d7176c2ec905c96a3156c5f449bfa7aa1c123ebd05f0fae1f3c3ee85d91f4a2f843b48be30f7210442038ba7137e2fa42cf8b5a937f417c7d287cf0fba2f843b48be30fae1ee42088407174e0ff48318e4f044617643f9874516a227044df8bbd073a0e9c5d294d116d52d462e685dd0b3e2d445a5877d17d62d625d3c2230bae1f744e289c317de2efc1ce83a7174e2db4a68c6ab0d4a31761c9839506a62fc613c862e97d71adc26394e897c7417c2eb85d916ba085410e816103f92f8682f85d70bb22f843918b5d96ba2f8c5f285a317d52f8e2cf85a117e12f867d2905f042a08745f0816103fd2f8611187dd0bb210441b1840507262f845d28bbd073a1c7c5f44be18bae17645f08bbf174e0e7438f8bee97c316745e28bad073a1c7ca684bdd8af2415a5a9c5d70bb6176462e8bdb17ba2f8482f859f0b3a2d4c5f187230fae1f3c20887b897c331743e785d70bb61f745f085152b171da42bc4be1893a3fa42ed8c5d1f4a1f3c3ee90570ede2f843a890632ae3148c2848f11209600fca92c1191ea722cc715cf53117d317662e849b092a40f480f9571207a089c2ed82150bba) (q (ReplayFast.packedGroup 6 0x128c24c9030872f175c2ec905b209e15f470085db0bb2156c6fb40f19c42393c82d40d7827e408c07880d70e9e3e52078c7cf0fba1da206bc0d30a36405a069c5d70bb617647028e0b1bfa53b42cf8155189d013e62d8813027e0e5c2828537087218d401d804f01a6403c81186db08a622d442b85db0bba19443278f2d08de3fca069c03b027e18d421c85050bb617342ee80a30bce393482780d312be035c45a88bf116e203443288c1104e20c4407847b08f203dc2c082ad01e23fe42378f350ca201447c2826d2a4619cc33887290d7205ac3a4853881e3193c02984a901e211822f3c03b1c8e138e466845281a714147228e7c809f316c40983970a6e00ec09f86350a0a1824069900f209e028c344868d08a622ec49c804f1cfa1414827860d10a5013e28280f9009d03c6339807d0e861d24abd950a809f035c01d863508a622fc41880f7116e203c72685cd017a077415488d526be1d0c3a4804f2619035e31a804d01e1034e3068c5b10260e5c29b803b027e18d42e68453116a22fc47588310c9a392c8118c571ce6034c275800b0012046c08f80d70d76081c07b84b301e303c4154935e8967237c25740f78076078407b80bc840f131424f40d78bb217746f640d39c9600ec31a8453116e203c45a8865101a18242ed85cd0bba1dec2bf80d31f1a3fcc2378f2d00a20a747c2826d2a4619cc9af86710e521ae40b5874901e203dc98640d38ef6392c01d863508a622d445f84390ab21734069956109c6081c06b80a10d21081e2ed85dd09c63a2c0068ff300a211bc79640d38d7615fc3bd803b0c6a114c45d8939117e20c445a88eb101a18342ce86fd0e861d24493892b122e229c06984b30bce14f476c40d3840e034c5d385f08bcf229c10585e7095d315e409864d2046316c1cb8537027e183462b46918d76127c26286909087210c49b4ed98c1a18247f84e8b89c611644054ba78076167c5d34e45835236563e785d70bb61f74ac54c57807618d422988bb1272214a5d3c4c90179193662d8813072e14dc01d813f0c6a114c3e785d70bb61f743268ba71d1e06a4ac54ba7917e218c01d8f128c9b18344098c5b072e14dc01d813f0c6a114c45a88eb0afa13ac00488bb1272214c326870291ab18d415486728c9b18d422988bf104e1d3c32681891cca0aa403e48538e0606a4326c5d70bb62d4229bc13f1f963fbc29b874f1f15179621e8e4711aa214a2f1c5db0bba194432785839e4e11bc7e245379fde14147eb86db027e18cc72285590b9a14dc30487031286203c15186728a6f15f436d8633087a391c46988d5127223c442986fd09ca13ac325864d0c9e1e543cc817128750e5e62d8813027e1f3c3ee876718ae3f2c7f78fdd0e9a14dc79385831e4e088c2ed87dd0bb22a9429393611ed20e5c6ca83771f15160e328874d0c6610f42be8fd71d0a2e9c36a8f608a6f3fbc7ee874d1c8a176c2ee846f0a6e3f1229cc5830b024c3229bc5d70bb617342ec85dd1be6382c7028dfd095612a42f285e30b06160429c85372619315e3ee88130f9e1d9c62d813f1d16315c710c74f0e9a3e8262bce2118ad3ad62ed85dd1e7211bc7fd4e8b827e3a2c328864f18bd3a2e09f905b0fba1f3c3b38c571c9f1d547d44e218c6a182c328864f18be00ec9ec4c5f8bb617747a0846f2009315e01d86350872176462f902320b6114c45a88c11c9e215c7028ba78bae176c2ee84731c42385c2cf855d18ae05545d34e858bb617649a14e4f8bb6176430686d51c8e4d0c8274c5f807618d422988bb1272149c31a85db0bb204a406884fc98b7406c40980a3027e418462f8c5b1fc618cc22988bf1062406c05185d70bba127c26e80ef05e202fa62dc13f20c218cc3e787dd0a1e146c823876720a61d3462d843d0bae176c2ec85dd1c9e14d47fe846f035e3cf47428051053a19cc496893110162094271954b00f9393e2ed8dfc98bf316c0008005007600bc7f18e850a1e146c0d7904720a63ff436d85352ac9316e2ed85dd0ca2193c79e846f1ff9315634c86b28d2312bc4538690902704fc4098f0d1dfa0bc40518c5511d618dc01c8bdd10c220bc45e80c308a607a47798eed0a1a0d8c7838b531dc9315642c8bdd8c6e00e41324b538afa3a9a409c13f0a4a144428e881316a602845ee9053208e406c7f1843f0d1e18d401d8453116a22fc47583651efe048437184e9001a215c29a804b0c924d8c7fe4bdd827e1494288851d10262d4c0508bdd201e405c7e586350076114c45a88bf11d631543068c5b06ca3dba62dc511201e10fc28e90170bb6177409084e9001a14d402584691fe53156475843f01420d947b781210dc613a400688570a6a012c32493631fe52f763478bdd1fae15f472388d311e23a9c1b28f6897bb18d401d8453117e218c48a4b539e9a3d447aa8f5b0c6a00ec2be8453116a23ac75383651e89204e2888525027e18dc01c881317ba0bd48198b530bb23f5c7e5857d1a1d2f7629285110a3a204c2ed8215043a17641008bdd1fba3f5c7e58fe31f5e15f40f48c590e3e317a5eec0390c6e2d4e2298637117e218c75a4813807218dc17983671f5e3ef47dc8fb30afa114c45a88eb1d4e0d947b245899026113209fc58916a6415c09f8bd98bae176c0c48bd78e3e15e25decdf9098e37ea5a9cb531fd22f5c45f8863177a) (ReplayFast.packedGroup 6 0x178e0f285151fc514de33485e30a6e18d401f94268a6f0a9c31a80410a6e3aaa2f1c51d0bd111be2be8fb51c8d077e251857d1bd9013e02788fb006618dc99d85e3171e077c62f86db087e013c47d8033055218dc23783970b9a19a442c886110be216c4758839117a24e4407895f0ce219cc2c186cd0e9a1d0c75a851b0e9217a20efc6690d22013c47d82a903be29b446645e3809e23ec01982a90bb61764334844726c2178c4168c5f0a22140c2f48f2103263ad2416c5db0bb2111c9b085e3105a013c47d82a92aea217c49c8f191d6a00cc36e86370bae176c3818f2110a71d040c48578905b013c47d82a90bb6176422393610bc655d442f89390dba18dc33485e90a0a1c0c3a68eb48b07176c2ee858283bf046408b81df171e1bd42f1405fa62a2e9a027c1af0c6e017c7fb8669093212444298fc5009e00dc29b405f835e017c7d886d1072e18dc15182ef2ae6097a02fc05f072e19a41b385e9007a315a0efc5db0bb2044c08c84fd171d017e02f861f18be077c2ed85d90db61b745c793610bc5077e33488df18be18cc01e88cd0e9e0a9caa7826280bf19a446f882d119a0a9c31b803d04c6218445e805f08a63f1202fc05f0bc62dac5c788cd007a0a9c31b826310c220e45948eb5105a077c28c86db18bd2ca608c8eda83bf11041538637007a098c42f893910b22dac5c7843f1e52095c1cb88570d0e191c31786eb1651017e4168f2900ca01d423787e1044e088c2e687dd068623341c98285050e0a249808637287e3fcc21e8c5b18be365408b803d04c621644308111107220bc71f8b8f0dc60d2c1a6837910a60bc4051880b018602fc0dd81df0196017a71fc5030286065475a4e218222215c1a686871ffd365633488de98b719a437c836f026e237a62bc6370546179ca30826298a74c0414345e38bb617742f14749823213a40a184eb0e061c140b687490eee50ea237c5db0bba39242378e4097af55341314ba7807a050a1cbc6510c9e19a41cb88df80b6214a46ac04127b1178e7b6846f1e350e5e1118215072e04dc0d8864f0ca23ad446681950fba19a43e7876f0eaa2f3a1cbc6510c9e233446a8b6b072e23ec46f8031171e04642f14b8f8bb6177479a846f1ff1237e46f88d50cd20d942f448df8cd22e3c2f4815b11bd2e3e3e787dd0cd21da41cb85d70bb604dc9d78578872f1f3c2eb85db0fba19a41cb958b072e23f24dfc2a704c523f62eb85db17ad0e5e46a8b6b0c9e06bc7fc88fd072e00f408c8651119a18040c48143262620e445d8949171e26fc62f4b8f8c02182c06a48fd8352237a46ac8d5072e00f447e45e38322193c32886010c16398c0a185e3107214644a48b2981aa317a47ec6510c9e2334153860104c6218445e88d511fa18043e785d70bb61f7433485790ed226fe28c84530bc523f61cb82230fba0e4c32786510c9206249d781af1e523db49d482891e41235611187dd0726194432788cd0c02192433482a711be06240d488fb0066098c430882511aa3ca403e804b05760a1247dc5db0bba39bc2378e5a91bf14743348d9491ab176c2ee8466919b176c2ee8f8f08de3c7a453c2a92ae9214e2ed85dd1d352136432881e90870a441548e5a8b03016c2c08ed29027209c46546918d2217a402d85251d651a46348813f0c6e50a2348c2a3027d193603294e48bd3016c74a45e78c6e0a8c7ae4581a09a1274759453f83d2030a29cc84d126d11ee36d870280b700e409f8637009e17642ee82f10952218441788bd0d2e1244249848d08a6026c78b8fd2809f013c02d813f0a46145c24e80390c6e11ec29bc453095722fc43184a9807218dc178932888f700e431b85e31fde3f7417882a30e9a11cea3182608693128c4df41e182220d220b8c5351f1d05be3288051053a09b208ec637266903de31b826081a70ddc793405b809e3bf402d849b1e0a128c782813f044e08542ee8b8e80b7013c02d803b027e18d42298ef7009e17742ed846f1dc622dc407839709363c1414b8f5c80b71274779404f827e176c10a821d0b9a1774409804f1e1a3bf471f81fd1e2a10f4051863301a63bcc01d8453116a22fc45b88651182209c418880f0a6215641cb805b08f61a24346811d1dee11bc0d78ee31cb2014407b829d10164e2403e826f02de1d0c3a787491086067208ecf151e1a3bcc319803b08a622d446080a3042a08740fe855900b611ec34686890c1a11dc21e85db0bb212ac0b88df70c6600ec22988b508b20474405417189be14ba08ec1710c6600ec22988bb121e24e471f85db0b9a1764783844726c23b9408e81e10e4e1c0a0f0c54111fa23e4427892903c217a42d3405b872e18cc01d8453117624e445a880d087a38fc2ed85cd0bb215f42c08f07088e4d8477286dd2a921d0c3a488570d1211cc49588fb095214fc2a0805b08bd12a62eb85db0bba38542cf8c52872f176c2ee86510c9e3b8c2378ef681a73c5409f87cf0bae1f740698f0b0ece1d3406bc0d7189e167c70540d78bb23812069c5011e0e15f424c8227042a176478280d31dee06bc29b8e5881a717642ee84a31bd9013e4098c5b009e035c1cb851b0a1e1f3c3ee876701a61764822857d1c090e5e62d8813009e035c287813f0a360e5c3a690450afa089c10a85d90bba37b42548ffb035e3a0424c90310a6f042407d8b288953))) (q (ReplayFast.packedGroup 6 0x1f34a6f45398b9e14e47c055db883206ec3bc950caacb1324a80c7792a0153a6ab28c76a09b415ca748c7b15ea0c846714fb592ce413463d8fb515e9576623580e706193fceaba80711fe5575e1f882deabab38d45f98e2d8aba38b2ae9cdcb0666383aae8c65300ba513c13655cf8af213fc2ab55cd9b92361c1cd8bccab970ccc19a8b20ab93072c97055c787820dbaae2c7f527d1570e1c98286ab7f35a418d8b3e9d1b3a341998335063a2bfaab0c06d05094fa611b93e8aa4b5584a9255bd808a0242addc0630aad556611c8f8ca0af556419a831d065e2b6a4b3d05712ce0ccc19a8adeaaf755ecadac333063a351aad5c4db1c11548ea918333063a0cbc64255a98f261c12ad1d5a3197e0c5c6ab55a3863a0cbc6435571aae25656199958d865e32b2abdcd5706323722a91d52319620c64646557580e20a0aab9c32b197d55c665f832b1b9155be70785611c11559619a8ae0a9231fd411b94909d0f10ac743875aaac30cd41998b1ca8930864a24830caab3556457183171609556618d832d1919552e564831b17311526037854908d954fe596831b1aad54c665f832d1659549659683311b913a367468b1f06322c12a91c32b062e352a82bd05712ce2b8aa8cc5b309da149a0b7c03102dd50662d194190bd95436394816b261953d63f982390ac217c268dc5610abe346aa79cb891a4e157468e54e9a9d20c8c19d8ae6a5db4bb413654e995b20ca4637501b847e4d8a5c5ce4d15dd2de6008901a968b2aec5bc8b8b168a53a45c254ed98ee0cec57754e98ef23bb2a72c56d29695346846808d16f60c9c5ba54b79a2a0ea467f54a18abe4d02a48c3872a7e10aaa45ce4d16fa023457754639a0e0c9c1cd8ce504e233d2a2ec39d16ed4d0e9a1808d171151463e687db0e3a19e43b44461901a1182a27c86d11924d02a24c3c7015e50b2a1dc3c705bd4e6e11b939aa8732aec19d8b5ea6534ca457753dfa7be17c2a13cb7b067a2aea9ecd3d9064e0ce463753d998ea0c8c66e539b8ac24d8a9c4c21f020d4d3e9e4934f11b94d8e3fd945d11b94d862b884dca69333fc1938cdea687341c99dc33d15ed4cd63be9348a6530ca466f531786523392846d08d06520c9c576508d99ba0cf4573506382b60dca830c18504e20e5282fc27128150316394875a8183031400180c0a0b7019c9cc505786620cb4658504da09a2bb419c8ad8a0a733fc19c8c76a09b0cec19e8c74a0972e842f8504781be3fa281ec09b017d24ee06f830c923b247449d86d2a0670c94671501f86121b2a80dc0190121400e1068219020d05be028816f109a01ea7ffc24303f53ff63688d12917b019c23546718ca219c4496893110ca22f497b84529fef1b7408b834c9fe71b2473d4ff1828a002c0614fe98486041a7dec11725f93ed619b8d049f670c8c6894fb18abe56527d2d53929153e8e9c29530834308e40d041998472066206ac63301a923ce01c88f29f1b1674a794f858c7a54ea790c03d1e41236e26488da9f0308cca86496baa8a25aa745c6551d1526f611989bc9023167c408405b8ab6016a7bfc03d04c53d9601d84529e4715d4aa34f13883a3c8a1ffc3ff289d02663f980989cb70abc78941818302396a722c73d1c890476019811c9ec30a747c24875808221d27afc3e52a313d7612994909eb708cca284f51849a50e246ec7fb11b937f626a8dfc9e7b083410c810c9e5b0a7c8464f1f8906039425e49bf8c6a01044df4f178e7a52da789c6410ec63272788c6550cae1f92786c80b1e17216412e4e9d851a3a72776c5a327350e1639483849db707242ca4ed9848e17e275ac06f08d13a6e10b820f03f93a2e349863f0c5d39ee32e846a9cc701ac1144e5b84ee0e52727c24301ba08a2726c335067a33fa725c5dd01c208a2724c23703393916a7a81850a0615524dec59f0bd926ee4dd89bd0c5d3906118823b046e2ada2f1c55b0bc538fe360862e9bfb16b423f8d95a93e17f410682110b2e1f5443744b1819e132c35b84b098bf094c40385fa98b709244b0951b0bb2528262bc80526312e3e26b8a6d81c2257e127810c92131c7c3b64811837a204240ec23303dd204611981f08bc71fcca754537807a207222dc5d70bb2380462485a31c0d016e3f982391022542a027c04f042a087433485370bc6143422d8ecf208a016c09b849d03fa19a402d905303ca17644af848f1212405a4afd0311146124c80b445b8bc614344af845b093a411a22dc5e30a4a19a402785e30a6a17a408c851f0cd217a41cb804f0bc6257c769845b032a3e8a22dc037028620cc2498499101a406c81b84a308b5257e02785e312be14d42cd85db042a08745368c470a4a07f2536c5350bae176c2ec8df70b3e37e24afc5e30a1a19a4764805b12be06547ce495f8cd2178c2868ec900b6079401b81472626217c2544691823239ea2f1c6690bc61a4246fc5352aa5233608c81171ef120b62ed85d9102f1ba427e45e38bc618d401f88168e9306540c98e648bc7178c29b85db0bb220b47eb86e909fa044c31b803d0e923f740ca8f8a905b178c08c803d0c6e013c29b8fdd0a6a176c38f8dfd1a461d2615195588bc714dc7ee804f0cd217a42888fd70a6a3f743e785db0fba19a43b78f8b0eaa37f229bc6690d22146429b86370a063f5c15181191d66178c01e931704c5) (q (ReplayFast.packedGroup 6 0x54449ab822b041e084412284312bfa34443fb84f8abfb11ac00c82732bf913e62e785550aae156422385f11422342c5be8ced15de304448b862f083605ac06784f9103206f468744b19a2a1b2425894db9a22131c68544b19a22536c3ed8a1b20c21f3498c86c916fa537c2b087f1047217c448d891712a2236425895d1874651eeb14943d28f60312258cae9096233baa6dd4db1a2153ae2038430a9b714cc17c8a1b051257443f887db20c21f3498c8b7d2c5233b2a55c35307254c9e39581730faa1f6c47c888d29551e5e1a9941288b32b6448d8951122e15842e7872708b253ac3ad8927104618cc3cb93269437286c68950538546496250dd05303aa598a50bc4470886286c2a7855d142d150e12c82571275116611c8ad9123623e441f85610e4e05b42a194db033a1164018807aaccf4bac2aa54ab8a8252ac26f83430ded59962779380acc753b468956619a8e0cc4580565f81560b72b2ec2170aad4fb642393ecacb71ddc0de87a112cb25940f7564587d2406a1ddc7790775567e1f483a912a54e6e1d4939aa8ef51dc2bc559385ba02ac083507d85460a2c83e55658a02155aa3bc4ed1e9d4f8ea0493e290f721ec42d5439ab261d62573c3c105b52b662b0832b8fe617c218bd43915b22b9c195831715fd2b9e576831f15cd2b66a1c8ad915b60c6456f5439a8720cb419b832119b950e6acf8331063632129a1c34f2649427611687e90b4615843d2d4770f4914e629c93430f9a4c625a2d645199914e65a2909d268618fc32287cd170e58c45f994df0f9a1ad4564954b065a2dbca45843126e62ea41ec83f1080e10145f6841b0e522ecc5fa8b590fe606ec3bc80b90a712d169a187cd263242749a1863f0c8a18543e694df28720aec159843126e6019404883d907e2101c202801300862d141b7831d066a0d7ca458abca87350e41978335157136365898d8d1b3a35c4ab28c2c82df05bc9ef5659a85e50f2896c2f122594ef69de85eeaca356fc695564baca23492b22cb3b065a34929aed35d0bd95576029955d102601ea84ed34326e659140c493430c7e191430a87cd213a592c21882bb0566019404880130086595e1f8965586be0dbab25c63f2c96591484e8d13056609c4a9f5653a23a1d3c88f50cb85e20b94865565196760c6c6b2509dac8a592c0c4863f209a025c36484dd2a7a427465f564bac965914a76d4ed29d30cbca74564f80ce12f2b25c63f0c8a5914b2596312ae5593618e8335160d592eb22962d268618fc9b980752c964ca4364953d2c9a0cd4688943d19d95936587943d1655592e159827126534ca4b24c31d066a2c02b23d647066a0ca4670564796060c7457956458f9a537c9a1564382d61fc4a1e94f10da221044aa80c4ac830cd45955573965e0cd468a5343aae64d0cab88d12ac7f16b42fb558d841a1652ab9d573268658fcac69525011a2f32ac6d58d0c7e1914b18c7db0f9a1da2ac6d63f2c820cc418c93432b1a355cab7936316595636b20963f268656341988b2cab1b590c06f95e52b19366e1d4839b1b355636b21963f2c824d0cab980df00ea1914b188e0f075256346c3816b287a571426283e7271a3132ac6c3a90faa1f346cb816b2b8a0f641f483e71c6e56346315643ac8258fc18c93431aad59069a18dc8ac7f4d0c6895337a66e067ab1ec5a307d64d3aac6c5c90f714d0eac683332686414aac6d3432b1a414ab1dc4c72c7308e4a6855f78b7617da985c16b07464c2c0625343abee4d0c309861109b21b2c9b1c0df2bc9136612880e109b204329a1d3432a4a4d0c19993632b6a371a9b1d3430666371cab993430c7e19143e687db0ed2023403a9362ac6318fca45c27105654d8eabd83330c7e0acc1388bb90666372ca1e8d74a6872e2c31f86450f9a1f6c3b495730c7e023467f96372c624d0c355849b1a221fe403a948b1a2a15840d0939b26c604dc1ec8203182158de6889633898e4d243648d0aac63191431f87cd0fb61da4b18543582d650d2b18d6311a294d0e9a182b2ac6355cc67f96310d5634449b1c2312916345c2b094b707d64d8ab18d34901be4e346085573ac6658c4b1695732c62344ab1ac34f203958ceb18962d2ae2341284ec2a321390e160b58384a7db08cc1f093eca13b0a8484e5631ac5a55c482953ef8ff64fbc46e562f8fe658a2b16c63f057558ae3938542ac5308e444756278fee17c2b12c16b03394f662de85fa911f0e1c2b0888ea0673a348468af52066341263dcc7b2a464f64682831f19c5588eabd9621a692344ab0fcb7b16ea0c9c5c3561d83060a1ab0dcbcd2c330ccc5dc5617a89208a2b0ac64f2abd584e6e4839b1b0d58460928186ac1f537cabd560d8e520e8c3ad55b58666131cada86c91b8153463fb891d0be1518e0978228a6174c2c0cf5343a8c653449a1827128b9582e2768578ac130c9c670560799ba0ea45ba54638752518ab02c65308c5580e0cf930b0eb158060c28394abff218c13055fd87e250b2afdc04104c5230e4618858abf3006c04855f7aa4a2e2a9f0c5bb27c157d618482b0abe74dcca9e55f1a6e61372af7d5252bd93fd63298ff4abdb2e2c6894d1b9a3653caaf5c2312bd30fac4a955e7a0a6344a63dd52327b231eaaf2c25109b60432af1c0392bbe560aaf0c0390182577e4158260a92b06f4a4a94bcabbb) (ReplayFast.packedGroup 6 0x2ee20b7c05b0f9a12c4a6f816f2af54d761a7901d266b085c1c952e38b0a14b270fc2431e7a07f26c6c5b30b212f1e3958bc69a37083ca3d4cf3928e52f2258ccf30962016c18d831d1591318e2d18c6299e705bc258805b157a0cd45cc4c6387da543c2a0d2e32a6d12c60b784b118c61504b284c6380b6318c18d83191639318eb30805a9743101c9b84541a6e62e842a04bc78b9e4cd44de4ba18f9a53aa2a0c541096205bc3e694df2c95150602d854106361f345d094df0f9a4ccc56a4ba18a8212c43e694df0ac21fcc11c805b06361f345a085a30bda10c448b83f11136543c58d4b778b3e06f44b84b45888e548455345418f9a53ac3e694df096205bc2a04b3d8b464d747c045418f9a1504116805b0f9a35946b58b050fe615842d180b90bda10c41f8891927da350a2a0d333184512c60b7805b2af61f34a6f964900b505be0b78b3d0f9a286a0b7c4b102de3822258c541167a170402d8333096205bc6e34b3d80b612c4a9245418a7233ca258c1d50a8205bc258937317d915060b78541167a4dcc71a4b3d83aa016c19a854102de4dcc59e45418f9a4ccc9b98b7702de1f340ea94eb0d921f3435a8b4518c6387c71b8b3b09f208b42ea87e9019e365c218841b0e5205ac1f885411b692dde0ea84b182de4dccb20805a82df05bc5e684b102de586402d44b183aa12c2588c4c7178d12c60b78bcd02de016c19a8ac282df05bc707816f00b60ccc2588dca959f13bc2ab44b183aa55cc0b7c05b096205bc5678b1116ee0a245d08d1b1b1a150c2b086c91b0e3724540816b021601d4ae283e907ce38440e184349a370be468d4d8d87460ea46bc4d1b81de361c1d18d1a96232b3c0b784b10a722ddc6c683a307522c446bc4d8d96ee0a24262816f096203bc17c8ba11a3703146c34ba196ee14e458884b096ef2b3c58bd57100b505be29c805b09622b3caca833302de0e8c6ba8b118a86037c3ed8b7682df016c56795b506660cbc25880ef05f22c440b78d74962314e402d84b10a862b3c5888d1b2b292c461998a5f27092b3e0ea84b180b6549436485df09ba54f42b082390a724d2436186c70f9a1f6c5678b1109f212c49aa84310af209141ec83f1080e492c1d18d8c96232b3ca98805a959f1b242ef84dd2a7a158411c853926921b0c363805b0f9a1f6c19a8b1109f212c49aa84310af209141ec83f1080e492c1d18ace962353a402d4ad98c5618a41ac8357296600aa062c23915b2246c4a885610fe605ac44780c5287905be11c8ad9123625442b087f702dd070e20881c296170e8c5d04acf96222b3c5858b17098e540251cc9b3074628e2a61c25904ae096ca61567580ea066ab39ca15142218bab38c28b236959be32a867ea7c309349f0566d82b606ca02dc05b1a2559ae12b82b0acd3187431186caaccb05ac3949438acc7083c2a941c38b9654ac0e281c325c2400ab2cc919128e1e72a5cc5c70216043479e94b903fa010ca8e547b843e04325d0c23915b22e842b087f328f558de2778552ac670834219550589925412afec287056157462b8871f2a3d418626b810c89e713cc23f859080b7016c3e694df20c1559e34986b2a9e7171c10154e584ae096c1c854b78b8a1ee2a49cf5f07ca06eca4953498caa19ea02dc05b269152661938c0ca6531c7c3b5506180b64ca271fc6c51c7d2bae1948aea9ea315d43b545878ad65992257c587095d39361ab83d29a3b305c1f58d2c9a371f6c22c405b80b6344a68ccb830c5d33d62e193ea99e71b0c3594cf18e1a547a129c25326ad2dde1388b770721286e2dd93ea80b7016c9b18a1a9717539445e8f509437016c9b98b8a88b309c422c4a178e161daa02dc05b1a2111661a9839080b7016c22c8b8b01be286ca0b8b7c88b3285c47c8458942f016c36186c70d9214e43ed84590ab2285c5c585430c5e13bc675c5530a9e060c235445980b6116429c8b8b2c6e33aa677ccff073633b2675c5430d861b1c3e686b50fb62854317870d0ed233a633496389707111c221854e88b3116402d87f714361b1c29c8ced2c6619ec68a96592c512e06675956682df05acb219629018b05bc062445984721fdc02d8a1b05121b0c36386c90a721ad43ed827119fe28545088d0b296e58cc7268d15082e4e6c31786d52c0211646864b7786a60d3c9c280252859161612d84470dea18ba258c43126aa409c10782112bfa155c22384ef0c5d016e36494db0962016c68887cd26321fdc5be858511f315746864585943613e42e79357045617c448b8ced0f9a10c435a840707e2343468b8cf90e56550202dc05b1a2115063bc81bb2619016e25886c91436536c27c87cd26321ad42e787f700b634745c48d1929e633d40b6823908361cac2f8891b122e23e4493854109be1614a6f8af68b0b173c3ea86b5019e236c40c84710b0e06e42cc8d2080b707543fb84b10d92286ca6d84f90f9a4c6402d85cf0faa1ad45bf8b7715762e0420d81730e5208f4067855b0be2236c48d891708e223e449388190a82161c0dc84df0b322e0a02dc7f709621b2450d94db09f21f3498c8d1b047217c448d895108624d5410695d1047217c448f85cf0faa1ad46778cf115d2016c39388db09be11c42cc8cf30b0a24ac20c83f119d113e6a4c8271129d12c63648a1b29b61f3498c86c30d8e14e43ed90610962))))) (q (q (q (ReplayFast.packedGroup 6 0x270e1d48b4893670e741d48ba8838708fc11b89c282df1f543e686b12dce037c0e1849b282e26cc521802502de1c64b7087b9055e0ff4a164a3994722912521c1c32dce26cc082808301be505c24d85430d561ac43e687d50fb64e1422c87110f720ff452196e10ed60abc49d942d2a6200842b4818694875b9c35880df282e05ba4d9d6e701be070ca0b84910932126c2a186c90d561ac42e087cd29be1a4c3ea86b50fb6400c9c48a650cd2591438c876b0f7215641fe8ad9004a26cc16f948300b6432c1998a430736272256ccad92bea02d26b8cd7107362eca56cd42d04e62b645e3c163009120760de859f1039070eb7380df0d621f543e6810b2dba0abcb22871903860094a1683fd296d070e3e696dd2c8a1c6408587db0ed61564b7382af12761ac4334808d0112020c06f85430d561704a6f87d50d6a4e140e184591a363cf456c80b305aa171424f87b9294e146c1ec856906de0d0c02d8bc71b92371c5dc95b52c712f1e35a84170666365c3fd8dfb189a380c6c38bc71b59365e5f68e291b2e36d49938e2eadc7371cb718dc8adbb042c0468a658d625b72530c333150126ce53089b314d258ec5324ad98faa1f6c9c2802b15b21bdc0949534adbb5b840b74e35adba2fda541ca831c6a26d2b74c6372bc55b9e35887cd29be55ec02d56a58aaa4e0a51cd6a5075228e26bfcd87098e35fa69cc39b1a715b9611b819a97db365c1cd8becadc7131c6e056e18f9a1f6cb6fc7190ed133ee1f383dd19f53176a728c5c97e353940c2960129562fc2af1c2ed2bc55b761d4839d174536e66258561169d319e688856116f92d5eb46823704622d5a619cc6707be0fac6194c679b720f7463356db89e215e2b6cc1330a5925963bc81bb12ca1e8ab5ecc2f07362d6a6b9c6c70e225af25b1cf5b16c6511a5dacbb5073635cab64c5592d91291652289caadaf5b5c1ef83eb186d5b5e63683dd1b7d5816b028372adab022c15d56d3a11e03e48784d198b0e15ac68c56c7842e087c05a92e696435b1c19e8b20ada307249fe56cf84b20bdab66c05d04dd5b2ea448916a9e70584101549182c253ca5d5c7e90ac22eaaa17c137033915062a094469d0f16f43dc4d3b8e520e8c743866902d60e8cae2942f29212c3669d8b0cad934d349c14ad187be0fac5684ddb8faa1f342de8dda95a708dc1168ad2ad8f2c841928d6aad8b493c3a69250ad87492c963874f25895b061fc83d4ad7f1c4c1b54d4d847e17c2182c2bd06092c8e6a68b22ad7b1a4cb57c6ad0c5d34eeb57833d1a75518ea31802aad770aec1598085050d5abeb578d78ad6b100c21853a582a64e92b02c3f92ca94cd63ea87db07f23cae1a7933507a52c866f383291a9d2c5609b837296270174b024b0d961a3cac5894abf962a2afc1d483a316192c565908acb07362c52b57c3291a654b4e513832514bd34ee1928d3a9e570c9c57d4d4d96120c9c5a046859a9a1a14b574d4d965a2c741938b0097332e646a68de5064a35a26a6d2d31a992e66b5a8b3e95933cac03e46079592181c560832715792b265e08ac9064a2e62b5cc5b309fa14b2b5bcac3179a0ca45c856b5a5a62c826b0c55d1ac1357e2b0855f1abd2ce60c48b38ad6704a429356b1a18e0bec8685697a1325a5c92540998da20262b57cd57064a3722b56c2010a2e07eab55c40d05ed5aa6206814d03f52d265a6839d16915a9e5d7839d173d5a9651c839d135929ae01c90b6948b29ac1cd8a4496232c445e54d39864e34e2b51c71106a60daab50c0e120c1518e3f187e10256518ab41c2cf016957260e795c8abab1fe42154e358ac229e2716c7f50855377661e8da307ca378a6edc7230f712f7e1ef8c30978757545e18bdf17d92f0e2b0855f1c512eee5dd8bc31bb65a0c5efc55b17bd2f0e5dd8e351c5a2f0a5ddcddd1bb65a0c2ad8bbb064e2e526edc5610abe376a6eece35178615746ee4f6190ca3d82b4fc0e109793a1e3fa8e8680e70374039569d80a64cfe019933eaad32ea41ce8bc09b37366cab4569b80664cf412e51ad80a601448d6569989e2154ab43d6871b92383c1d48bccad1b08fc119823916995a1eb43968d07460e6c6e541818302533ab4bc19122f55a561289308ad273c5c9c156918c824d22b47c6432691197632e8466a713083c9c44bc397862fcab0bc6112c2d5a366ba968b864e34d2b44cde7187e0f946d24bc397860c9c5cd568797725a161938b90959f1f6c5674d45864e3512b41cbed2d022efa567c557159e111c71f5681864e2e5aa77cbcb0752382a9c1d4ef2705599e0b6816b1b014d365c19666a64f4d34993889eacff2efc1168c3ca5c71bac9714ddd9ac20c9c6ee567daa02371a6edcddb1abd59ee5428a7b0ab629caa80d5011c1159e63fa87f91c1d59de6269661864e3082b28c4c50215592e6ac83271c1d591631f9348ac831f8c3ea87e10f9a3c449a496178c261b2a27bc7d50fb618a437b84f7005552ce3f187d50fc21f34a594e359c6a37841938d66aa030c9c6aa4ddb9c520c9c6ed53edaa024fb40b7805b0f9a4c644b355318fc61f84184830b2c2d53b6a769530ac33003c00880ecab2b01ac23555738d3a0b72a80d3ed00b61f34a6f9570a9d3037c63d53ed82de016c3e6931927da5492a59d3a7050d51ee1ce9644a7db14e40b7808d26920aea258cb910632) (ReplayFast.packedGroup 6 0x195c39a862e9263079446988ff921e169a476c5d50ba6173c70b8e1511cf200c2fb48e58d2a1a5c2c846318d2e18ba271c03b09c622e223ec5d50ba202a4347847c8b7357fc46544d18ba2173c2dc85c31c01133e323863109a2133c24a8fc8899f18fc2678fe691c31d44aa8463189a218c431f8fe68c631344a9d85d50ba6173c3188fdb0e9a158c47f88e52eb518c62ea85d10ba6173c3188fd50db61394bb188ec8c633f8431888e11b523a247e148e19d6217442e788c7121e169c0f285051de118c67e484cf8baa17442e786d1099e238447388c1126211d430485e689a3134431885d50b9e5d942254f0f8ba2174c6fb4e898ba2174c2a2894d08fe37da4a6c5d50ba637aa45cc5d50ba25d7a268c8b90c7e18c4744810109a122e6a9d88b92e9e5cec31f8e91116a203445f88630baa174c4a68f0f2092012c033845d20014126318804127824124021974d0a0a4152ba6ce91117624042e985cf0aca0624ad3808e929b0cd44a648b981de18c42ea85cf11725d3422953c188a64f04474c5d10ba61b6c27248b98c7e23a2268c5d50b9e134445c844a91d300ec76b482789a201ec41388e89b5317542e98da8aecb22dcbb1c8e32eb55d861538f7eaebf028c23b575d83ca169abacc5d10ba60464273553baa764084bac88e10baa173c26880ff1db95d6e36884ceaeb317542e888c108ee028c76e5757825200aabaac5cf0baa37baba9c20f0aa15d46029845caa7754ec2498fecae9f17542e78e912e9b22e4268553b8c7a17542e78e912e7622dc47184d1066a0ceca9d573b8baa173cb9d574b8dc60d2aba4c80108613c7631e8f1cae8f00bc03d42c78ade32320f0c28d06ee097416388590c1a07829f7c23f27dd5d161338312ae7f01c4b9f5743aa5a17e2ba0c24d0bf1435617882e521a94b5696a8286ae7f1994235573d8e721552a5fc3c9297d554631d9550ae773a4445c84ceae73196c14248b991ca22e2b9bc6e70dca1f92279c78709e55cd60a6815d279d5cce2ba87169f430fac40e4f9f9f423e7c11456af8e5e1cb431746a78d4e5abab98c80526655cae2de85f6ae471ccc82f562b82da157cb1553a58fee08f426685f08a9b1534037846c991b1cc42aa4adb95b63234571832519612b7e12385c302a607f4b93972304063a6c208840515be57949d2972b01163ed2b97c69709195caeb8e972b1f695cb6788867aae570214a3786210c3219ec8135729ae321a0a9fdc65b05612b7e12385c304324fea56dcadf067a0c9c56d4adf990a0ca456f465da9020c4c364865cae4f200c2bb85faae4b54e401593cf00ca0c4a8d0c28b053e468218ac25706295c8e206815304055c8650a831d144d4c5698a813cae3f18a4315953500555c7631286170d655c6e03584baae330ac4b8bc65b0cf55c5632c867aae271ae44935711967e0cc46954de59a0e572c6f24a1194222854015570f8c3a565240bc531102e14a2b86c37306d21bac1af570b8126018403384c080d711b4035886ead53084410c8fff2d520574a8e57098d2a1acab83c1372789013e027813eae0b09342bb930990064c22a98c63d0232556a0a3c0f905e254c403c4141828e00140a04dd78cb219fa5fdcbfb180e0c9c6004bff87be2ffa6dbc40326e13686059957d1b6e00aa61dcc3b1b420f946eb4ddd980232d41f28ca098d70f7c6354c3398663772b80c3092dcd288e3fb87ed1bcd27de51189f68a6f18ec29b56c1859e5b0280fc69d203d2b4e11a8ad2ac6f1cd4b1b54eb900253aaa55c7372955116639b8458870b0e8c1c2541d8d7e50723cbc7370f2d161e39a8586ac031cf4b0055758cca55d2a19d4af286514ee2ea853a89671754259416782d6059aaddc0672b755af6b5e970107420e9c6ba4ff38cbe3fcab81c15b0a615c066c483991b955bfe68d9546adfb0da43da836eadf7155c2bc56f98fe617b2b7bc01300360252b7ac06701295bce32a96f18c8619fab77c015003a0252667c4c714f933166678cc50abe2db28f4d6e923d15bb632a86caadd74e3c24f5463a8c65bac6ab831f1b915bae19183391a8d5b9e03294b6adc3085c2ca56dd8b4a243445c56c1839e5b026f0c1e5028a002c05e4d999bc20e641d38d98ad93037c0835339a6724962511ca23063e0ce46b256bd995a33041ce8c96acff32b466083a916d105be358816e93ef27dc657491d8fee24742f7501f8cbe407aa6dd4db1a2556d663a8b5f075231f283dd0a1052241ea6f0cde1074235daa2dccaf19320e746674b1796222f320b7d4d502de2c5aa12c0a928b53aeea128ebaaacb290c68251cda1f60bb48e6536d880e4db2a98d32b04b9114608c8450a0fb0a8483e54b78cbe0a0a993c28f264d529e36d8704896312c45be4c8b8cda382a534c655146318fc33f4a239bbe0c8c6a449f7999a0c9c64549ef93de27dc5348323144527de19c831f146127be50289ef064e27daa31cc87195a0c9c65f545d998232f42ad8cb895072a0cb64533d998232f42b08b68a64f0144717c033267a098a6dac25b28c5365e01f92d099f70284176956c905720ac12e4b578c7a578a5a4cb49187233fc1f08d9e948b2d5c5224c3197022dea5d4ce0f073a361a5a4cb4907ce0f7467c4b4998220f6c6184ad9970251745c44a65aaca15e24e1c9c32d792916b46967e948733ec60b83db1869)) (q (ReplayFast.packedGroup 6 0x2fce6cd8bf29af3010cbab4905883605ac427458b8bde24142c54d3f900a10c2699c299053a1d6a671c4c91eb533763c48e4c8817102cba44c89880610ba642cc1b277d31be3d587e498631c643b64c1d881a54aa57fc1212e952bee31b825e95b3048476049158fb65b9c1ca48e18cee19e43174873ac2208a23f1d72f093d1a2e31086190cf519f656c8c308ceb188430c867c896b186c309867a862b096418a44159e2e55d4b0042e98e660e4a173c351071d0b16a3781fa852f15c43b6405580aa0a5cab18f4905ce3e1a14bc421084a0a5c741869905c2008475782e300aa0f64211970d00fe0a2c01c825d10c220bc21084251d0655f47e380a3017e01547c38429007210842128e830d320b8400c807f0846107c07780f90652399cacb8fd9058a3d9c1bb8d78858b0d94acd8feb0daa238214bc07f05160b8c02a826708421f4421187df084a107c14b8f492afa1a647e382e11d5e028c00c803905d23e1c2148d3f1a66321412e82c506ee0ac415980ef1ece0d94acd95970c3a1dac67b42e9807201fc14582e307b210841098425083e3bbc9d981e304ba307c60e82c5067a308a135c26b10b200244328268858b217443e8861105e0cfc1ee80ba852f0f6414ac2bd05ed015603f8fab00b23d2474180551cce014414a829705c63abc7298bd2852f3eac02c8f4905ca10947d580591d0601fc02a8e67052a31bc13382b080ab3eac02c8e831e9201fc2118425083e015414b828b05ca31bc66e8cd91f0e0e6c5ba808d211a338a14bc0591d063d2403f82e31d5e19d401c828b1f8e21fc4388f0a80ab015403f826705650156757807f1fca0a5c7d580591d063d2402a8fc705d221fc439887125de216497b891480b30bd4ab14055ab5e01fc7f282970842089420a8213084a107c238957f1e923a0c1748c83190a00e448a8bd310b2218402e805900aa21c44178fc1058a1a2c56d80ef021a02ec26284b5046206ec2598c888ceb55fc7bb80392b5e01fc3f1805d1f8219d47c347e39e9201fc741828b0c1119d6abf8e8300fe108421187df084a416c32c8067096a11b47e787e30cea3abc07f8afb06ee0e741cd8f67160e2af4abb856f270119d6212841f15fe03fc33a47e3a0b6089410987e3096a04323f1c22520b61f8c26b886e95b3109c56c4e2581fe2c9270cc0a1101537662ed85dd097136566ec8fe31b2a51326eccdd9044e0854262810d0bae1774a9e4df7894614d46f54dd9893240da227d47d089d373e17d8bd29b67196c157867e9b2b0bc47694bd78c762f5ca5347a58fda1e925edc6db09d52f4e05086098c12180c3008a75a5da0b12304c2611186216430488710589230e461826091db55d4075973e8f83168c11993868f7715c49ec478b8e62153a2d8c71b0e1618ba2d7d6a92719133e1b1932484131e2c10444b98cb2119a104c4b90baa17446f684c517b6133c2d7820d049a16c46ca84ed041116c62d68bda8b5f13145ed85ad0bf1133e26284b90baa2f6c2d88c44841313145ed85af036e12e426786f90f82175410487bb0ba6373c70c8bd307d616ac47683a914e916c62d88ed88b5f1ffc2d785f69b2b16543e485f69b230744ba74c598f0e18c42cb4bdbaeaa12e62628d95097216cca4f4a75974a38b225cc5d10b9e38042e885d31bee159c2678645098a36542e88a750f962e0c25c87cd0b765d0c2fc8481042257dc31748078b761f1612885f88973365480087ff1006133c6d986f90dd612e440385590ace1f2c3e285d104121eec2e98e271bb2389462c8ee10ba617446ec8d9117b536ce25c941b1e1d36461ce94131b2131662e885d307b20fac1ef8c5925ae36caa0dcd952002133c37487cb098a5caa800ce890973133c3748d950f9a1f24262847f097612e44374d95a00216cc6ca5001aeb63a226cac5cf1b2a5d6c8004d95a836131423f84ed1b29527623f949ca8375d6ca0d448b8f0e18bc2458596aeb716ec262975b0ace17dabadcdfd1e1d2f6e2e885d31bb20ea45ed4edb8dce1ba476d563f83a61e3c1e94ddf8cb220d26c9d6011b252fb65f68ddeabef1b1423284c08c6311143228630899f13143c584cf2bee58fc262878b099e57dcbad87cb0b56211410785f8aeb717542e98deb2bee37f4267574f839a00aaba6c7fd0ed557de2ea85cf1bde133cafb84ed28355cee3e6876b269157de267847f098a133c2d98d948973086425c8598899f3a242e985d11bee57dc2675441a88210aa267c78b098a133cb95c553041e5ceaafbc78b098a1f2cafb5471a8e210aaaffc7ff2e55133e744878b099e1314ba685bb0bee17e43e587cd041e111c2ea85d10ba637dc6f68a7509de155443784652bfd5d363c584c504225cee2dd85f8abff1204317549b897612f43ed9487843e155aa0dc5d30b9e37e282ac4bb097a1f54a434d958b22164c3ea949a9b1b19642ab494d83a6506a2dbc5b70b211e2e3c585d10b9e38043c585d50b9e37bc2629055129a363443784bb043215142d985929b1b41544a687d509da36324a6c5d30b9e37e43c5c5bb0ace3c3c82a84c51b2a159c4a647878f0e1e2c31753c18c761e6ca5350558ba6175482a847f278237aaa9dcc1b19ed4f0682a847f0ace5d5282acf0f0ace3a227b2c6391ec9412607084c0a00317447004fdba69219ec32c84c09d1317442e78e009c2f) (q (ReplayFast.packedGroup 6 0x1f5421982f526011df627c80290c52503c1af87eb2bae5ad47f184030f9a201417b836906d610bc15e81370df208ac108831304ce223c4f089db13ae27544d389e513be173c06786b708321df40e0950c911f2a8c5b18a57135e223c51b4aa3954629441f2965aadcf111422396b50f921644b6fd6df0b42168c55156df93c216744ef56b982f61542b50c73117055a6615e8b62ad1305842975683869e0daab31c7230a4d58661269726abef0f94a9b45b7888a111c3c185b6abaf1b24221844501d6130aad0c1c9295d566e1af836aa5ff03ac97f558f8e660e4c1079356a827091420281fe912308e45d5889107093aeeae383729cf723b49804c6f85e251322a2c5450f5f18fc6eb454598de151404b80df0cba019c38792e5030a5cfc9f3809500864d0c75d84d729511516637806708861514a5680eb27ce095ca40866525ca3cdcac787af0126010c73d8fb51d770b3475d82f52b4139ee033844318de1514a56825701d65204972958f27ce1ebc049801126863f8ca7c454598de1514033846b2e7e39ec30d870f061e038c06f92f51fc6575ca9452f5997e32b419e8ae096c3171429747af884a092404392f5015e2d84a09470fa95a39ec18945459f8e23b4b9f959b012e3fcc38785448f531ebc3d487e48e1f135cafb4545888631bc7e3825711da1994a4092e5030a563c2a285530e1e566c0338095008a010c298470f8dd258422a2cfc72e7e566c04b84d918de3fcc33288ed04ae10940d784432b961514b0897370e1e2e3c40456118c8a4b5a830c4d72e7d1516033959b012a01140218fc72e7e025ca4085450a5e3fcc476961120c115061f28540ac230414afbc49510dd572e2b49480ab5f0d3c17455a18e4a0dcaacdcfc7290215acad04337ab362cb419b8dc8ab433f1ca4092e5030a563c637973f27ce3fcc47681af00ce110c2a995af012656840219330ab5f10941248087045204b40579724ab433f1ca40866504ae110c7da85872659566e19c833b163931be63780972b3656848264b0186462c02ad0cfe30bfd566e637904d18de2b6c6378fe3012d12de25b9618a9ef32fc9f9c329190d31be637946327e65374a7b84032b5953de12783f3085d4c26b1e8c0298df55d4984933726124fb420f824f18de1984a7b558f8cc21cf441a4c6f849e06bcac78c6f0c2253daac7c24f0c3653deb5088bc98df1acc4008c6f28d94fcea7b84d727e555fe0e79682a7e709249f994f7a8c6019c23593191002527e7f18c1a996f131c65b549582f6551aa3ec2330b3e4ef2a34c56b270151863fe96dea8371984398883487931a841e482e0a78f18342725309aa22518a4fac251261127b650189ed064e27d29e0cc9119aa0c9c65a53778d261a543f25337a66e31ea99dc56102d60e8ca784b61825e00aa55ccb6106522ae299bcfb527da3d5a996c6af0d5218ba97bc2c91ca54bb63e59354a5af4e143178699260146862068202a11b45ec07f90b6a0b3125429850518d261a649f84dbd8fda168c2a04c6b85e243ea61ad68918d630d41f58dbc98d70f74635504384221f3498050378b7614a26d0d57d07f23682809c7312d31401e3ed87cd0edd1c5638487150c5d4006204938a9bcb09440864cc59bca5c44ae5933a991f53dc6624ae5991e0ca45724feb8bce51842544fe586263eae29c95669e171a647d54d4b85ea4d1258fc6231e1517fe2ff8d4b06420c7c58f4d4b960a0cdc6a54fe3880654a27efd32d233d3f6636e834c8ce318d43384ebb8886095c3328ebb25c93f3eb5c85309f8f0a8c8d04fc18f96598a7ddc6e90c613eaea7c82db01560c4a75dd4ab0c5d0cbea158e91065e3aea7c3c0ff05e200e4051956c9ef70a7ca154f778c06114a7b3c55f02da4cdcb154f5781be0c4a2b7c17b0e6215bc2a9432b847a0caa7a4c5732e813cde0bc95609e1f4ddc0a04f0b859a25b2784c651200d3bbe0cb958e8533014414c8f369027204cac74ee18c3a185433d4ecb8086019415793c7012a4f2c3404e5f8db655426e7c73328150ed60b595a1070907c60dd83e503e107862d0949480b301fc11082250426086c02c8f7b2af2410c0f09051076a3eec72f8f0906ca3e7c82c828d278218ec4a588631b9e097a72fc0591ef655e482181e120a20ed47dd81e7023201fc11082250426086c01e81452626217c7cf828d2a66373e1718ee0876b01647bd957903c20d8c1b0852a83c3397c24e805480b33b2c10980591f763bbc7ab83b51b9e0b8c03f8221044a086c0f04eef9dde3b2e01c8eca9ddf1094210957d2026373c17180591f76397c02a807f1d960a2c12e8861105e14fc24e90508a7f028c29f4dcf9b9e01647dd8ee100fe108421283b505f6336a770c2eb1b9f558c7ab405980fe084c10d8221044a3b847cf828d06ee0d9c82c863b00b2097c777885902223b2c98192fd0012373a02cc05905ca3d5a777c7df0fa21dac211841f02b619f2770cecb00b23d5c1768eef1dc1373e171807f00b2373c7ab4eef85c63c2401e8e5f00aa01fc02c8f5705160bec12e885910e221fc24990129dc30d0c11082250426086c211841f1f3e06c41b7871f0cf907860f08f9e9db30bcca264ed38bb651a2757c61d0c2a1a02741c3f10861399e377835e9ca70fe417b41cd839a13d42c943c387860d7a726c63b1fbd389e15796450625) (ReplayFast.packedGroup 6 0x19be7a18b5284d70a7c50882e3004a1894223892d04d606641d682dd1126044457f82e523cd09ae496889506862844530801f002e0ccc18c826b137e19bc15789f084d718f4020826b2bf526fe22391bb0c7a2bfc73a95fa925b28441ba8377137e0664199892d140926fe50882e3004a189496c82dd05ca463a496c377112a26fc5088a61088e0e6c19984290cde0abc8df91bb234a54c41b391328cdf284417180250c4a111c31e82e52bf6216442d8111101e19bc96691eb02421b8c496466f94220b8c01286250886111caab866f254a475c3058121125b0b7c1d9834c912b28441718a61003e009421b84410c3e110c223928125220484371829f112a0dd41bb91a91af60a1c1578199252a0b94199864f0c6e474c3378e2112592256220829f088e4a442219281068628445308aff11024bbc407889514820eb48d48a07055e4a543278637066619ba503ca61003e005c4f8ca0713e24f2c04a49bf853e26fc36e86f90686281c3b6836f2eaa457c53086170882187c76557558686099c1bb89f12e9f1ccc1c849bf937e29842208443088e0a24baa928125224a5415791a906ee5d3c57f575585121b748afc6390e06252c43195fa937f1b748af80d51296218c4df515f942211048af574f91024bbc520574b82b614b2053c6170c3e1a0202bc0a700ad2f4e1ec8bd29d973b2c8d454578072028ca2b5743886628e28fdc05d0ca609bc1bb836523f55c36220970cae832304723570d82b614a2776c7ed16ed2f4e214952914bd2846a268029003e009400b8a1117a63bb484ac29f13f53bb6220922c97a711049168289088e11049488445250a2a045e992950c6e1b4412f928910b2218424d88c1105e440494980390a7e15f4930881505ea474a5e9c2890882110c9408a610c2e187c33d82af1dda46a4930805d08060bd452f910123a60c9c01c8bd294c3185c30f970d14c219ec15d4a618e825c345308441245a0ac47769261212a457e1789100a12b1104530909500665c34144825d10be225c8af8199075a0dd496c515fae1a0a242208a61212a00cc12e88590222110c9408053088e4a448af81472201457e0c8839b22be2bfc1b091faae1b11045309095054227ea530ca610332289c014801f004a005cb868a11063a2a02b86c2e314c206645138a8106463e12b65d6cb131d54161788f8494c3541414496cd0052007c012801714c22842b66c2e31f095b2e19e8a80967b1fb459e550593f60ce4540536986360cc4976c199144d3bb61ec84291a7e297a559ca712d3e263a54ac63d04c12a2622284470f9220042c88aa694a31f4c3e4876a9483194cb664a37884e4b4a500ca471e9e2a822e5c5b7004a11042e587e293ff135cb4f484f99c60f04217477dadbe3bb44f3429582de50420ccc19903aa297a0ccca5f03320a544c7884f29ce278c3be833b139d1df6aeb89db09964dcc4f08b0b13ca2014b5a877c909f263ca7389a713c63f8c3bec33513a10a5652f8199052a15b6a7389d4852b297c27c8199131e07c44e7833b13c507c6a738a5e8333297c3be898f2e2207c42b68295281e575c22184471b6e213c54b8a59148e2abc067841903763d3c2648aa115661fdc0cc484fabae213c51e84f913fa0cec549484f909e36dc5008a4109f227fa500c3e52a09213ea078a3709f2280214ac56d03e2503c4c7822f0b36575c2228447083605ac2018db7109e0a545258a510baa033c2648f5b122e20640dc81bd149e16643e496b4852b05ac20d822f0b36575c0dd83e5052a2a3c3f68a8912e203cc59e4a898ac2157454a970d15110a560dd816b083608bc2ea80cf0416228414a9446909f08bc54b8a59155e175406781bb120a248c9b48ab28adb07c44c795d70ada033c7f189b88adb575c2b681f1281e263c117859b109e3f8c4e689ad135e1de41f281bb080636dc21889c513921f2cb65936899c7092c0bc92ed0725213eaeb856d281e213c0dd8fe3135d15b622184470b9e174c2ea8a8f13722a242b696b8909f575c42789231fc626e44e68db719c62712427c41b045e213c0b281730c52185c312861f0886111c7f189bb0aae1f2cb5a41f183e22852408c029003e009400b8a1083e34dcc4c795d714f629c41178a8707da02e42cd84c91eb6246442381f110225cae22284471492253453b572787e24dc2b88d4eb14bd265649587290e4e260c7a789948efb263c52f94e70ef95c362b496a0adcf1104223965b82c214a2a81c405085d1df63be8a5e9ddb596c5574a558882111c38f8526940327cc19d8a5493ff280419d8aaa93d72014b5a488f93aa3d3c4ee477d93b2223c2228441093e13143be822f2dce282c4f5940f13e628141f287791dda36dc50049eb9416111422389eb26e60fb45008f8d2a0627fc3b98590adcf223c2228441093e131430b86250d66503c201937106762acc52a9455155536f61f28dbcacb7167c553488f880e1114220849f2bae4dc426e477d911e1df4358840326e2503c2208445093e131455589e314aa2acca29d4531eb51df627c95d70efa223ca07888f0d622a5c4f38a59148e175406784cb045e06ec20c84032a524dc44e68aaf120a1fdc0cc892315424e94a7a85592d422ad2447c6170c4a53ac359477d8c2e18943c986b308821114223849f098a36dcb73877d295e164410682190f92)))) (q (q (ReplayFast.packedGroup 6 0x16444e041d9888a111c4f283eb0b462a6c3b987770b222a92053c0a704d60bac37187ed0df2177c3378445088e1b842c8877d03b2297cb4693c9123624644918951128e22c429d89e5154a0fac496453b8cde14ec4d3888f07521d6229dc3eb2bd224b41d489c083b3111c22285910fda1be42e7866f0a760f6444387cb03b2272c4e089a7135627243bb89bd07ca107435c8917124e1c9c39489df135907661ec8447088a16443f685cf0cde08e42f689171232251c44a83e503b225c455287770f3925c633782390bda246c4a887cb12e2178c3ac87291476277e22184471e9e3cac52649a98886111c50f8f4f145525c63e583a3031625c45108f2b143d25c63e5866f083a25c406380d925b6292c7958a3c912b27944e989df13c6223c20e87772e25221e37188872d6a2742443c6e30df214ec1ec80250c4a0f94b5a843305ba283410683d48dc31be42ef87730f92221ca57877d15361b844d389a907d65ad452f46e18df21dcc3f6866f0dc1223e22184470e4e1ca444748878faa1dcc3e987ed0b9e110c22284470372085c10c85570986221c2d189a713ca274c4ee89db047210740b687270f49221e22187d3088e085c2ab820d0f921dcc37c866f15361ef452f93c907d6246c4d389e513ba25441d485e28f7b0f6421946e38df21b8c3f685df0b9e19bc2218445088e168cb6f89a713ca2534a5785910472275c0dc821704321f4c3b987d50832130c2ab89db13ba05b439387a513a60664acf83a91da91e9635f8ea08dc71fb43378445088e14ec1f68895134e2534551453b888a111c54d87730eee164455289df213a2702175c6f90cde166c28a8a1105d619bc50882e30b360094312819914be0b7437185b3153647341f891be84d7029c37c85c704d50bae11f83e90f4909ae09b87ed0cde5684135859d14aa2a944e082390a760fa4acf83a9115a22ac4a889470eb21ef43cf426b826e19bc1358a1505d64f2429dca5f080a080a175d5a10fda2464491894711620bac11c853b14be504c0e391d28a770fa4acf892d15490baead089c10eee1e841f183e9135e297c0e3941284d704dc8d040a784d6029cad081610a76221c52a915b081a0baa52ad5a10b3a468450c4887ab421fb437c80250c4a0b8c443859d154a270411c8a550752066452f8a2d080a504c0e38a4f057e0b7489b4a558cde110c2238fb12cca271654c8f4f147d221e17180250c4a456c1fd82df05ca44fa370c239153d14ee1ec820285d7110450c859d14a909ae33780250c4a14542918a1104d6450c171836322b20fa4175819905ba44f2053c6f90bbe111c053851d0a760f641b189c50efa46048a2812115361ddc44386e0953719bc3e093870472269a4e2c7ed0cde110c2228447295e164410b87d30ee6155c1c987c113ba27544d389e502da1c9c1d18239287114ee3f685df0886111422389c522a64544775915722b6168cb6f89a7295e164411c81b9042e08643e987730faa155c26189dd0a76276a4e2c7ed0df2177c33789c50efa2a6c4d38aa393be08e43bb8a9facb217b254dc44122c20fb4a264a55a89a45824e2c445088e2534a578591041a1f2452a83df138929564eb83eb138b10cc52f489587da0f8c4eb40a78bbe19bc22284471422029c44a836506ce483c8fb85a32dbe0f8c4a689d68cdf11042218445088e1564710866f1e9e2e0c2a896a111261f2c3e9820f0bf61644293852914aa1c8c1b3877d138a5d0c910922f086618f452f83e91e7527164e285590cde224cb5089cd0ac22ad252ac4470ab23884220965a938b156422184470cde15441078e2117061f2c2fd84410a4e27143918aae938b388422384410ab219bc44984430aa2083c5c187cb0bf62714b508aad0a4e14a41b281370df211143e98591042e1e4c3f496e70efa27841b3822d07a62a8a4ddc8030bf519be33784470ab23884b86466f9c421564b738e210ab2457c8dd8a9b18be297c312861f0c2e18a44dd8441088a111c4ee85270a52295454f872306ce0d941d48aa107d6485c90c91ed244219bc90e51bb9c42156452a89b70abe2a128afd1d714e538868af8a731c42475c8dd4e21a2be16ecb3d85591c4147ae2218445098a131cb4f8a70a3cf1fec3f78aaea3af15744db51d38f3a46fe3bc8777149d46ee2dd8a7aa353105c20e8199145d2ace2218445098a131c2668ab2a34b2a3caeb8a2ea31f0cf4194819914be26ac62b8a32a2bf156444996a10b7626dc53d85611509434626386b712393d0e1cc93ee9d97056c1b44e75842e06c2710c441088e1c7cba54d7b9b6e297a5a9c0391cbd281e38f9062940b1ccc3b5492d8eee1fbc3d048938886111cb5c46e394220bcc17590d084d7029c50882e30c2e18943d986b2814f09ac3718441088a4a14949844725220a7c2219281014e007c30f8b5311ea14a440d888923f62bfc8d48375073a066414346e3942222541b382ef0dc519be020863d0cdd1b8e020863d088a111c93a889324d109ae220922d0c7a010449640a7814e09ac2208447245a494c92d80410dc64b42053c71f088209ac91689f104d6111c92986e302421104916863d088648e450882e314c2009421b80a705120abcafd919f10b2194c1728e21239127c692c89bf854650aa496c441088a111c9169253248619bc92b48958882111c2944893a4ee) (q (ReplayFast.packedGroup 6 0x1342e485b502da1c9c2e987930cde1fd411b819f2c063d9c4b4883d107e2104319864f11ee542c27094a71282250c49c880f055a193c20b8427086e39fc144829d10ae1dec49486bb14e10ab63fa84170e4e174c21b86cd12561dec30740a78ada1c9c2e9804d0f2619bc21b85e3107a210447b89552a1658ac2708053014e17242da84170fea1d643ad82ad0c66193c19887051282250c4078e7f0d6e215c3bd892a814f23dca8584e12c5619bc39387930d7a1fd41d487590eb60ab431987051286203c0538e7e8bc715b4026816d0c96178c35ec19914be101c9b8899b145e0ca455545e38e4619bc22084470752178a325c66f009a1c8c0b68441088e17242da85e39c9204dc5b045b58b6a01322b6c04d0e4605b429985df0af215b22e4c3a90b6b535452f456d847219bc220844714c24ed42938075026e166c0cd853ba7ba5be2252c419083a28821c3c1b90382275c80e963506860e144ea43318c66561c49742c3809a172422084470e465a22135c5c5009907c6116823512f101362208447009a056c0f88573206d07c6026815b0cde29ec0f88a8705860e1c1358811150a0cc44c78249011a037c97d93db14761314a3d426b870e09ac0ad82e3047e1fb43378a8514e612942f6891b122e254444d853b269e0e7451d830304e2520c52493b7057a0d0c1dd453b87b22f4c1b986f90bc50e1e213815b070e262a252c59b0b4629544ec4387803e187c124808d25f657f2181c3f9069e0da2161c04d14be092c2178a5f0332100cb908a8084db02349dd41f1950e29ec13689fb150a013412082c303e208fca818a5e85870e9c1d0819914be4f3499987cb281628ea0f8c04d04d629cc103804d0fda056c3378441088e29dc2ce85ed123625442f186f903e109b64ec8a8514f6187c30b868104da27ea14ed5d713dd09b6337826d03324f347e3426d874e58f2135c56b1125081e2da95a083db174c2e88a9882cf105c20e92ec809b01340b38a7a83b3110c22289fe837f033c06691a482cf1104222971d0b76127c26d96cb1af5029e19e898e809b26dc543804d014e06fc0ec819914be19bc2d187ed046617b448b889b03ae173c21b81ed154a28b420e8207026e04ec13591bf149e0f947af94470376543c54d86dd058628640b38403103253fc066899684d70fc41358a3f11220d0c1b6426b87e20d3c1b642078cde168c3f682330bda2464423891b107e110c22381ef149e081c0ce8e2b02d62712103c3f107465a0c51f41ef87ca4f0a0f6c66f0b461fb411985ed1232211c2208445088e16cc29794af0b2204dc0dc820d0f921ef40f741d98cde168c3f682330bda24644238441088a111cb1e83a9154a25342d98a572e0e14ba0dfc1bf07b2168c3f6866f046617b46798918837f2c5433785a30fda08cc2f68919108e3e8440e819914be0f640df8a3329fe26841948ab0837f19bc2d187ed046617b448d883f037e28ec0b583a3033906fe3f685a3037a19bc11985ed1232211c7d08199103a1ddc52f83d9037e07b448d883f0886111c1ba8f4f03b205b407c819a83b32a7419489a8837f06fca7f899e837f19bc3f685ed123e173c221844729fe25fc20e86b9132901360538441088e013410389a6809b029c2208447009a081c4f2404d84722a1c3f680a70bbe173c337844108861114223804d107a20fc47b891b29ea17b4262859b0a5e058444796df129a52bc2c8905513ae085c3e989db2a82155c252962b13b9013654380a70882110c223804d1e9e06fc10385df0cde27740b694f100ea15e453041bf8752066452f94e713a606fc4bc94ff13c6100c18e89d0837f274c19489e2809b01341d1856d1471013611c87ed0cde110422381bf0a5e166c2f6891b12a2013499d85c713a906fe337813702c206740b589d4809b08e43f685cf0cde10dc2208447111a01340df826b02d61ca41c2960d070e06743ac81170c660a743288051026e00c498f852f1066166c432811110ae17b446781d9122e1af4aa0426b8882111c4ea820782c207c62e3852e837f1b7c37d8758809b22343378239009a067408ac16b1475013633782390fda173c2208447026e00c4297859b0bda245c491804d022a05144198111037e29dc0e08a3b03b31ca41c28fd90eb106fe21b8445088e25342da89d713aa06fc3eb8386809b240c2cd80310cde111422393ab14ee25342da89d7111e2754aa0875b070a24141c383030c96045c026829d04da051441c886c814f110422286f9014e273455a81d90b8e07c410394f483e3246c4a8826b075207c20ecc0a7156a273437c866f0c2e18944f381d90a2a2844175c2e30d6507663f982390b9e19bc221844703b2066452f8a35083a0bac4aa826b0746291c7a78aa102da14ec48b86e116ee031c06680d9134a2a5c96d94de8dc310745538a89295e537c0dc89a5019a206229dc7f30cde26f454496b52e390bae3f982390cde110c2228447123e26f4a7a8aa7098a52bc2c890550372085c3e98a971e26155c0b68aa084d71fcc3378443088e09aa0ecc7f3047219bc221844707520764135c7590bc61ca450041d98cde25544ab891f116226f42158b4507ba2962053c6f90cde110422287ed04d60bac053819903b214ec4d3888f07521d644aa891f040e353229dc66f088a111c1f5963d0b462a6c1d487730eee) (ReplayFast.packedGroup 6 0x5c124810b28ea546a21bc22d1ebe168c4509493123e065425643ff8fa61f2c1f8963307a50cc62068372860b005c2d742c38e5205ac41f888d12a206741c28759057f04dca7e42ad8c7a4c9a14ec65b055e4ea214ac03f0c724de2103c569191907667068c4b0b4238020d0c6510c6e0a4433941998fb61f343b3404d808a024a014d0f924de07948aa401f8bfe2b6a00bc029002e29ec00f8a81064e4d8c5134029ad96007e00f829d1429007e00f8a5e802f0a7450a804d002e27ac52f401f93d6013200bd6cb1502005c19c8198802f013400f85df040e005c337901b07b20a540ec95d7005227f404681a113710766540832703b228a214ac66f1502177c103801720360f6421386b7055a068401489ef19d20aea0d0c5df040e2a043fb866f002e013403a81a1026e1c7c1b9402981be005c33785df040e406c1ec8fe90052273cb1e83dd14160a544f940298cde0a74508804d0c5200a415d82b125ee1d8c138959a855b2a041938a2701be0ab4a0b89fa855b0f6417b82c90d6226bc1ef89cc853b2a040268333003e0b0a103ca81156629ea0f6c0df07fd070612196ac8173130c26e40178172005c4db804d212a544452f8a81064e289c06f94168173005c0268741131e463c54040178172005c4fd83a50333110452f4017802e2a02012c4db0215005e05c804d2a22297c1cd801714760334198401faa22297a00bca81004a02e4026951114be0e6c0c48017003e025451d948b06610096337802505c628440c48017003e025405c804d2a22297c1cd807503da0abc3b18a8103321fe43378237009a292451d8a7b23d65d3c25785f103820d0c0b2891b122e20fc44d96e5026e0dcc1ec840f077a1de4543419981720134a888a5f0736062400b801f012a0abc51d84af043e5792012c18901720134a888a5f073607b400b801f012a2a04012862505be28eca4197208173062400f86170c3e005c04880b903324f344fd867f20f9066605c8199074a27ea05cc01f002e062404880b903320e6c51d80cd84e20ac205cc66f003e005c0c4809103da110c22384a501723d3c524898f144e29cc0e08235019a174c0b68819122e081c53d82ad0be21fb496994eb150d081e3378a610ae201320f8c7d50f7107060e081bb14ee081c4ec40b9931e289c0f685e314be28ec0268805003e187c14380290c520d7c012862505c22924b9896b513b2285415f80b921920ddc85e41ed886e0e6c51d856d009a1ccc2708437074a105c2238445129a110cad7834f26ba059410b821f2e9e27ec13881ed03e2479c18284c3132617ac14e4305809a56bc10b834f004a18942db429d8cde2a2c5478b7713b507c602687332ba107b62b6804d0e6610dc1d284e113f657441d9972b009a0d3cba7827104ce56bc10b81650e664d7420b83b30cde07b44d2897f1336167435f829d279225e448b83fb10f20c141e741ed809a1ccc9ae91e7069e5d3c13895af043e085c0b28447088a25342218f4f03da08dc20b81f1155e1ddc2f589e10efa06f41f5881912ba1e8a2f5c0250c4a0fec1e782dd183a126c9c641f1809a1ccc9ae91e72b5e059411b84170cde2ddc2f58d4d0bda166c0f845eb809a0d3cba782712b5e085c0b282370cde246c41f85eb05c60fe4508830306d61d8c09b9675057517ae012862505ba0f3c1fd89d3063227422b6c04d086e0e942b68a37086d138627084370bc70e6c51d45cb85920bda2e4c24326dd16f61fd82432721138621b839b074a1384026856d869e5d3c13889fa89c313842b680c7009a00943128443088a03340678a292b5e0d3c2de45b58e3e1da22b6c4e1018e01340128625088611142da897f2b5e0d3c2b685bd842e130c2dbc7d5266a501a2dac1d9144e15b606c83271525138650f80cd01b2260c0ec8a3c853b19bc4d28eed053912be3998394895b1fb42f64441aa22013221bca5f07e234fc0264331864e289a161d369131d0a762228447132e25344c3426b883a1e920f8c4c50882111424f41678e520e743ac41158fa61ee2062c89b1ebe0d0c1b740a782de3d5a026ca8503e2110c22383311e9e0b0c53d80a7009a16dc22281152936059c14e80ef0fe616dc33780c529ea17ac4e0859f0b96269a062c91711b2246c4a887f30cde26dc51d8a7102d60e8c39496292c1a50f41c38d3300620314aae941c82cf1fcc2e7953d095a263c48b823d136e2a0453b8167147629c446c816b0e521adc0678819095e249a08ac3310586013408a8a5f04d6137421b936c895b19bca7a832b12e910de3168617088611141078211159e130a135c5b5022b09ac2628443088e0cc47a782c314f6109c51c8443088e3d3c3f9866f0882353448d8951086e1be42978137136e08fc22184471e9e1fcc337811527bd10de33787590e5228ea1c3c23927bd0cc6161804d0882111c2bc85c52cc50b0e053804d0ffe16f45398443088e159cba985fa855b263c2668a80853b47ac54040a7814e07c60268441088e1c8c0ad8b60814f029c4db41bf91d62504a5340a7809a029c2db8a76814f0134391816d05861c9c2e9866f088611142b680a7053a07c4b8884170fea0ea4ae2819f1ece0f6441e883f111606fc3ff85bd1bb61ee43b9878512520ab440c80c7095a130c52583dd13b50ab60de8386837f27848d4899b037a06fc40c429d814e))) (q (ReplayFast.packedGroup 6 0x854aa34a398f9e1f749944a178a4a50ac7ee49fb821e089c3f083130f9e08549aa9462821f27ec11385d70fba177432d8a17055e043c33d84dd0e2e3fa422d4a1793f61f3c3ee9329193927ee32089fa821f18fc1138215021e1f3c9aa865b04ae28e433d87cf0fba285a51cc9b12bdd28de82e8ff893f7166c30a864313f528d60fe845a9467196c33f4a0d9c1a28345e84a2f854250aa516c44b117624e445f883b0dba24f438281d70f26116a515c1e516a928062498a008b1300fc2c44a298a6a4d02513c6990f6a0bd4359445b8bae17640ec845b0b3e16746284a2580725542511c0fb089d28860f284a31889287e0058bda9433176c2ec8f6f20ba403a50acd230e05284609b803d20ce098caad885f031224e45088b6b0a023a9478c8ece9423166c2eb85db0a5656c47644a0f852250a21ffc3ff18a128362ae8dfe9087099c4214a0b9ede3dd42518f6c91ab18e446a4a0385e23b3a500d0170afa41124ffc019012527f60f38fb893f714c4742852693e72dac7b449ef8f921f4c7a849ed846e34ea4f3c7db0f9a1b1436085b10ed50ffe5ef8c3886f30ffc79583930f920de23c1c5d902de1ff43c187e513cb1a94355899a93c73fd452082f90746181a182c40d06092786159809693bf03940748158931b04642744325862a2634194831b143a0c544c68325011e100c52d49dd90963e024edc6f906dd2766398876a93af09049fe81551ce9275631f86b280df01bc73149d38486171c4e8c99f03f9273e05986a305b927361208cb303f5272e074802a8b1706f4119858a939318ec15380d52a9a097a4e2c0010012050a1c3c16b070d12b63bb859d124e245c25649c38b56159c2fd820f10892706a278a40937b196c12b86410ec24c3cb9b86a10c5d005e00b8da09373005c96b49b7802e584238ac0170e2926c600b932c935f005ca5849ad802e35ca4d5c017163d26a600b8d7891c3005c47045b1802e16c24d3c01718b11a9e00b86a68917005c2454787802e1e1a4d2c0171c2d268e00b8d90858b005c16249a1802e5c924cfc01728dd267600b96a89337005cb574999802e5cd24cbc017283d265600b8db49327005cb634991802e31724c7c01717e1262e00b95c882d3005c0b44181802e06024c4c0171c7d261e00b94b8930b005c62d4983802e3a2a4c0c0172a3525fe00b8fa492fb005ca8e497b802e3e8a4bcc017299d056600b815892ef005ca184975802e4e124b9c01728f125c600b94a492db005c4b94965802e25b24acc01712b1255e00b936492ab005c9ac494d802e4ba2497c01725cd24b600b92ea9253005c970402b802e00aa317c0170c5d248eb2695be92070b94a2148f79e7a02d2378c6f10b1a13f2467c6dd2aa122562dd8f48912729bc6678a7890ab045c36e8854911f256c865488b8b2a1f8a315c2330c5519be30a866e8c9708cc59e44a58746192a1f1c3e30949213e125884e910f00ec226487980823c722ffc8030bfd21060208a94907b15a4809481d8ff635321e1c12f0785206601c8e4c8f7718dcbb042e78ffe1eea0bec17d05cd20463fd8a2289e716cc27947d784123c0a3dec2091fa11e961048e768f47082481d477d841240d23bdc2091e611dce1048f728ecf08247cc475b84123b0a3acc20920111bee10490288dc7082481f46e1802e0be418a93ce814b174405246df8836543235ec0371bc11aee1f289648ceb08cc9de462b8fda506227bc62b09ed19be30e92e28c971584b21462d807233ea314c4271385189617194ec8bd71fb463145b78d6e58ea219c3a92b890f6e1168baa85d71cb4678408fad9e10cc2db96cf0bd60c5418e96cf011e096c12c82eb277251b41ed461f81c221ba307c3a30586246a2f1c6210cf510ce18a82eb0bc625f4a3684328bc70bac18a832529d6283a219ca0f064e287218cc31506320c7453342eb8c32189c17596cf0bd50ef61048fb68387070c531823913610ede1db8a5b063e0c521dbc31505f227b21c0c25b04ae5d3a047c381011e007412b80151ab90de61078432811f023c1db825706f219d483e43b9848a51aa1dbc31512f60ca4501408f803a00541c0808e8707096c12b93b6862b289412b825912760c521c0c25b1d950de612d871f06d50b1e0bd82c6862b289418a85e309ba28941c183790a86183c1db84c913390de61c18a250772096c12b82590a8654e418687db0d6a1f343ea899d018e086410894c307ae4d543fb898906f20ccc4be4379931208fc4c289810b9e187c1c0840f13460de4206897686f31de411f841b0b9e06ec7ad85a3122e4fbc44d881906f20ef21c0c41b04b6095c12c91f523960e048d1461f87b25b3a1dcca250772296ca9c825904ae0c3430bc21129ad0ee619e8a7c876f0c5454843838bc62894554825704b2150ca9c830d13321f34108833d26aa298a1c0c3b707720e041c1930c8c1f178c51283150c2e183c4cc46178bc6289418a84cd09962a32307c4c713210f6e50e8a6707b6294a2ffc5bb0ae217da18ac0eb0d920c522f6c61904ae1884158867e8bd718ac30c86270c4259ca2f1ca250a8654e412b8259061a08443e69513003a186412b80150ae215cc9a4809120fa0ad44fc45b784b216be17282f1219915b61c295071ebd138612d836e894b1faca9b444784b611160ad836e888716ec2b8852a8883) (q (ReplayFast.packedGroup 6 0x2c745688b3083bf39ac9688e8e83b72dac7a2418b8062126c6ca41418bb61764730905d1cf901f6995807c821f1914513407d80660144147807c8213008416f40f1806214546ca40d7958e2b142ad8aca8063042406b85250062013c09f80f11f1618dc50740f18062035c02781090a3a043c0a08189027e175c2ed829b0315035e084810f028206242eb85db0af20424018813f01e20584084810f0bae035a084c1410312076c0848b6b06dd076e0ed8bd90281076e0a080310bd2076c0ca87dd0446013c1338395027e0a6c1cb85d90c6e3dfc42d9429101e3f742868a010ce60e8c6c141db806204fc2cd81db1f1618d40ef8531141e013a0efc1410312175c2ed857900621f3c3ee85b483b705040c480310f9e175c2ed87dd03b605040c48031044e088c3e785d70bb6085410e87dd0ede06fe9c18f9e828300c40df85e90282175c2ec872302b605845ae41bf80620504027813f052218dc7bf955b10c2044c41c882d119a116a0a0c031027e18dc2cd8141037e0a9c0ef81371e4214bca1489f283bf00c42f48031027e06fc15381410fba1f3c3b486370bae1764a148fef0e9e056c0b08b5b17d2167c5f741bf828200c409f86371f163ea4020844b117e218c1518f3e828300c42cd8215043a077c2f481411d5607f40f281bf09323e6a0a0c03103be17a409f8637054e1eec4308839028207945088ede83bf00c43ee87cf0ed204fc28d80f102b62f3a0edc5192b1506fe2eb85dd031b10d4625418ba706285a087c0310f9e1f74ac48768821300c42cd87cf0bae176c3ee87690af214aa018c59b044e088c2eb8215043a17642ee810f0062146c0c581ad031a124c24c81fd021206fc0ed81df2a7a402c762857d1455076e0df859b043a043c018851b042a07f424c8493031a062c6ec8e6f1ce639540ed8e7883bf166c10e810f0062146c10a81fd0932124c0c68dd903223e3c7ca8eab1f36076e0f288a2831b043c018851b0a023c1c7ce818b1cfa064410a8223035a166c113821d093207f476481092056079407d8ab68317043c018845708aa076c280851b0a3237640c68f8f200a3bdc7fc8f29007a062c1468bd6831b06fc08780310a02146c2cd8215043a17742498499031a07f4764900f144240aa0dfc10f0062140428d81bf1e0d076e03282af193a15d404a418d831606320dfc0310932124c087851b1bb217642ee8ef71e0a077c77e418d80621264249810f0a3614646ec818d1dee3c5474a8f051dfa18ec251857d0146529c97c8476831b166c10e810f0062146c10a81fd0932124c28c8dd9031a079429b90052046228c820418d9dbe3afc36d863b037e1a420c5c7930062166c10e810f0a36085451a40d3918223ac2374031821e175c018818d0352176c2bc87410a3a062c7f785051fae1b6c31d87031282252c088886301a60d847d788191d65034e7c582230fba0e4c7b4829d01a62bfa0c6c10f006214740c58fef0a0a3f5c36d8f8b0bae1764735818d02c200cc31d82a503b6098c3c9879b10be2d747d7893906c21c0c7b483a315b1076e01982a517ad06360ad8030831718f4a14829f0062062c5178e648317043c28e8fa90a0a3e7436d85d70bb606a42bc874111a900c6501859b03fe14bc5b582c1006222044fe8881007e088c3ee8b6b07260a740c58f831e820ddc22681170bb6176445a88bf10ca044441d8a410696050c14486d503125bdc27e418b84461f745b58393053a043c2ed85d90c724c8445d89390316044c27e861d0daa185438187412b4a1a020c5d321117624e445f883b0c7200fc2ac87e1044e175c2ed85cd0bb217745f081450312062c0c681e503b6079c2bc87410e061c1c18986d90dae1e6432581e11ac609ac70d488184461f745b58393053a3ba478a8ee51dc618e41bb844b0dba176c2ec88b511762194088893914824bf4381828902261d0475784fc80630b04111859b03fe14bc5b5810f0bae176c10a81ad0062220478a8ee50dba2d44968488196d622044fecfa91ec618e4516488196d6175c2ed85d91102044c08b84fd1cc23e0c36a81910c724c8478788bb03ae24e4ad48b5c910327f44408833116a050c99081911d1d27f67308f8303222f82440c11113fa1b744408fbc93fb3a3c0c88f52910318e49908be111760e8cac842c184461f742cd81ff0a5e2dac1c98a03087617642ee8f8b1de63fbc7b481170582220473580530322050c419880b01365cbc7e580a31d65220608b8f8b14060a74793865300ba0ddc97e888125de0a4c13741ff83fe0104160c03d1de500c6018803f006a3962018cef3006239aa0ffc1ff1de6043c2818fd702323e2c3b18a030876175c2ed857903124ebc5d38e5b10664c4c793886510be01741468ff52a66202c17c82c105c6026c9a28f4c83ff07fc31e844b285222fc41d8289021e1d8c32085030bae176c2bc8c9d031227f4466cba706c623324fecee9051a3b8a22dcba7028204644fe41ff8e46166c10a821d03fe116a501cdd91f8a18f4a14810f1bb23e3c2cd82230bb61f742ec8289051a0a947948e6f1cb60a740328393273a56024fdc37715fd043e4fd8289021e089c3f083130f9e08549aa85d70bb6177451c8a3b177628f426e80ef1d9e280c01c862d04ba3d64430943f105e3e5c80b4a3d844e175c10a85dd20620434a9e4a3b8446) (ReplayFast.packedGroup 6 0xdbc20983c10fb91f8649781752d8259523eecd1b091e264a3e7cd151a1a156c68847c188760174a2b47a98b4616746244749839e1c160e5802a8bbb190cb3780450bba123c26b84c301d2024a2e6d73d191a1732377c02f1dcd1b5e2fc85f7041e54ba348d229032a4572325c211284518d621181790315055e07280db09b905260a481570dc117a612480df03151776824970a8bb732fc5708cbd209232da2ecc9a526990de61a783f106f1175e16a81cf28964c022e6c6430d0116d63ff93d88b1301b4034818a8b0700d451145819fe639ecaba453d9b0a0e8c5e545378f0a0fdc3dc44d3a64a3a5a237c713136d117e057818a88b71de41f287c088a30bd4573444d8c7600f4aa493791296218c7bf406f8c7e2564b844031806201ba225c031137910e60189376886b00c43d44397806221ca1a6c03126090d2e0188e66865f00c4b9642c180625cda14ec03125a9069e01881a6852b00c4727428d80623c42135c0310ddd07d601881f4825b00c40964229806225ca113c0312639088e01893a6843b00c44b542158062255a0efc031261d076e0189306824b00c409241bf80621f920c5c0310451050e1218986827f08c41ee9471278903c64cd876a814b00c4037846a8017002c00280be80af00c412b87a70f5a1a949d3862e809f0f041a78c52806300c463781428063015c0c58143009e00c46ca85dd0c7a12542c08ebf20b63ae4a14944d0896128c45b88e3037d015e0188d95092a076c08c8143014a1774027813f20b600fc0c58439006236542eb85db0bb203c48118e51200a128c10a844d0b1222d46f68deb1bde14f42e280571dda37d2078c0f10286076c01f844d117e20ec0ef901716523e520efc143007e076c22688bf10761774027813f20b6077c5948f8f042b050c0ed803f089a22d447588c1101a062c29a84a3044626320efc14303b600fc22688b502222034078813f0c821774027905b0316089c7fd83491e72095c14e865b065a0dd457f8f7d0dd626e20edc0a5006236540ef849503b5077e0528143042a413c5b58f8303be22d474841df822e062c05285dd009e04fc82d90050946203408888c10692088c7a081df069508562ee804f027e416c0c580311b2a14247fc84a3043a22d440688c104460b0410a8f78844718343058222843b3a440a14215822e1774027813f20b63fe40c5880d02220d241a58f3503bf0dd414e41db806236540ef8509201d029605281430c721be42eb85db042a1b6c22888531b2d02960a18639007e114c45a88c1101a1774027813f20b60874144818b0062365416080a51eda125431f8a19051a0d240ed8f1b04b21a6432d862f0daa365c3a08c9c814b050c31c803f08a622ec49c88bf107622d4088813f0cd2087402780750bae176c2ec86dd04d6045c14a92fd127a0d346cb870508363c0411687e9014a25a4721862b1c450b06460880d0bba013c09f905b031600c46ca85db0bb2096c1a1905d1ff2125431f8a19051a0d240ed8f350d320a7432d83530c5d0a360c584c50bb6176450c94251416128c51b422388f2001c22f41db83b63d5209fc13f0316050c01f948d116e203c1cb85e683bf00c46ca84952045062e14681430892013c0188d950bae176c0ef818b206215e40d4851509fe062421a421da856050a10ac143026e112426f852c83bf077c160828d11fa050c1138223042a08747bd8f9e85831d040a180311b2a1f3c3ee876b0a2e13fc1608f071e2a1b6c74a803b25a10b060a182c11b2e1b6c7bd8f9c8583050c7bd8fa8851b176c2eb828d05824e0a196c065055e500a160c55914750a661f593ee851b156451c41df8446085479141438062365424e818b028506beab58bdc8287050c7e58fd31d66013c0d78fc50946089c10a85dd021a38920a1c031092a36520a0c61d0c2a19fa027c1df009e0b04735404f83be0a64740804f00623654224828d1d1e1d440a1850b02810a3602081df009e0cb414688fb05323a040188d950a1239f422688b5117e23ac41d88df165239841b28e58865b077c160832c8533013c14f81df05320cb6a158e6a853300c42898d948287077c0a18e8f0db639f20efc04f054a50ac0188d950582077c24d8fd283bf013c152942b0582077c7f7863b053203ec75942999c5e4c9c029858283bf00c46ca849d009e0a94a1581df01e23f720efc299009e00c46ca8509054a00cca15849d1fae077c779882326262ca214cc0310a4636520efc2991dde160a0dfc32f065a134a0a1ce6b0082077a0a0c6f9028639ac020844d117624e445a8111117e38f472c852d09be050436e826b03be029472141438c7600c46ca85210a0e396473e803d0db604640a184e90a6a39bc47d8dd9027e0e5c3a688432abd050e08c86db11ea23ac41d8941142a050a0dec1bd28f905c66e1855d1771013e10a822308de04dc0d68e650062365411385db043a116c7cf81bf0e9214240278bc91f3a37640b8445b8062365428a845a88df00c46ca82270446085410e8ee908de145c7cf407d80663972027c13f009e01f4453446f844608542ac81b500623654291845b9f5200c46ca85d70bb606fc27f85170af23e7477485130e821b6c6cb8f8a837f089c11187cf0bae176c10a821d0fba1dac0df44359e0a41048158be31fa50b06018849d1b2909ae31c93d683ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x124c95b443f8016149428d843f09264aea21fc00b0a4a1a041578289092644548d8803905e228a4465886304b9047e9d684e480171264340828909be1464280800b0926047c8c191710c7642d417fc2f113e5047e82d868105120abc26f85190a26002c23c88cf09261f5cb22811f05c60bc417782e521564294ae38f0a823f10fc17f811f22c645dc8978ef9216218ec36d805d0ca603fc01c85e5944a097c31688c317ae1d2c3a2885906021e543e3892510ad047e2be811f22da42ec251850793e6180c464411f8c7627cc12f90af10b2128c08f42ffa31242e48ba863b13e5047e46088eb0237287c23b400b89be1a04157828920b64594898843b00ba194c005849322dd002e28091790a3245fc36d863b0a2645f477f87d7216600e417894570bca5544461800b023e046c344868d0e961d1417f80fd2619137e340828909be141c36b917b22f214d424e917d092642cc8b7803905e215f44b9c97304c2216446088eb278e391a4b9c57d0c06181472392f109c91b5e24e84790a0e137c340828920b6190c24989fd0dae0c944f782f105ca42d485b90a51bee1a644b949fda17245d407f84a3164927be19286d713de180c34389f3216a42dc4b98df693e703fc01c95df13191b5e858917322e203fc2f0853516561b5c59349ef8946232485a90b7137b37dc4c3c5e10dae37ba464c0ff0146395c4c6450789be1a04144905b22ca459c283916d0a3e45ac24990af22c603fc01c82f1131a20a441788c110c2261c723486da6e617e42fb82110f9a0c4c342450789be1be424e852a89bf11e482d850d09be45a48b2916d119e27ba26fc5070a1a1a04157828909be461c8c291330c760174329908d216e29ac43682f104c2230caf0885910c20be40f48865105e4564520898d06ee45cc8a183c12af9137e286847909be0bc485990bb0926233c3a890b1094637ca26fc5070a1a137c23c8681055e0a2446488cf137a03fc85d89ef8ea2534a4dec5070a1a2cbc3a891890bc22cac9b988fd0d09233e2ff953c919344c4429917d21660174329863b0ea200e413088c3119e217c17c82fb228224e489d87070f3611448aa44798d020abc144905b01de11e48b29131216600e4178800b22f6232426f850d0a0e214c8be863b0ea2578caf08261119e44ec0f488592282455443283c114820dd4abb48c9851203bc859800b1a3602342a8849d22f61f14464852a801700e428c85130a0245fc8be91790c762f5caf082610b42216443088eb105e002c5ed447988f2147c28c87c50a1a1a0404680ef0512416c68d85510e3e4e0c85b8a6b05e20974430882f131a124c8b948c98e3e4e0a436d0b72bc644f223cc479093a1a0404680ef055e0a2482d84931e7a21b2228c69908a121b64de82f105de0b9485790a32162429485589ef10da23241a449ef8d3229047fa837705f2114485349bd8c76097c42c886110ca20bc4de9163216244bc8ba80392bc6578405f8ff5227207a404d82f91a96454a4dec63b04be2184417898d214642bc85c885f1272216446088650c76128ca1290a514823fd41bb90a7137a1a6417c84510e0e1e6c85549bda1721d4485b85010b2642d41d1857d17a9263601c8f9688f303bc340828920b645b424990bb22ee00e417884a3014602fc414882f1182218423c89878c0609824b9c9a50a9d25ae1d18969873a2ee23e8c7df0fa21daa4acc73119d5255e33d93830cae153a49ec5b101e123f619282af008a23f42b993e1049a1f344b88021135d23f619282af008a02445bc801b00c2268418687db0caa5a3c34e85710b62547a439c325055e17fc44a93490122006c4d740ad816202b40d344cb957e132c19e8ba8899737042658dc88d031a044398499012e23ee44a953c91c705bc20943c58c8619fcb79828d078a0d2a46ac24f18f522de14f88818516467a340c04d0932018403288a312be518a2e6c643040e173434085010cae155a439c04d00c2019445180630032126482d88b701022204898828b10e60bbc17291551a9644ea439d5e521661a0c01c8741040e1c7c439917f22f6554428086db22f1233619c83231a9d220602684990a42146c3e2850f0a4a03bc0328881258e4b0c95e9671119a1e4c3cd8836919b2f5c01c91189103148424c851b0f8a0134040905b00c617349c1801d028603bca88905b009a018c2e6938300ca1264321867f0cae1c5c41b8881188e37fc1f58dc2916f013403080651146025c453c68318ae007a451d6f3062521ce65c8cbd0aba2da2429d2c10a1e45fa41bc83720b6013403185cd00ca126442988732ce232f424c804d00ca59c46618c030b4612749614873809a02040328499270622046ff8df9188e32e42d188732a22370a440c8a30aba22045b448a3997a220614f828b233521ce14f93ee90a7025c4298b2716622b545708b2b0b46156c5978c571b9e2c747a18b0e906f013424c883690a759c4570485185c650b416c8902906f00740a1809702aa018c41b4843a22a44a46fb910c818304640f1803710a20302419c7870b2d051608c81e5006e034c4198144905b4fd482e48239346121c05a47e5890e164a026c04d0e3e1a0a3f0c10d1e7a04d44be47dd8492346c0d8404d809a0114b788621012a056c4e986570cb6187412486830aea373c79189ef2e661dac40287e1140e) (ReplayFast.packedGroup 6 0x346c5bc457f8cee16141b745358a56255c33b89b50b61141e24e84990a32140429a850703ca4b249bd92be8a6b447c9bd91168273124c24e8499032a139428c850109be1d0409c911f222e00f472f41398926127424c81390a0f00dc4158ff126263d1a274c86104b9137e321867b0cae137a272d11925864ab401b81e501461386621825c89bf011428085790aae56ec264cd1b012104e601b813903ca4abc8db92a1087a028c02e8f0c887f15e4253911903ca4b0a05bc1dd031e0a2424e849309320b8c060811f001604dc82d8643008a4dcc7a485ff0cf6188432b843f16f2024447e899700962afc8d08607094e04ec09c825d10b2219405b9105218a278c5cc40b783ca02dc957843d1e19129e3148c38887f190c2ff8f4926e6346c9b183c52d0d08266cd956917e507760c784930932030408f800b026e190c022843f041207749b1887283bb0be418a843f2a7a346c7ab8f3d03ba54d44c1443f811a23ea104c4990182047c32180450412233c048953d00c64dcc1e284ca8413063c35484930932030408f800b026e190c0228d1b1e7a0f140ee820926e617fcb4343b592d635d41d48ba2841308241bec40329fd082601396e304122fdca9a88e083bb346c1e28f3d076a0df40ee43c5895e0e5432b867a86fb17fc1be8de483bb0774b7143b592be54441bec5e312f907760ee871f1c6908261d48b1113650776270892912fa02d417a8372831f1264060811f009a1a0c03080630bfe12bc0c7953d0102257c9cf418f831e0f6402680630d06047c25784990bfe011400d801914d2268403086b1001604dc0ee809701de043441b82130a321d941e2836e83bb0204453418f809a018c34180c1023e12bc0c785750eca10c49cf418f8c8619fc30e905b009a018c3418207023e12bc24e801b0926002c09b871f06da14ac82e93f506bd046e08d8d0a81871f642cb40c1a0b6030c144804d00c6173408f80611146006c00c84990016190c24e8493031e0a240ee82090d320b846a593f50cfe187427e828b217e466c8c9919d01fe0302104c28b233242fc8cd918b09461a3c46441dd8516465a0c7c2e3268a432a08dc4c91a21030e249849d0236002c0c7803d06fa218441781dd0932493487380a303ca0bc4061418f893a046c08f800b20b6063c104924506fa218441c882f21ca03fc35e437d8c763dfa104c63b007a098c42c8f87101a0d2485f418fa4663e1c871411b823e124c08d411f8cb60abcb78411b8016416c08d811f031e14642868499233648d491f924d2496492402e843b007a15f429a811909ce23d400680a321cd063e24c9250823f147c24b925082371274104800b20b6046c923923323323e4492285190a1a490c92085e10a6a047c08c8a291382129c46388f11202139c46f85630aca15fc0c783b48237002c82d837d0a32143408d92372476438c01e82f10232028c07f80bf01a620a208dc4a308a243ac874811b21d90df691e84e521e1047e262837c8017416c34082890016047c2498499087e127426f9147229242a4272c4a308a1137e28d85250a1e496c91e9255248e046c92e443fa2961494928411f80161a04144905b023e124c0ee8499229648d428d85210a1e18ec925924d249214d436d857d09ca23d443186d721cd077624c923e823f002c34082af0512416c08f81dd092645220eec51b0a1e0dfc21f81dd0926490221fc49324650dfe249924283bb18ec249919921ca28a401c82f10b71047e0058681051218ec17f811f21521484876411f898a002c34082af20b6166c08f81dd087e143c91b837f24a50df62f0837c887f166c262914f228e0dfe2f084a306fb37bc180c7c510d9077628d85012299047e34082890c760bfc005811f0a3642a208fc59b0d020a2431d82ff0016416c87190eb0237128c26289bc801710fc005850f0a4a148428d8681055e0a2482d8499023613a408f929f253a137c882411f8c76077488c911722361d4429a86db0afa047a0eec63b00720bc4051826310b2218442f8865118220bc49c88b9131a030c07980fd0a0e4afc95e9025236607743a88ff514822894383830106fe0df436c87992619141e31d803904c62164475886505e21b6c5eb95510fd21d448da902d25863fd4520857d03ba1e5418094a309c913a642992c9258e447c951857d0a6a00e41788972823711c408d84e905e20bfc07f84510c0626342518829254e5d0495444e9a25244ac8929397130e210a228c2f10a0d046e31d82ff09d21d4488491272242128c2be845111ae23d408d4451a18e18ec40d888910c63fd44fd825f05f25ac486d82ef08a231aa274c4e9220e448489184a30bc237cc2ff8dee89d318ec36d87031282252c475886304c600145ed84e90afa14cc8938df7221510fe005850f0a361a04144905b087e18ec34485e509264a6494b87510db61c0c4a5886304c600e48814689887e002c287851b0926126488792ad09be4aaa2f2c43b087e18ec005850f0a42146c34082af05120824249868925724acc80891af22261b6c02e865300720bc407f85e48d1318ec3a8868d12961a2443190c30daf00e4131468d8c761c0c38395490db6480c95a879b06c2499a344c941129620344318a2904c600e488844df8db61d4423cc2f1144910fe005852520b610fc249929a887f002c2878525087e)) (q (ReplayFast.packedGroup 6 0x231e351938f0b62571a346c7f10fe6382229cc73f037d0cce785830e84131a64317419b84120aec03782e3033657bc62b825307e22de4a7c88c883370824159827505c60be418a853929160aec21290510b621c3c3b686150d5602340ea961b0ab201bc212827504e6037c9f882e310e601d4af28333102208e434684c5020a17c40c5891b02ca20fc0cd813706de013c095835e8d1b075403782e30b92231c20943339b8e0ccc704420985c64fb415d82f9062a1094037948b056609d410495ef26e6101c1f888c90d320c1c4398c5529f21a3430a802116f20d7c0d3836e91934f9c444d53d09ba240a104c2e305764fb4159827529160be418a80df20a202340ea868d04122324ae9888905e243aa464c06f05c64fb413a808d11921eac3d880df05f20c5421286ab2bca26e47698578919309d413980df05f20c54828868d03aa0224463841302c2274a463d3f101be09cc13a82f9062a0b540278929114f05441b748a38042061a444c8890eaa1d44896488985e243bc3a690f090e70f1c05794f890db185462a849f07fa4e3a0b8c1711b8d026604c962e90af1eac3d881be90a74d0ca7c48518422087c0a481ac908705bcab3483788721acc0b7870e905b58042bc4829925225f405a43e1987e0f846d2474b8e9620a493e875124f120a63a7875524f5206e1aa81348fb35b6cb7d420984120cccadc8bb88f8f594c8734799885e10c4108945e8f2b05344be474ba44a488c3a6921e8bd72b5c58d8b3b168217ac58245398d8e14e23a2c08f043208444cc81fa8e1f1394359470984ce01fc135838d087218ba36cc01b13411b5e3e987c90ed1141e36b850718711b5e1f483e718a114e63ed87cd0a724fb434995670e2a1da235ec0672e7e1c3a346c4250d191a3e23783728d1b19144db85b90d650bbe31f869905dd19c600585450bb9178e080935e89bf061c0c5435b8e260dca177c5cd0d6501be1ad806f01be137c34c808f05c60bbc31f86b30b9a05bc18945cd884a0c2432d859485df0d6c03780df05e20bbc17c808f05c643f415185cd1fca0c4c86087cd0faa14e49f689750e121ee424d849d21f243cc36886708b9b0bbc17890fd05460d6c03780df09be1a642e6827104ea178ca0b90fd0c6e0a8c047895f21f21b4486f82090b621db41b9851b285243ca2e6c2f105de01bc1ad80df0546137c18485cd0bc71264a1590f28b9b03bc6f290f9021615142ed45af86ba18ba2cac67b09cb266c10a406f85de0bc41ad806f295a0b8c2d790f90b2a1372037c4df0d320bc4177835b084a023c171830909ca43f431f806f0cb61acc33d834d1336112cba644e585e20bbc1ad89bf21e6126424990f9097e1b44b9f84e51be116e63d682c08b5f54f42cad3712bdd141e1f68dcc899759a44c1435b8996137c17190570a0e0aec158865b011e4d1434c863f003202bc16d862f06b61e241e9450785c6137c2838e8c8a5706940d5818a8a0f54a45bc934489cb43dc87a84a321f1137e17785ae899753fcabd443f824e00aa1dac0612c9d0c5e10c821f026904e626288ce81832c3c597839d1639017e02f9532816f268c2ca400b876a04e467b800b083e2004ba4804d8f560a32005c139008a190c08f80c1062e0ed40c786a5093a126402680b700163d244398b790cfa132c16e890280170ed409c8cf70cae59140228643023e030418b818f0926127424c804d051202dc005905b2a7a10fc0c484df0a0e1394a5a87ce89bf04dc4818f0b2ac61e140df87b10f5a0dca21fc67d157e0cd41044139876a1a9418b8325093a1264026811f0c86011446785ff0cee16c44cd88e112aa1c5cb9989210a022de404881390dee018448183c110a10ed618b80b7023e002c09b8643076a559c3598699078b0c3c81943b5892612743218045083e559cb848c1b0d6619ec311880526ae315c0ef834d0ed60834048852b0e62165c00d84fc862f02dc18b951129be093c2178cf70f62306a18bc499009a020c05b800b026e190c02285cd0bc612640268083016e002c09b804502860c5c08f804d008a416c0058137018202dc24c849d011a020c2e68d1b0c86170435283c509be33dc2dc973d087e0ed45fb45cd8d02190c33b83170d4a17344cd868982de0852340c213044a04322e6c25b2df90c5e32183170c4e1aca18bcf3d0926190c0a1831706de0c5c1b9841307820d544be80b500550c5e38f8c1b0cf5013605b80c1023e002c09b905b0c86013424c801b00c2018c2e6849d14d21a2418b80810d020434109868d0af20d34257970927a25bf2346c0452de2195c4b7895b0e2e306a344cf491bca025a340d5110d050c5e05b804d023e01844518063001604dc04b83170aea1a0a18bc0970362092c18b411b82362bba314c7870b21132603184c88bcb20b4abb457f853e54ca29ac56903bb04ac0c3418f878a018c0bc8090816f0b8c08f800b026e190c02284930d52063c14481dd016e04e40c4808d0a0e0c942bf85350e261a144bd8965059608444b84535808a002c09b8493093a063c17186a903ba02dc09c82890312141c0468325023e190c29a852a8aff4cc4a9482f5132514d622283730b0a1bd409982f507f2195c4c9839506bd04e6144849d09261264060811f001604dc82d8643008a04e428384e50a6a14342bf85b98cf64e0c31085d92e7a) (q (ReplayFast.packedGroup 6 0x302c5ff8c00879f0d541e74aa384621fbca204aa193162a622f5c7ef174a254a2d7c2d10b5e0f4a1b8c5eb06e10fde1fb957c953f24b42a94a9d87ba36c254dc089125224b40968556953302bc1704a978a5204b440b43fd87fa14c254ad73f0cb258042334a939f0a48b2548cb0b19d92a3e08281030315249649281be951b0f943154a8b96fa33b4a1a8d1095130a2c150829f20ed2a1e2c48282950b15e42828f4e9503156478b88f8843b537410e878529f129ee150908a94ef01345324795811e1e541b94a7398320fac6974a71829a057401542a9a0f60aa414791bc94df345c1f58c1094cf072c4c048f996fa23e46884a59884229620d7d25921d600e40d7443398ea31f42198b5e87570eac68383a517110eae1d383ab16f522264cf888894cb319c68a4a6184ce0a04111c07f04451ea667f901b1a211bc63788bb9074e2f3a3cac15d0f2907660ec87a918a2167c7034a5f998632f42d18c0294b302543a4852a9497023c10082030086267a524c9a30b25030e10d80c28f1f085c05a894c89ff1e3c27f4a3d86be0da24dec733087226f23f0cd1b0fc1287e65a839f1af90a5614a8a1e946b2db4657839b193125a66638b730aba334226fc22709bd166602296f489ff165c27f859892cf30245fe839d18012326092812d0a5922263a48412816302c44d1848c8de30eac1d28dca8b9b24bc01581250361101e64f8cb5073a335a1fec6f10a590fde66e93b086370b945e7896917450c66379836a85cf0d5449442e5ab720e6c1d48d8883375cf4143406f92fa3fa2026c2e705ca0c64171806f033601344b39057100a4d541088a6926010b9e172831905c601bc0cd804d12ce201482b84250c7e0c9434c8c55133628f2172c19b0c7e0c64192806f05c60b94157831b2892173433b82e7010a022c1fb830f061a25943ed87cd1f56087c07187b50ed606a4b8f43f7884a1a6441b8a4b0e1d0b9e0cd82e300de0c64172831b0b9a0abc1fb830f061a23247d5821105cd0fde171806f06320b940cd8b790c7e315418ec3fd29f10c6e0cd82e505c60c648199373083e01bc31f831b07ee20149ab8211063a101c7d586b32e1206fc34b941b09850fde18c819b05c628d481942e5833618fc17182e507ee292498c87cd100231544444a57ac32126cb82488990a24c022e6c42514450fde172819b063201bc1719033083e315c511431b87ee3152172c19b00de0b8c2e68a49083e288c9ab821105ca4c042038faa85cb0b8c0cd8a4900de107c51182b126ae084412985cd063a0c6c171819b0c7e0c64192806f05ca101c1b089e70d66563c34b8e9709850c7618c88888637156418d42e586320c74172907f063606540cb90728b9b066c31f8319064a01bc171869918aa0fdc2e682b087ef51141fb903286370c6c0374a5596f20ac2529c9cf093d293e34a8790949b02bca1d4a4b861614aa524c3192a490c6e20282e3063240cc03783f1080e0c6a523c36f009e104a18cc19b00de0b8c18c863f009a5444a91842520a21acc3d887ab051a19fa026c63f190a32743d89337083e013251fc0af05bd192e3259414809b01346424a3d8f5629a40df4a3b8c7e27f2026c04d277d28e65cb8d5f1acd28de3f987e91c6d28d6037841f14450c6618c9511083e066c03782e3144528b65ae92c294570ac4513c65b05390c660cd82e30c7e0c64157957b10863d5a41bc69918aa289c4cd87b10ed50c660cd863f063201bc17182132af6414435987b10f560a3441b832e944718fc67b8c1b0f621eac1974837933620da510c34f0825287e06d897694331f6c3e6876a900f136c403478d8f121e344704a178cb25cf250ac151005528463ef84210442155c28295770a060dba4f7c35112f9066e0cd89ee941f48a43a7928e941710e42d849e3ae7e0aca491c7df04425a9402c4145a2964924873923f028a4932178ca652b9e127a0cdc92305e2066c4f149f589b627d2501c7b50c8a27f621c86b293e74f4c3b48733050d278ea88957a9247066cb24819b2a7d17aeabb852e85e3066c03782e305e240cc20382e303360bc481989e31836248cb5d8ce3033601bc17183f106c617aa4f1c19b05e20b8c819806f063a4dcc20283f106365924ab742f1833601bc17887b12c1d0bc60cd82e3183627cc04182b3050e409c044806f13c6537c1f887cb288a25e401080db12be1244414821707260d8c17889fc94031aac352873687af072c0c5812b07ad189e31386190d65228e00c88a28bd75114178d0d505e21d3c8654483a64a5202178c2e505e2434a112c48310dd084e1098225020d0c76aa58335063a2af218dc06f07b228042f5831b1aca35ac611862b1a85280603783d9066a0c745668b0915fa18ac58149fd9ab20c747074031806211b24f9c2bb13df066cad149e3833655ea4abc24303f918961cd901a8337066c31281d512ad270639b81be937b16c43b446d980321b624dac03108d126cea2e8cad19864c2465e49a1995a406c65e499985f20c5421281bf06261cdc3318284930f06dc24d8c5e92e70e6c64f496f8ab25a4a4b5c1250451255e0cd957092831a543c4862e8db3003c36c49259da61ce43174921a8564a2247ed42b245923eeaee93f08e6f1cec39b862e81af2ce406b47878f0e23d64d1859691bf16c40cc469f8d3e06fa467c5b106dd) (ReplayFast.packedGroup 6 0x26e25a0cc8d11f1270621189c083c749bc88d81e322f92cfe1d2839917592ad689381e323090c7e18f8ab506722fea4b9c973143d2cf61e595b706bd2cee5b18ca0967352a4b9f4b278e6625e258fc18b060e12ba58dccc3194632f422d8c02962b186c309867e962316c450c4a2186e628841b74b098b4630e21e4c1bf1eae0f222edc4c50bb526e601c803d2159257e32789b8838f071c54c43fb87f6095210ec21d2af90c7e18f8c3e91db25f44af45998982133e3ed87d50dee262210ed63f27a9025610e8095099e5bbc17b86990b32025c47689eb28c523b67ab8a692c621b1c2d84599adee537404b94c900860da41b9870d0b31133e04a821d13d6025c17a84cf0c7e59bc58444cf843a0bd404a89eb012e133c10e82f5012a27acb77809706222c4438688ed13612c4604a821d012e27ac17a8b10960f2c1c65a4b11ac622c269f89462960f0c9c648459985ee5c042cc954328220d7a2ccc2f7069e1664ad64b05900615c4b4a478387d6367a2ebc259026655dc167802a843b02542eb805b012e5bbc082935718f63d5c9f882ef043a09f43c1421da752306c3fe821c937b1c343fa4783a9ba5bbc04b954500ca53249d48283137a010c828838b119d175e04a8b050c7e375c2eb80972dde5374b37867f0d0241243978c1b086a1e0c3f14b05812a025cb7794dd0d02346c02d951118f63d5c4de872f28c2306a4dec06527520a0c4de95af0f9a53e49f84b038c2a1aca537ca6f19fd025604a809703aa5354a7f937308060fc42028c85183650247e3933d111f01344474aff95fe56b256dc04d19be3ecc63b488f95b62fe2347c88f0d1d2bfe66e89b095cb0a7c8294adb98f231fc56cca8d18e52b4628a87130c62127a554c329190127c66038cd5199a2a34653488f911e0c8c19d8b06911f35a41908b3e8de35134944468f95ca334a326c9890981163e4ba83128b1b017446145818b1e163424f4095812e2b6404a44338de259fa04ac095012e10cc2c085450d1e0bdc341857928c65bdc04782c915523d5c32687db273a20b628295ba8d1f1604219809705ea1a3a2c0c095086616044164853909225fa416c2f713e220b22c0c433012a20b420783f905ea16045684433812e10cca7495e4886710cc429888f266e31ecaa280652752187402b836b06e6049c9e8804312d9223e60d93a9266d214e04a888f105a10ccb518423012a019402b8852911f02544168c1b0866025c04a806528124144359864510a74e741b94433812e02542ac807507b2214c26d95e50b82346c03080db01be189c6428c1b05064d147e38adb111e31c4219816b16bd2b6e2e0838f072a2b6c3e58cf490a7025c04a933718f6016caa293f110a64ea43318a371835214ea6e88530af12b669b19462863f2fec18f8c2295a31aa412b88090af251dc7a784ef0f22088c4d84ab597f60c8c60f49f180ca4e741b9857915a255d4722473ba6ea088a326c6af06e60da437589b1147a25d439d86668b3309f456c40958d06025c04a8499156a256c24e87c50b3219347e3933d13e12ad604a8499012e346ca55864d071e0e5412d873b13624cda0e8c1d10f2127c692c92390c9e2ad2347c311099f24eca314311aa8a0194aa180df06210eaea5589b0812b025c04a895b13e20eac7e3880726790eaeaa292e52a864ea406f86c727e2187433194c92bca010c5598d1b093614c408780571552504460d4095812e02540be96010a8a4cdc35786a92dde5374573873700860e541c882171a360d4c24d84910c5e199c3ea8597102d025604a89f1012e01341d594c90d5e1aa4021868f0936095c29485310dd2133a476c27d28c51a3e12b8d1b2956133ea31827d0c5d025604b80951f8e58044038c8e812b025c12b8065012a010c403896f099e23b4332868f2ae9133e4b793832e7e3fcc267905915fb135c30f49f193e248b2573c737132d2b6e1a783531362104a568c08f15a12b6618387f49403280451bc16f10ad26e6151955e90ef21fc43b8814936f0134a2640578d56015a2c5c59f0b1523de06d88f6935f150c4dc47f58a8626da162c08f0589051e150814682cf1fd40b349adaa7226ba4d5c5431359263e30989aa92f71cf44c7466f8c4619ba4b2c54312f521e62a18964867f013419f4341809a0d023f2c7f1146d177611991348baf177400541d183a21f92071c0e30bad17a621285e88a6f200429b4873809a21e241ec2f510e505fe0bf883c8a87150c192422384ce088a227c5d3294500d601a844e95af1f6cb9d41478066051a4bcd4e512f1016e026805a95a30dcc183827d08dd2b3e992827d0b092b365398d0686bb0d741e943ab875656d21eac1cb07a92b2e05580af034d22064408a9287870dbc1e1837293ff00444ff494d872653944a64ac7854649c2562c2a121112af6151924e956b492c92c8feb21d5265ea72899693931b6c4e44ab38ab25a92558cd8517960e6c6e345af8e2a1daa1eac08f0b5e0f52097c12f03152abe52f8cbd27de32b2553c2f7154e56b2556c08f12f92aae6018cc307d632b2553c3cd06d10e8662083a118512a969a7901b0b36131470f499d881a26747f4462b954a101c4b3945b0c560e72552caa715490e766508c93073a32a2554d3a90c3a5bdca6480431479287e50f8bc492e725cc5b94aa79bba0fac1ee8caa954b)))) (q (q (ReplayFast.packedGroup 6 0x263e37589b08fff1f7c68c41f784ae07da057c0af16791fce3ff8e868b1f150c2c743f587ea5192351c6a30fe51f962ef87e48d3b150c4c7430b8d3a0c2a21fc25b087d082612c820890db0bd443648c784b2231a161c3a3058531862a194329053022441444ad8ba212b200bc259002d28462118a108e13096c384446f8a8611ba227c41b089d269e32289a6959f2b3cb0044ff9b32516a0e9c1d309fd14e65819709101214e21e8c35707a130566948d1f0b4230525edcbdb18ca31b42ce8c60999f1e3c5e74ccd8862410c2174b6d87462db2663c431085e1f34a964cb99a4e2a3467e4cb7809a339c57c83291a592fe610b821f17f11cde39b8ca6995707c4ab344e180721382654cc1b160626ba4cfc99f04012f6e5ed85a30b3e38ca0f1c69713a900a601481e2994f1e3c1c943c580b60f1264fc195032e41d255bc239156d0c2e185965e993b09c4b0048498dc225d4980427b909209ec3ed89968fbf1f2c3ef4b53a592446c5a992be99375b0cb6287510eaa4b2a64cca0f251932460bc8c8f8e6e26425cac2cb172932061af80e3050d245648a89c098fb2fd45ac83eb178123ce8bd92bd0232446447992c4838b071405a446d90de12f4362846c988f312c623855d169d1d3693692710e9a49ca5a2c4bf2aea2d1263ac6a7131221ba62dc03d007242ca014cc5b005131ce4ef84c0985f09cc6174c7184e625fa637d73f097e3062635cb311b9a0cf47084c67802657e2058c219098202c22c6c0390b19318e35384c0964701745914c09a23618b48f14bc387d65984604455b8596310a112c02b0d4e089206bc55b01ae0ca45e14c539fc60cda53ed42b24bd23ce31b88f294b70c5453e832714b526d672589b496470bec4614b21806601e254ec6011d2d1cee2bc960b0e7513f62938c5309f919765908b228c034f9c30044698cba039c07584688c032a74b9f86112bb11186029933f2e8e1804230881e97372694a5a4a39942e323467b455b9472318c2ad8b9a98c728e46af8d6098bb083c2ab4bf387fe2fca62dc1e703d242ca62cc7a70f5a0cba629d6b30a6131465e6833b16d1310e370830c985f0c244bf4bdb97b638e25cac27300552aa65548c9a8ab7156c2b08b948b87170c1014c298e2626c219bc33725e9308e3688b2c983f41846464bfb97f63732037d00300de3ffa60ec25904ea0c24272412f84ce01fc12c830704e60b2c09741f78f4e1eb438881f69833520498d8e9697f7371c5fd8c38968b12f425d80e9296d2a769f3973f10f25c3c186415f84ce01fa0a7ca8d168901be0a7815f00dd1e0e370930087ff0ffc54e878307660f941ff4c099b9238441f58c4c980f384470684c71be92ffe5708cbf099a32f2495c6b912552f5e3cd8bd68fcb1f943f687f71c75272e5ff81be8d4f03944e541f18f9a07c21a5c12b069504563e5811483ef088c35341f383ee07cc0c54bff84461b2a5fdca8d1b3d2fe605a892c8d5b023c35687b992aa1ee25f9cf8524bd2abe6e68d5b064e384239dd65d0b250a0e39d8282953b2a746e64aab8f962aaa05cc49101712aae3e987db1249259e7c291fc8fbf1f4c3ed87df12491fce05983cd05c1042635083cd02120d2a1d3ccbd1946330c5b18c0287330e644b343a195562aba1ccc3a1074e0e6461747578fe6412c3f9875697e31cdca05445f8156117a5f7d15524be54c49354be9874635b2537d32321d5141e2838a6e975f013433e4aed95da2aea5cfcdcd17a20e6c6c5439f973e0e941cf8d6c973f2ebc1cc8b9e963f0f3458f4aedab822bb25f1ccef16f90c6618c8b3e97c3013457747a9809a1ea2579cabb15ee2bcc5858ae897bf53bc6e3478f843e1e3a5eec5050a060dca55bc23d04662ada5edc5a11c612f6628b851506e52f56a15922e8f6f1edc9ff4b3f86d656641b9406b80d612e2521cf85242d287eb6b8a42830701340c193732bcd064e8448193229525ce50f8b3f12e52c7e3508790952b05841b94467ae7e119a540c90318ed20de12c883694f7013463b4183acda013463b8183082a060c026890914c9060e0c1804d18ee0a0614f8a7a8307013463b8a89009a299438f88f90e621dac58a88050fa2196c0c182810cfe2a0454a9343030a190c9f394a905be02bc58f84d7177609525e9c50906e52f3e39b839488cf58042338eb50cc20e525e2cbc516d1105699c82a708292f1664b83a319812eee2e381610a610e4639b8390906f20dc2d84bad8c8628ca41bc69d0d42077a383c259106d1c06095835e8c0b1c1c3028700975716cca4e4a1582c6285220ac2a521410a0697295611919060e20a827f2aea0a040c1973c974f037cb2f47058fb653021e8c3d107a60b543824a439486369c1f28de89607188c5814ba59b9619b46e44b9787be328a551c3eb15452e0e1668736928b24344a24a43adae310250ec04d062a27a41918a1c825f00ac095c12b025d0f8652183e12ac92dee43e833e879756b41e582f696ef31dc68a866d1a2511ce31b847296df1ff43b445ad8b5a3cba5b6cab916dd1a7e3da97488d371a6c34f48df8d361b1446f4b6b80b64fc463d4617897a185c25d41a183422d8631b8fa696bf40e441a86c50c3d085610a8857011d2d6e7c2928896ab049cb6c4b5188461ccc21c455f9a1a2df42af8d148b7f16fca794b4599420c9c64149b98082) (q (ReplayFast.packedGroup 6 0x19b654b836709f9192e92b925b0f36487a315c0970305024e04a80810125165631f85948bf716ac27689c30bf61f4cac645e9807209822edc033159114e66898aef099a3442297c0130036024a076c06101d9144e232855489ff106c20b8d74898f313456a833d187112166008b3b1969113e3bc844e888f36e4627444581be3d5c27b858e88832ef46f54295a712400c12182951fd1080688e862d23c907ce1218201029a05740f94423884653ec55a4423a2b243ec0f29276880f013468196091a490ff60408a7687db4e8417d8b7b10d10fa61f48de907da31021e1c7b10f5633ba1dbc267073301341cc40e381c600aa1cecd1d1a090e660408ced1a2a34445be80991a25068e02681a3181d0dc61358b1f037d0db602680812c3d0c460268327181a0f7466d428385f6017453a426facce2f240b98ba283f3194413741f383f22ab40f9427f82ea4daa136c3f9059e0bda124c99b2a3d073e39c89b0837b300c627866d189906d651582ba834b3cb453d41a3a932305a0aad65706e501c612b80710055053e6c784c71b39030eb0b966e811b1d8c34140878fbe155a040c39901860234040824902aa021c20682c4811b0e640468a1d073202040618155010e274a0a5c04d2bcd05162b5817b0361030e0a2821f0186023c06e80db02b209b406f94ff28c50516124814f0346030c0a59415010e053c04781450492056c0d8822102ea05ec49781a50e2628f4167957f205e125454b41a7859e0d7a0d2c3fd06da5b04337835e8297053c1249495029e09240d180c32a52053c40380c30492056c5039063036208840a541a382f2551a0a7c0c3011e09242b585730aea50540408087011a06a40d28a59029e0df408681a308461e5c4c2849b034e191439188090d5226c45f8827d0505069e0a281b506d9068e124810d029e0df4a0a80870186023c046808114b215d42b981a30a2a140c32287130e46202435484911362518c52486c726ea26620d1c249021a505404380c3011e02340408a590352051424d8370829f15d4a0a808d0d06021c061808f010229640d485730ab20dcc3228723183632a40de414b8c8a1c8c29c40c3839e0e6404680810492030c0a5821f01b6053c0d881590c42095c30c867f1f8e27e20a7c10301be087c0468087049215ac2ba814f03460e3c1c9866327c5068e12d89ee829f1a0c17a83111f8e0df435896bd1365052e0618399011a021c0a78249021a0df431a84c503460bd40a5818b09220edc4c941a387b215642ba852b083e108459a89a1081e18aa0a5c2212a8d030e1cc8087029e0514061814b034e087c0ba817b03461edc60d8b030c4e3f3c497810f19e1069e20f80810492062c0d880db02b25354313414b8186107c1cc808d010e02040a7824901de15ac2ba81a50a5626d434185e9151e036ca6f87cb0f9a052c13f93451f8e176c540414b81b625e2061c399011a02040a781450492030c21181790c6a17a45478e4b01b60f0c9ce814b0fc6127c24281a70d661c9451041a782f21ed43d887ab0d56111c48a414b8b8a145451040c38732053c0a2839d0786040c24d80c30e3e1f440d3853081870e741e1849b07320234043814f07b2051424880c3044205d40bd81a3102e14c43db8c7b27ea4d4c630873e8187131412481b1151e04dc02680c302950f0e12496fe873b0e64046814f034a280a1ccc15b0c950b666458cbc829f053c0e7c573100d06f6a048fc7111d053e0a7837d03aa400c0468ada829f085c124815b03621564801808d1e460f6441e8f3d093612440a786b107f21abc35481bd0df21c4c1b183b710123cf4262808d0d06021c10d8219042e261431787910e6e088c7e389a1073213fc203845b073906f6124815b036215ac0a28445036b2604297414f82b6053c12d96fd0c4d053e0ad80870102086c10c8249039e2224471872314020f0a0a5cc111a2a3444687868d037905160a2814b0b8e275a0a5c249028a052c043808102aa304c289844713a1052e0aa81b50366144c74d414582b61f740a58a73011a19c40438081182609242ac85130ae615d428d850109320dcc223837d081e0fe41b7810d0882036c06f80e106a2550c2498d4b1f8e27c45248145198606340a789f6828b03bc0a28c09063e3324203414b85b2052c539808d0932021c124810d143a25f216cc7dd0932225422a8a73011a19c40438c13049203bc2b581a50a36043479e868101b6037c4da844706de25f41a883552a860b647e38c771206210c2ed43c386de0dcc1e1834b0f622c0a539c249271206d60da851b03590fa653983e907ce31b260ac63b267d02be0c5812b015d280e2f48c7a930355e412d905d049213d44b089808e7f280c60d873e9827146429287dd89321f72533cc131829073e0e78a668a73559c60d85389917322c7044cc98b42168c6644ab78fda17c2483cab7120d33c631880b499cf09c4a564af799ce2bda677c6a51249339e02693171a55338611581fd14892d366738c0d19b62a3467048499c822d3218bc64508de0c5c4244ce9a1d6472407f862c939710e44e54ce38b9e174c2ea8e14958b0a7c5624abd853e2af266bcbf919190f5601083d505c133566ea8b3e95972b2c0ac4cd38422087c0a481b091e723cc9364c65893612442c9493397f21542339c637126619ca59ec78f095d) (ReplayFast.packedGroup 6 0x16433c86770de616141a981db0f16137a04ec04d013a513402a409d8102025402c86770cf2008c24d86990412096404e82f501b20dac37a826b0eca149a06cc0590102025433c8259020a040c15780830112132c16589950889027602d870e8047020404a80590cf219dc2fe82af0512008c82d8681034603640a781f305ae2c5c04e82e32196210c62a82590d32139204ec081012a0a24193809d013f3e14870409d807208dc20b8767051203bc316825d10b22184432882f131a02fc003809b013e027401383d92baa22bc105816b04d246648c593b1092a21b216bd251246a466c873863b009a0c9c329858c83e703640408095055e17f402c802320b6068c3408d1b2a220a2407796e324a248d48cd90e7245218ec026865310e60fb402e803910c2471c461882f05f240f401381f3191a05c492541f38ebe1d941e482f52ae5053e06c8081012a0abc2fe80590046544414480ef029e5b8c8cd9229068221ec439414f8102053c5e687fb01b201d40408095055e17f402c802320b6068c68d84af0d023cf433c95110cee0bc40f98435091a13dc1ec83e7073a0f84047802702de139416b939289ef1fec9f4816b1b0d10d63408f3d0486043406d879507b2406c5528893029a08a20f9c081012a0164011905b1a36036417887fb00ea0abc2fe81a3095e1a0479e8435091a0cc420681f2891b0634a1a8c2c886b0164011905b1a360364178963d0d623842178c5590aba32346fd414f8bfa382206cc081012a0abc2fe80590046346c25795110cd2053c49d82f117da0bc41608903010210d45318d031aee35245df8dd305ee0fe420783050d7e03642ea8da31bc6291461e81bb0fd6241449f86d2886b0bc40408d392d010bc6160890305e110062db86b91a6d0bc60408be305ee10342078a45173e57341788dc11872168c86842f1ad160e6cb4242c181022c5cb71839b1afe020458b839b1b09053e0408095055e17f402c80230346346c25786811e7a19e4a88867705120964104872d0d122c0c171830505ea29141b9836b004e337409b86f301660b2c24f84cb0b3606fc3f38bf3162e5b8c0c6839b1b0a053c35d8d6e83471a0433b875d0ec2068c505426d91f22482110c85f12721c0caa486db240d009e047837306d6049c49440238102025402c86790106022434080230042009c110826d13120d6427b426d80b2008c824817f1bbd088601387630eba1d84110861f05821a6c4704221804e279a10dd63708d9008e04080950112020c011802b00b2068ea888a5a81770c9c18a40238102025402c80830112008c78f82251bbe15a44f340598102025404180891dc21a2c05d80590042068c4c182248347416c05d8081012a02243458059004223b40d185fd0512086c68d808114724e0c02682211241086e82d805901761a0468d8f3d0102025434580211dc212d42fe82af0af2580431f826d134a582c281850505e24f54b028ee1096a288c4ea9393167d016634585fd0102025404180890056016420085788347002c32180e11fb50166246821b0102025404480bb055e3cf402c868b096a020431f8cf72c8a288c4ea8ae70cae3d5ca7f804d086a19f4a9581a2891b1a2c04080950112020c01585fd27061006496840084371a2c04080950112020c01580bb0bfa132410d84012705086e10d868b0102025404480830056394c16480bb09920b8c08984b50bfa0abc1448cf72c8a352c35884010cae196482494ff0af2002c404934b091a08849449119236a4a7c956863d0f8108860408b1717ee5b8c1d48a92843702ec34085fd043633dcb2286b126ea195c11081be880333dc040826d2db6285a10dc081012a022405d84c90d16020c015821b09f609b634584b50c7e33dc4d28d8c843702ec25a85fd0102025414480ef0af2377c10d82e12c8a4124005826d251244645ab91e084db2fdc0408b1706fa5b8c1d48ce8843702ec7708081012a0abc06f858f26de4f943b8894f063502ee08184c5096a17f40408095055e01d431f8cf71c4e126c32b80bb13aa535410d82db2ac610043c28a23065e1f9c136866d14ee068a336cf2b063509b6a6a80810ab215e4b00831b009a0204545421b8102025425a80bb13aa535467b86570922126c0818e270c7e135c82d81050d1617f415780830112333c10d804d1446299433e899f034615e45fc8bdd0aad068e92b921f21d607a40d140bb85c633dc32b84910936135c82d800b02061a2c2fe8081012a020c044828901de3e1413681cd0e76538c392892927060bd404d9101252602ec930426d89ae002c040809505120b8c7c280550d6233dc32b81031c4e591431f81050d163b8425a85fd0cda0bd455094ff101209b4197466d89ae002c040809505120b8c7c280550922126c081905b020a022417b866d06fa1a32336c68b1dc219b45fc8a388e4b208c0e6802a84db0dc43c8836904da25aa346c6b10bfa202467b86570922126c31f84d720b60414081868b1dc212d404080950af21cec508832f153655fc3c840bb83d202ea110c37d1011086e040821b0442248c3ec882887db194c02e83ec8bfb136c2fe40bb807220ac05d42838ca60a0a2fecb051bca036c26c800b0102025404180890d1600ac25a8de501b6136479e82510bfa1a3427a848c8bfb1a3424a85fd0f92222a346c5bb093d))) (q (ReplayFast.packedGroup 6 0x4762145d1c5051e473c026828b2102008c8ee85250a1e477c4e491d88517471414791cf0a360a2c8ed4291830a2a72147c28f145e4202147c023137e4772028c0510046099c04083d080f71904ad94051821642040288499239d0146019805101de0a3c03d882110b621ca145c52523be1d44145811f0c7644e442f850f127211ec8ec428b8516217c08f428ba62606444e29526823f18ec01982a504c50406080803921b9040608f9191020248543288291054648340268b610bcd0406151920d023e0dbc15080ef01020a2c8fe86430a36484408092010cb219ec2ff95110a4247ccba792130bc22ac2150c10105424802145c11f23220a2c15690848203047c8c8828b210a014414780330546483422291fd020201ec40f880d0692123a080c28b210a0a8c080920c888b0a2c24642a1823e4644145908500a20a3c151920d054247f431e85e2854319641b782a3241a190c28d8521054204e433d42a1a4220a8c90692130bc20a2c842811f23220144147803309420404413428b85420a2c8fe42ff864a010c6398c6718c50a2e08f919105160a8c906800b0926128486e845124090a8e08f91910516013424c89668543047c8c8828b2855047e08f9215054618dc15091fd0932483486e849305fe4812150c11f137e485208fc04d21ba00e408f9085054213a486e811f210a03e41508825088a132c9004445905e13948fe90dd023e4214150973f094211149068451091f124c902444589ca47f486e811f210a03e4026848f0889139686e811f210a0a84a8244cb80a65d1a08fc4cb023e50ac8fe44cb853e47ca246ca2f210911164c69204886b03e4570439d809a3ff2199c0670ad215d45af80908633330c5cb89a0834b016c1ce904d034a4c041088fb526ae32149f38319009a4dcc08d8abd18ed06961ce8fb5209a306c02d869913aa069404a86d904960ccc53d884f050a3f1a199c0950d32016c19992dd147e18d49d441a58d3227540d2439d81b20c6660d831900b2084c801804d073a10d422293472bcd111663d824f084510d602d8b6b27e2093c543439d80b63d5c56d4319892241347da8a7b063210d4642839c886b315c9ab8211195218fc1c6439d9e5a0e7426e40d981020362211c6992b251006047899c87cf014414785da87a30acc04a43c980723ccc2f4438d851202547964355a60240ca178c49b0c7e09a417882b300ca1914013864706aa010cb81809086ab1914323853086832cfc1b58355079a25b2178c027068213741c682f0873b41342a292fe871b060c04b952913fe0fc4a7c93e720990d060138319a6e63ed2178c0271f690a0e1418c10804f18fc134802709360164041808905120bc432386450c7e186430a86110eda0acc355849109ae136c99783191e2e0d0420994df0f9223d427e4341a7ea13f218cc081050e0754209831b27ea07645ea402780b2020c08181050c8e191431f86150c2618443b6842f0566009c1b5959d11923204a45834f07160e344b086ab0f22135c26d880913950bc6322864717750b5e0408169012905760ae8048850732e469742698576060a0f9c203084630420e2c57111cd070e139827507a218ba0d1c2af2959067613394ac829f022c370414d812a060a06cc095021502ee2b082390a76067202cc08101290156a26922e804702ec040809500b2544404486790046002c26b80e101063cf468d80d914b6015206cc00b27f21d8c2b4851b1bbe5c7c1b7825b0c9902ee04080950112016433c80230016135c070808304b23cf468d80550ad2146c6ef864d1e3e5c7a02ac0551bbe1304326870b143101560bf963713120892011c023020a020404a80590cf254442fe808300aa070c5228169093612446708a4b02d210440a681711051015601184c50102025402c86792a2219dc1578669029e015405d81f329a2247452d859b0ab204140818081012a016433c86770bfa020c04484910f0e03645ae8a4b02d205c40e2897682e30bd462a40d98ffa279435285ae8177020404a9511010602244e3849b09221e1c5f380bb0d6201345c340bb820a13140408bf51f1a0f645258c7c80ab09a402a80592a22584c0a78023098a020404a82af0cd2135c82d80bb0a863d5c49d86b52c72156406c40bb804619a40408095055e17f402c9511029e135c82d8491011202ec0d1855914b60a0c0b840bb804619a402a814f04d2135c26280bb07360b5c20094d085af008c26b905b092209a40a78081012a016404485590aba3604141c0d919ad09a60118081012a016433c8677055e0224ba7838109222cf41a9820883e7020435a86b90d6e3d5c26b8b9283471314b1c86b50d723d5c6a3414f8102025402c82af029e0e04ba781a30eca2d441a988e08347020404a82af2c02377c02c83810046022424880d91679053e02a808100b254442fe8ab081b3020404a80590cf219dc15782090d321cb4386871714321f4452889d51eae0bd455083d501b20daa04ec08f12820c6202ac02309ae020404a82af00b2013414480ef20b602740a7867705123e1402a8836829f053c7c291c2829f068c301863d21c2465491380a105050276026809d01de020404a8289029d068eaf190e1217e438c02086531645053e0d181f32bc6053a0f9c63b0c7a48c20d1d44d2385053ea2690e081b304140818081012a) (q (ReplayFast.packedGroup 6 0x37c00b831304e2057c17a897f06820d641b5415f813e037c1898131024a005c62a8b030c8e0944a66815f04250946040809504e2020c04493e504a20d0420985171d75094612c96eb093e0b54b97892909ea5482109c131013e020404a80df01060224212801704b211a435e84bf27ee089405993e502fe20240df8371297e0daa098c09f0102005c34c82590262020404a80df0d62016c189827104ce008c5b7839882631aac09841db8102027404a41a7884a1a6412c8275183a5cfc4d7857909de021a0afc54708d105063c284250d9213f442b835d135d027604f82cb05ea109400b825906e60dac093892905760ac4afa863f04ea09c404e81da813f1a6404f82dd034e511400c8c1b13aa050421182bb11a9050604083d1050e0de4b11409f85ea2f6417a80170102057c04a82130282027c3418a310eca0a341e6836a813f05040af80d90932020404a938905ea049400b809f2b5e005c09281a705ea057c06c84990282027c128808129fe4e7a128c081012a400c36b83d3071a036426294ff05c615645218373069e04dc9e0825105ce0fac18f42e799622d9c64a8caf0fd60e1a128c081012a009204fd683010253fc4ad82e301020e3452194ff013e0c7c0f484ca828302040d3815f0d320b8404a93890426117c12882bd002e049417a80d9098a0504167c38d074d050631f8683146605042578b3e82bf0b3c17a80170d3209641b5815f06ae074415d863f11c2071a0afc2f50d3209641708a990032057c9c482bb056218fc6478cd482bf0dac040802307a2057c1c58cd4859f0bd400b810b06d60dcc0e8851b2afa127a0e8c259059e0b9a0d3c6b1034d071eb8c82ba838300a40268c10834f005c2e294450a6e588a098c7df133615e2092c699034e049417a8a4d0262126c2e4413182c2255a092c1a704861a6409285c729c1049606f84250486020412c8fe90596025449481250261069e34c81c703820bd42e385bd2889015eb9f83d0802f015c0878081012a0224041846b0c8a315434c83a1002e099c03f86e7041209e412c827515420744373851d154e0da401081a683a31f543e487d30d32154c0e885230b6613c20e8c6e704b2154450a8511059e07422a8c5510a51154e24e84930a4a14342c984f186e20da200bc6450d32015c011810f01020964133807f002e127424984990a3214942868c6f0286201c12e969f040e178447940178c8a1a6423584f10412020402b809504b209d45508223021e53fc62a80830112005c38f88090b76136c24f45518bae0da2278c6eb021e5afa235c6450d32096423587110c5d11ae3d687a704460e8602b839d8102008c1e8405780ae1c7c1c9c68300df4fec67b40578c8a01bc62a87190b82020442187ad0f4e558c322869904b216e449280570af20ada037c0810576043ca7f810b098a096403786b1004a1c7c1c6843307410e064c4861e85831a4c3654207831a17fa0e7c0df12c9063604080950046409c04080950046081c0c684c51a36073c4f18556839f1cd40e7425b8aa61544330846a840f096c04080950106131468d818d00460e0410385690581081e2628d1b031a037c35e820687031314040809504b6020c68d818d00460e0406f86bd07261554b9e86ed13610e4e04096db0a0614142779604870313bc27883810a061414b024381898a346c160c19b0565096e23384c51a36063439e8081012a0e4c12d8f4f0dea26c413c9600831b020458b84c5031a0e74b7182c107522fdc1c08d1b095d0e062ff818d073a0b040408b172dc60ea45fb8381098a025468d8279075511061448094873b53fc20185fe860b5754309418d873a06342ff8893098a0c121cec081162e0e74b718237088205b40118075009a536c30c88ad107e17f40cf4619adc657ac3588c068c27237470445ff809a536a1cec37d049e008c040839c8bfb179c9c1439da6ae15e49c1839d24b1179e2ac89088bc72f2c56184cd179917860148c468bb7371c2668dc88b6f18dc31e928c8b5f0dcc2c7c159297516360228895012114ee36284bb0cb2199430f84bf0a760acc826453b8d8a21bc108861f097e14ec644801e8a771b1429d84ba8573278415c453b8cca19641594321965a355c1908cbe89fb52b433294cc89f70dbc75d957689ef25540ed42a1a84a4c4415044e98216308a272d6010e124c92267c7c30ead132e1718054891f133c261448d8eca19dc3dc831088f710bc7e0843083373a5c0cd444d95522b72222c0230561057e0118a8f02be0f421f0c64518b10c4631f8c1b062219ea039c3730046023c9ca8b3f00e60b3c50a434988d25332185c4bb061612f2188c7650ebe28ea15bc2b703050ab629385852d7d0a9618883e08547171458142a180720bb4ac1428f83ba0dba145c80514090a0ea459349290907ce0268a6503e50976555854e8267084410f81b081ab0e3432d8a8880f35444a7f937329aa539c1f8828280a34714145913901aa4774011908103220a94028918d0cb60a3c8e78643007a03bc33d8741009a0974430885f104a225c03c83af00a60dd454e91d481ab0a2c89c91c50f76217c49c886110720a9c334803d051e473c028918d01020a848ef874f089a03548e086db23b2140409991db0eda065415182bb16e10a8e12b8065008a00ac24c88f68543146428691db1652) (ReplayFast.packedGroup 6 0x72e35384bc83871f7c54f4077907620c409e800d00ee02f20d7c04d1a2d069e6698312834b0e0c648419f88420f5a06dc7c901b501ce213807283370114a2c41998e72144a0c7c5670bf506360e583ce83031464568415f803232020a1c023031d0506a728ca68263109460e412d85ea1c1a084c25905dd03763f684ac80d7196403540db8faa042205bc4c5028500963428025009a0494b104025809a58842068073009a5884012840f1b9900960398c390d0a296ca31812d0b36168c2d0967d1b8a579401293eb01ba036c04487c9125213d405b412d80e630e40269621025a04c40838559151a15c4b3e4131809a1a14b1080731b921fac0408bb9187208b46a386b914b6518c6e581312cfa1364af280251b82031c06d80890baa286c3e583f90302367caed8d74825b0134342962100e637243f58081177230e40968dcb0262201cb3e413187b624641fc89472bee367a096c0730d0a30e46a3804d2c4227d4b3e812d1b921fac1ec83f91b3e1de43d089631212247c01196511eb504b60408bb9187208b46e486b90df21db433480230216131448e410787f2367a06ac571137501ce342804d2c4204b405380730ab2201a053c40d024901ce096868528c6029c557808101aa01ccb2583a9046e296c0838953115a20fc04095e5100e009450d80db0ace01d404487cb030209bc0cf412d8d0a029c557808101aa01ccb2583a9009a5884b3e812d0ac258f4b3b4125802e0bda053c04d0d625882039c685014e01cc2e0950080e7177c0538685009a58842078072814f1c7c0538685009a5884092812d881a01ca092c0a7024a1a14b3e8aaf0fde020406a823702620c9c61085a3025a0c149a793ef115615642ae84c5128e354468d94bd0e6221146a9412d8d0a029cb3e8aaf02620c9c61085a3009a588409287ef010203541cd8d3500e60fe40968d40826301343429621014e0494b3e8aaf0fde020406a8a5b28c631342d181312b9a01cc1fc8dad025b06ec09641318b464d3c9f785590aba13146fd9421021605fc0c6802301060664112412d886e0d0c1b782e9026e346c2628674824b1a14026962107b201ce03982f6820f2f0c55740a78d0a029c011802480ff099c03f829d0b122c9a06acb91064e2f32053c8030d0a296c026962128c60aec0418089056627cc38688030102005caf286a9136216b49f584db099208644be822305ee14243c883671035027e126948e813b15cc4b84027845a08bc1188ac0802f005c04e8806802f01cc0138c5529aa027c039802718aa029c04e801700461db4ab180810d32096406a93830fbe28da06ac31d00461db40b780b30f621eac34c8a4d2ac6020412c83c313822bf44518207151e2ebc92540a7813e020404a8073004e31542e2809f002e01cc0138c55014e02240418cab022a041c1038699174e4e34a36809d00461db40408d1b01aa0b6c5a486bd156649b206ac027014e346c12c8699002e0274039809f004631540418cab191e51b43b6808101de049416e809b056601340cd855f01a904963c280890d3209640e18f56820f1a645d3825915fa089479e89cf02824e3a053c09f00b2020c044849b00e6009c62a801719561a6424c809d014e0b6c785827104ea0ab41a040a780b20454011935d0eda0edc1594027813e020404a809d002e027c35580730c22191c0138699014e29340928ba7025a02cc041828900461db404082b3021a090c20982d5050e4d0c9c1846d020d04b612c94f912520f0445341258d322e9cab18259049e062c02c808911da04b4091852c820f081c49040a7a9fe01cc04e80270d322e9c9c68073013a1aac04f80170a0e184430a8647004e0e74011808100ca0dcc1b58043024e10fca6480b30512127c53e8c810a16081ca458c190615027e04f80a681ab19f40d740a780e6035462a946d2c46096434c8073013a060c5d38107041e323c121820d01aa3154a3688432ac6005c04080a7183a09d41048cdd271e042c57e849b2e7e2d2408a8ab30636487a06ac69900e62e9cab1808104b20f64102809f18aa210c42b8a010786266c08584c527060c6c3d4409f80e61a64355812480e7005c0408699057a096417a86b10d5e027c08590032712131424d952b00e62f3c647968314660b3a039c2f5013e042ca7f849b09324e24358809d002e020412c836b0262057c1648357136203549e081a50eda1ebc03941a592b64cf4325415f86d655dc2934131813e042c17a801706d6126c24c86af013a1a6415d82b10cb61614293409f8d5e1ac417a809d002e02040118095011204c426b83d10eda53fc80f8809013e0bd4040809504f21c241b5413181020254357869904b2346c647808100460bd400b83d101020254a10809f80ca09641b9836b03a2049c5ca8cd4813b02749b1809e813b0274358815f013a04c404f80df0102016c189934727121aac26b81a70295057e098810a813b04c404f93510d3204c404e812593aa0aec0d2409d898a027c092801701020af417a82c9013a076c59f861d02bd076e04e8131013e5b2416484c5024a020415e894f04fa057e51882ce8263076c04f8081012a008c09880df0d32057ca458105010602242128125002e09645818341149a2a3c0ea841305aa3aec496839682bf0204011809f02be0c241e8415f810202540418089013e))))) (q (q (q (ReplayFast.packedGroup 6 0x65476685031d8e5d6447788f111a222ec7bb8474832b0bec75885d30b9e22cc45d89010aca065475442fb89321d6a0efc69503bd0b7e2ea85d316250a4e24988b90eb1092646288d1092222e47e441e785260bec27e82df04923ac40f38ef11172234c478850511d23f5217dc2df09fa18e4271824903ce13f47498e91116a23ac47485051d8d092616f8293049213f417d82f10782114c31c84e31da2141c748445385f60bc42e885cf1d623f8445c88d711a6218c48785a50f2618ec22984a91fcd114e62a86b31e962c5417682890bd10f0627e829305be126c17dc4ab0eb50b7e0f3829305f613f475e8fc91df63d9445a88eb11d24034282845283cf0a4c17d824909fa17442e7851303ce147c27e824905f60a4c231863303ce138c295851283cf144c2ea85d10b9e3ac475e849b26423b4445a88bb02222304487847d08ee11d42d38e9f01361a1c0f382df1d5a0ecc1e08ff71d45118e28984631d623af476b863f09364c847688507916a22ec460890f08fa141c74f879318a9118e2e885cf08c6147e7e4849b2642406428f88ba88c7118c295c5d10b9e126c45c89311fc1147e0f288fe8a271d6c3ac84ab8f7a118e31c84e285270bec27e849905261d6a17dc24909fa12443ad82fb09261ef217dc2fb0f4612ac7b242fb8d2e27543c982fb092a1df217dc5d10b9e5b747b2424989fa092424c875b09260a4e3ac85d10b9e127445c877d11a623c448788e90b4e1bec0f2850f0fad092612487bd0ece0bec3d1863f2d9a0a241498a330ef50bee12487bd0ece0aacb664249849213f417d8f8905c612447e488b90a26235a17dc24905c60bec27e44538ba6173c31c803b08a622d445d88c1120222e47c990150ea2158a17dc6390076124422988b5118222e47c9803b0c72114c28988be84930b8c758851f04921a5c34c8b151d7a3a7c144847d0a8e235a124c51f1d620b8c12487af05123e12124c51f0c7e0bec7588eb70a56118c2b8824888c718fc17185d50ba61a0c33d82890c92196c74c805d08c6232c2a3c863108114ae31f8ea90ba6173c2958df90c7e17442e7856b0ad2151c5f2867b1c62196c1d18d928a8f18fc3ef84ed0aae085c632452b8ba2174c2e78e011bf21f7ca71451f85c63ac47548ed705563e1217dc25904ae0c5474f82fb1d31144e431851287df10a41f745138c760a7c2f445078ba2173c2d244fd8dc612647f684911dba408431e84e289ef17542e9975089eb013477a44f18d420c22277c9e528c1014605080a300a11006206840089d301b413b80ae89bf3e148434265807a4c5413241fb82a64dfc120840d03f51366390871112c9132e06f827129163d5c18680232be913261088354895b17045d084a38d6257ba1aac05b06a9084e36c809083b7084c0ed448d84261c02188c213062111ae10984f687c3084c1f0445f84261232056c21301591146109845e84bb084c12e444b8426165214ac21305290dc61098370836b084c0da443984262a1a057c213015d10de1098aca8697084c1a540db8426036a219c213106d04ae109812a842b084c10a44138426215a204c213151d0f8e10984de8773084c2e64031842600c21bcc213144d0d36109852a866b084c511432f84261c3a052c21301490c6610984388613084c1a642d984260cba14ec21305390afe1098e4a851b084c146426b842609aa0fac21303e908a61098228844f084c11341df8426077a0dfc213037d062e109818a83db211427696e0837b084c184844a816f32fc05b81ed15c206f4651804d057d06f60de82d903da2b8411e8bff016e330c3f28319156e54542f7933d1976166cb684319997e0b6448c894720022ddc1f184050b3616741dc8cba837b07b45ff8ae1016e32fc66182d90fca06f452f83351eb624644a382bf2bee328a15fcc77281e4fca0f6c0b7198232fc66182d90fca173c040933d16d207b40de85dd1236245c41f895103aa321c35c831907e20de464b8bc511221ca444182bf08250c666618ca316361d0caa041ed816e013463b840929fd02de66182d9195a0cdc040933d086658f40de80b7029607b401240b7995a27e405b8318884b013466f8aef0652344a211cc9f2d2d10864ba93f0883f2334583441d974a32b2209c22d2c490f3e008802102f90e1600883ce82cf0e14a7e816687d70ea471643d78ede19e449e43d584e2520c1658996879f00842ad43c3842606cc04585cc813b093404e40c787121ad40639744855b103c38c837282fb31c44d6414fa0be09c43ed82b1062605f40a742998b460a6205dc5610bba246c4a886b9123e245c2d185cf0fe20e8c448872902d60264b06954111060ab405d86510cd61dd442a43b788fe130a190c28906420cec58043a1842618fc3b0875d0cee10e438a89fc873b1ecc28a84950a12147c24d85bb0e3e0e1c3208683051212d467b93490d66195c32c865b0a9e12eca9e892127063f8c0d38684861753344e7830a872f023c31782e10f120f521c3c02302150e0e26284e886bb1284228431f80b657bc18ed3f100490a8625182a0860b1c7c54a42ef810a06b2173d5370d76257409b80c485a3260cb1842cf8ad21e2a156c41d125509f61398c4284df0b2416896ec84a321345204027804e2b4c4244223810a022c0154213884a107c01241db851a1dba0e8c0230121) (q (ReplayFast.packedGroup 6 0x1494023850f0cf600ac3a0809b02be013484796d321e200ccab6415f824618ec12f885f12721c0caa486d50db647c41c5836102bd0426274865b1e6e085c10782af02f206d410f805b02124c021aac36f1dc212340aa8ebb06a9141e02d930089d3196c79b8217041e0abc0bc81b5043e095c274864112ca188c27ec5b10cf513a632d8f3709ee095c10b820f055e05e427481b489ef196c67b44d19dc25812124c64100da196c33d95550a9a4c6c26841bd8cb6190433d821f0c8206f43858249260113c606783be806f16ac01b44e98aea28641e7897089c74dd414644d5ac0e3392268ce97037a2a72121c24313a10fa61f48acc89730ac423ac325008a319c23a437b87760dea0bfc21112c901ae25d886f00d605fc35344af8c865a3ca00867a89571e3418444a993d61a0a242c2890295120ea4082b08903013429c41d180160ed40e8447d90ca044473694c48387146c192864300160f042408ad70386377c17f44758c86002c3538fda877f06ec0f688a1077d119662b8094880b0e1c57742ed814218f41768582864703fc596414b809a31dc23e848308ea11f40a58081049e0254217818329aa156423284850646013420283f1169912160408095030615640a5824f085e535423a804d18f231fc20283f115b23042241c33b17c111f60268d1288eb4dcc0a5446583aa052a231c4630512315c04a8a8888c70a2462b809508c64e5479644638512315c04a818326ae084469f846326023cb4b9c8309003252fa231d4eb100a095c3ed865f0d8616c44ea8768876f196414683b726e91176a6f95f087775a9c1d48be886f72ed46d342c18cf21d8c2cc426f81020c943ff8659173506c600b93f081870204192817b26b64e040d8806713fe26a205fc4f111c1015e04084d700ad01fe26b805500460ac4061904703aa02fc011938900aa0ac434184af0186037c18682bd09b605bc262805b04de04941ec8081148a0ac43e686b50fb62a243b5855900fe20442f889171136121480d897302ba2d8c10583bb06f62ff20aecb650736324a03fca45180a28d46688caf1ed6329202ac05b0046095c0ae8a6909b6400c13887cd29be020403f8a45017e05bc24c84c50caa1ad43ed866905c618fcb22849b09221dac41981d90ab20154ae694d11561057626b8655058101fe011849909b61954121904709ae3fa4b20821902ae057403f40bf8d26008c3ea87cd04ca5a44b3586550b6101460778051017d079e45881e688a71da436b873314c110f69c1896f2c3a2aca20dc06109851046260821f0aa9070e02185d90386019c4d443c1802200640568090877b014c60a434b96fa3454676962f1a210bee1a5836e80d301a427442df8806009215bc27300490a4e7c29292839302040e442658c820a3433f424985f20c544ba4247823209920c7c723031d0036006930c848b003436f420b801a550207ac00d01e907f6006948883db003410541e7801a24da0efc00d1269075e006892683930f4415b419d887e2532031c0632975065635286590895063e0b0841106e504f62ac8b4114c90436085810d01c2081a05ecae915761d042ef8af3017a13143948abb0746158411c841b00b6177ca758af9027a1f2457a811b0d9e2eac06e8af0827b2aec2b09355048a2bd460886d10b46241a05ec5df15ea40cc08d819d0131021e02686ee80ef19644ac84b88097120c54e403f864a163a01dc9830c8233dc0ef862e801b01dc01f803b1172230445a8887001900ee01d804b001a00fc2e885cf20323bec0f285a7121e22ec459403b893600ea025c087009601dc01d81e70ba6173c29185110a3a16442c987d30f92083410b884519c6135c59b8e29067a5612043ce89009700ec26a81e70a46147404380370095021e2ea85d103ce148c28e8c5f1ba200ec26d8b33067a387201bc18f0f9600da025c03b0baa174c0254077892200ee01f81e700761f5c1b383bd1db2003201dc1e700ee1bec284803f001a00ec2e885cf0efa07942d3890f17d501de01f975911de234448685d10b9e22e43ac84952eba1df201bc7c903d9003600685d50ba6173c01b8df9009713546f54037832a012c778803f00ee021c01b8fe0810f126c006407789a2079c2ea85d10b9e01dc0438e011bde29e476d81c908ca269a043c00d032a02f203bc00d032a17542e88087048e07f40e48076810f065474d81e70baa17442e78e011bde29e476d81c90c8a122c30d81990a06021a05ec24703fa07242ea85d100ef13546f6404b893200360ca803f0f7a1f5c006849d0efa00de0f285d50ba2173c6228c4b1bfa3122006c4d103ae00fc3eb803703ce080c1b18773022e0a4c24988d70eb220ec418843d014604f400680bd00ee062402580ef2b7a1e920cac1e7032a14943de4195893600fc01c824903ce06542928fe105f60b8c0f385d10b9e028c45c88d7106214fc05f8fad021e3d2c3008877004a0ca49b98e08849317542e7804d1a221354685419583ce06542928fc2832b09240ca87bc849306541e082490baa174c16f84f708ba3c94734804b055e010c04943c1832a3f9c1248da885f712447e441958a4a079a01fc1e7007e3a4c0ca85251d61065601f8e9303ce17440ca803f1d2614440f341959d8e3a4445a88eb1d4e0d94751403f8eb6079c2ea85d105f63ac401f84911d7a) (ReplayFast.packedGroup 6 0x75e19284c1009e1f6c3e687d50d821b140eb83d704c907763b681d7864a286443784c10782019ca0d8ddf13524e0404841d183620a1a0e7d6312091072ea4083d080f726e4832807b039614640168499093a124c62d81c50aea0ccc0e896310976064a03dc5591372419401685e70046002c192849900f5072e01e8a6a83870fc41fd4055a70615e402a41c183ae245a0dec195080d06d60269427170d065602d81b0830f0aa452f8292809f12f446f84c0805300a402784930932191c02283b5097e1aa4047853b024a0bdc4d880910b0e20d478f8397039504be097899310de11b4b1b89888053013c24e8499008a023c00581950052064c7a488070bf217dc0c3809503362de4633820d0f961f34032866702fa2bfa014c1950016013c171849d0926126493890f924ca2b1c31b8039079206d4014860d0a4a1d34aa89272836b43e493785e90792216401488c10a1e391c93541958a3614641b9404f893a1264323804f0a32146c0ca817903263d742568c55036a163403283c4836b32ac0d88024832b013c28c849d0c8e32ac249849915fa12ec0cd856b0a7620d20c3c8070b19013e047804f030d064e103953c809f124c24c8647008a19c4005804f095e0e8456b4187893a126432381871eba57fc40385f918aa13220c3c49d09261264323808f030e1494287874b19561db40c9819517ee0bfc43789df03350656936804d198a54a453241938926126404080d91a36187c041825b040e4e0c9364187811e05e424080d91a36043410380830422086c1c0417b808a066c5bc8a8282f3080c0e041698c9e11ca088c08f02d254aa004c11110ca0ddc14d92fd001207e20afc067083505163e7815b0289030e0bd80c30aa904be4ef8132825b18ec3a8954f023d048e32180470046002c0e1832515ae013a084c74f2c2903ee32c854881b75a5c2118192815b02e426040a1815a056204dcb2f1c1e0cf46e54035806a126402a814b051223f202ac2e30ee200d424c8a9305122b9451988b6806b43ac02a925924961b4407f803501b22b945714035a496015492c86d1009a00d4845809b1a36201c1038a6d1a26492c01a908b0ee2201c1038025039e58dc1a4409ba496015492c86d1064643aa02ac0352116008c1928055245a002c022807b892601b6027853b095e1b04588406bae0a54f202ac03521161dc46d9804d08922202027c06b095d00d6875807514de0a0402791c9006a492c24c8b57245900d603a803524b2015451882b1009e472414090eb05da48b4036923909265cfc1ae924280db013c8e490eb05da48b403a8a6f05420dfa02ad0eb009e4724050807505020134017803524b2196432d91ad233e3f7c304404f806a496403a8393009e005c17a803524b234fc02a8677066d015634c825900aa18ec2d8925a80ab01d401a9259009e0bd4537804d21d600bc27a886110be20bc49c877104121b543a0921f0866496c37f879b131a495c24a9242809f01d4537803524b2013402784990809013e01a925900ea060c02d966b14de0a2402690eb0ee248b431e969d2bc648e40ca8c55239100d68758035249603ec03a8382806b1264334807504d219a403a841505c62a4a003c04f000e01b432d803501360a1201ac04f006a001c10f820f00aa01ec138836f0256134203dc04f0259015602780070cb6015403d86790212013c01a800700da087c138896506de14d4337407b806a083c33c8109009e001c036821f0cb60154138896506de1bd40ee82cf02f2115c0974055841e085c091404f8c82083c32d84e90cb6013c320867e809f00d4320821f12ca188c32d825709f900d6003810900da015401a809b051d00d603d803500aa013c003821f1432085c107818506f24c044ec87fd26ae01b432d837309f6291c4638e9b12b2125c25f407b841e013c01a80551432001c10f821701360de498084fb0a59013e01a8055000e0424036821f0cb619ec3218771009a016c1b9855f06de0614296804f2aed015638f86412e2d00d60a5865b00f6001c04d865b006a036c770807b000e01b410f820f06de0dcc095835f06aa015402740db8cb601ec003821f041e095c3b2805b0956026c17d40358cb6152401a830b203e057c003821f041e0dbc75d838b0256036c1af83091dc1057e32d807a825b001c10782170cb6048e14e809b87160dba01ac65b000e083c10b8035053a0e2c03d836e806b087c2834007800e196c5184007809a0abc144809b0a36137c04d82890cb601ec2a4851b02be013431d8123182a001c02990e3006a489a091c09b0a3603e44db90e08137083c32d812d01361dc492d867b26ae06f4012409b825a026c1578123021201b410f820f042e196c1248291036a061c299804d051258b467b878b135e1ba484796d321e2118491e4249851209240afd42b246104b604d804d051204240368a93025a0614aaa8290825b01b40918109030e085c10782af036a026c1de828902be1be4026865b025a153428986db144a1d0467b4513a85648aa096c2af043e196cb168cf7135e04b43c586f506d50ef637c804d055e0a24084821f041e085c32d8179077a0a440da8cf714324c021ded08b14de0ef491c44e98cf64d5c0124291871609c4012958f26e625ba0bcc2912901057ea1590e0813701341578289024601b432d82570c86))) (q (ReplayFast.packedGroup 6 0x58e67b81b729fe10bc663803b04221fd421241398162125424d840317a604e2097c80504dd02c624d84950a16148c05886a90d5e04bc09cc1b713d63f8c201837d012a331c23d828901d904be085832501e20b8c0db8fe30806331c23d953d27061bc2078c80501e102c605885230b8a142c24d81b7092a04bca888805143229444ec876d0ed60a2c31581db2e3619e4396846302720824481826c825f54ec60d862702c6005ca6f810b1e7a346c9f2824f01b204bc3e5822703922d54ae14163836e18ac01d861718de0f4415d40b18a461714285849b036e12540408c570496306c9aa87cb0f9a51a467b971b007754f40268c9b1a29009e176803b0cee196c0e980b1070e12e416c82ed0076306c0e983870cee0e740e580b10cb6196432b86550c3a186c320866902c6156428e850305de01d45bc8c67015e009c1c88363050502be6db84030af231742174027804e06940b88879015d0696013836906be4bdc057416385da00ec058865b14aa0bb401d839d03a6196432b86550c3619040b1825d09da10443f1416385da00ec33b82d9073a074c24f8c1b0162196c320828902c60bbc633881704060c0407641638cb219541b3836502c60544631817d043a0bda076d3832a7a2482058c2ed007619dc0e9815b0162124c28c84af001606ca058c2ed00760b6460d8fe30cee0e740e98f4910120a3430d8641034a056c040865b0cb2195c32a861d0df2127c177808b010a02c40d3817107f221e427182030b02121c076834d0a51069e042808b093e056c8d08fe31e9220240408189051219a41b482f706e20f3435185d7040e069c5f785591866287c0ff8c35047a133ca6841d385b20bb401d8c1b05be049424d86770922126432d86550c361904b9481d304ca0a6c294801104260a4c9b9802485370b64176803b1836190433b972905be049430d8499093612440e9826516f2196432a851106d20a0cabb85e525ee28e4107842f00490a0e14d83032b5909960ad81a504ca0da42f2852883a70b64176803b18360b7c17b86410cee5ca4248849b0cae195428e850306d2074c2b99529011602144048a4906e1074e60d836905ee19dcb9481250922196432b86550c3a2de463382fb0be60a341b881d3154e0a0c1af42fb8af2521c05c42df85b20bb401d8c1b0c3a19040b882ef055e21e416f403b807633da177c2ed0c820ac4b94865b00771c3401d42ed864a008cb3542e19bbe120a16cc3e10d621ed404783a0859f204c51442c186ee11f4979422d8fd208b41ed85610c1d07ee040832503f6054c2068241010a04cc9d983c285531cb437b42a7966238345e88e11099a0cec66182a9054d06be1be81ae855313e404b42a79c1a2c2c6c542a58d6e1fdc46d42a1809a344c81994eb29ce0fc49b98cb718222d34b23945315d50a761b9898f06d10a6ea428b8329050a4e048815f09b90a460268d07051f0c9c26a42139eae084a0d0d2df013904761538033023a0f9c0d0885907463d82142c30d0e0a0c3a140c65919ed09f670783a91b9109ee29384931f7d09be4cd876e814327ac7f194ff014109a656f8dc6836b00cc5eb41a9835206d2132c56b04dd003e007827a821b1314086417782ee0bba12dc00f04f909262a1842083b71cbc0ed4229809a15fa10dc03309e9085611b83ea835306541b640378ace00da0a1c713062d018e21382a480c30184021821702a2018c17a84032b2e09f401240af9732181c32e8b0d0fd24c2a031c50500c20d841b383250352085c031959700ca0f4431f83110ebe19dc3d582150dee0b42031c0610352565c032833507a10186114806100b6086a030c51d0086565c032821703520f4431f81430a2e2de4031822905c61a64192851b06d6018469f876511c219dc1ab86ad05c252b4144816126c204e45f940618c7e085c03086990352389c33d82e1015e195c1e682d90bea20b42bc422985ee39c42828325008606a410b83d12b2e319c31f81430622145c28e811506d6117cadd93d10fe615e210dc1a92b2e2de436c9344842f052c04a808118a5081e19284c52a7a11fc1018455093d080e23f81cd09e631d422b849e83af075c9b841dd90b2032c064880a83af100c0a541cf8e1a1c744b241cb881a53ca0aecb451f8d04be0858f3d1051005663483a916b10046007801500222852074c2bd074d03861cf815d194102862268b6d0d1d025e7088b310652356a049c01f05760ac432d828680f70654012404f856213dc15d4041809a2bda016c219045204ca00ec041007243fa001c07b003a21d4292801d10ea128403d850f0a4200cc01c907120da41bc36d8003092641a2001c005000615f427592f108ed007600e84d7064a007403d802d009e02445bc809500ce018404985170922130c97f86c10d8a51442d889892c621414247836106ae56b422f4093864a279c248815e809f056c03d401d80f600740d48505009e0c94acb809716f2019c0308065076a533426086c507a219e4160805b06c20bdc1e583f6809f01ec00e85690352008c0e5807b003a147401181ce803b01ec01680a100460384049801d00ce013a049c02d00f602840118093204e00b403d80a1002e01ec01680a100461db428880e1009e02049f38c1907a1028619280a101d2277c04840a1864a075c033809103ba10dc050871b025d) (q (ReplayFast.packedGroup 6 0x1567058bdf13da01544bd8d8481070df403ac0590046409c26b84db002e022408284c500ea020402681951a2600945be8d1519be344468594d5085e537c0d784a529ea0f643e587c919da245c44d88d928ce11c404181410f1e33e41a184090372545a048d4e71821020e00b8059020604144c5819f1051012e39180170c8a035c02c8023204e020c0448103020a02041598091024a0df41fc8363009602843898249050e52cc331849b09b6135c2488809037e293c05289a3039a538c1f140a180b2035c0488023056609e48138c288123008c02c82b3002e1914813808301120a24081808101de32a424d97091836136c248805711ea0a1c0508e4512de15e4026809081af544402c8103004a073c0ca409194ce0242061cd3f2a52035a05ec127087e1144621401986e634fc34193712a5234fca7f80190f3213e41398ee100220d0200cc04d06e6006405e9683018502f60209394803312d416e80190d0652ec15840419a26591c02080bd099a0ca45ba8b0b19b1030e25a82da811b009c04640b9a12606448ae40b78aee0bac669896481631c6439082d903ee0f440e340ada916520c22c82cd11c10296b9f82870e764dd2050c08301120b5c0818111048607d44144095a0d607a484d4091a59e47a489340458c865c52021c7810efe238436b403b82a609040bb89cd01160b12018d4c719fa34bca298d26805b53ac016809501da33dc813810d014a03c4021803b130e2c0cab386b318aa1a5c9f38afd02be00c4108824b016e52ec4f08835050e139421681f2806300b408680950076010c07895670d661a5c0af8afd18aa4f9c58180ed19ee409c0528987085e4d543e5803118ce52ec4f08091008a127c0508219043e12dc2458555102d028635986972ace2bf462a8b03016e012c1b1853080634d543e5802d021a025401d804301e2559c359869702be2bf462a93e7160603b467b9027130e022c01880b7106a2fe40ad9330806304cc072819d2d7500b604a803b130e02840c1814d0102092c192852f13fe4d543e587cd018600c401680ac814302846444031906a4df401840a1880610c43e6824b0422083c04a803b171e0c9435486af146204bc4c380ad01423f1c1898bcf197e330499e844d15720e8c01a40a1aaea4b94a408acf26350256308861b0c3a188405880951312306c0508d3f100a4d5c09783f304220eda050c0b1012a306ca4f8683171e188430e8611130e100c2178431041e08443e5819900aa02dc33284691f8e0e5405040b7931202e432640b18086306a04ac98702963f8c0a580b101b254f44f580950d063cb4341933d016e4b12058c14b06fa137201dc9870076046c058814b05c6400409a84dd08ba28c40409511002e23ec1278059040a400c9c487cb087256545598186826b046c01d898705c61aa435780d92a7a28c4192812f13623f8c04a813519361ba43728ceb071a4e0c5ad411b8076261c24984990c8e127406c832502961aa480089b12a7a28c40978fe3012a046c64d81359e5a330208dc6e90a4a1b943148ceb01b64e0c516403b809a03c4021803b0d2e1aca01dc0ed19ee409c08688bd014a010c4c3803b026a126402285250a1a04e408d8179021e0d8c0a189330f9e0a8209cd4ff049e0d8c3f0413581da33dc08680a5204e03c402189872e12064c09c808129fe022404183d911ea04d209cc10d014a261c26e849e814b1274052403b808604e44c380ed09ba00ea09cd02701e203b4021810d130e0204a7f94d50112020cab38c1b0d660f6434b8afd032604e424c849d19361e1c0268d2f1a4e3484aac8b888273306cab386b30d2e2bf44c3819329fe0f640528787009a020409acd111a2e2df4aac8d0e81e303b4021810d0512261c30886470c8a0bc431f86ab014a0acc0788081002e537c47d87cb14da5cfc0c9843d124103c64c3803b009a344c29c8c9b008234bc69384bf27ee52a43f584711a420fd43bb858b182103b607686450cf21db2076d3570422083ca888325100a315c69f8043021a261c078861b0c461a5c3498319135e506c2618193009a04f415040438d521abc0219511064a03c2021c4030d5e04341448987011e53fc21784312a52083c10887cd00863b8467b8281142e02e4326847501d9010e21887c90f9610bc106952929fe4004358810d130e010c2498499093a066c0bd85970c2e54f40ec92c2808753fca94810d085e084410789870086023c357828907a20194a5d829d06b61994b9e864d01d9010e08684310f9a10bc108952929fe023c4c38491052602e402189e10cca0a72086d62d038e201402793550422537cb16966b01e2186c31186a9135e1092078c12f004e03c2058c49b014a042c05881b7092a060c4f581b30d06043406d953d02ba2ffa086cc511585029609c85c5093606dc24a80a518ae5444402846526aa083c1088289064a306c581810d10de54f445e804d027a2d6a086c983200d029609c85c50162126c24a94e7036e306c5818cf702c60fc409a80a5007612fc21240a5836e109c0778081002e537c79e8d1b11ee093c15f80d90f960294559810d044e0a24044897923c24a7c1f68398826b306c581816319ee189c32283630a12043cab381711e7a346c06c8135105105c60db81710c2e21bc025813313c105c6a9e804d1a22345c67c94531821) (ReplayFast.packedGroup 6 0xaac17a925f0b6e10a412f885d10fa0cfc07c90930a8a019c159830704ea0bd4165832508de16ba00fc01d003e0acc74b80192902061413c803d064a0eaa00fd28d003a01342a295752126469c91485b7023900760208019004e007401e84a9003d01069148027003a00f494682ab29ee2b82013c01d004a48a40138289003a49fc00c804d008227ac2018431085e1f2c1078057065a01648d3839504be194c02e885910ca4e848e880530aae1554282808d09f5014e9b9803d0186014a02bc01913d649fc026928d0c9e19cc64c87552512140c05740538af24a22020cfe30031009e15d927f21260a2401e83252c5a009c914928f05625ca401980a500b2196c3a0886110be209449c8eef25121d943af831901a218ba00ec01d24520a7c87f803d008210d48494041842e007602b9229053e007487f82f924fe00f400c804d00a64a342db804129160aec15980f702121d4c50787550e8e216442e885b251223ac43e880f1cfe1b34030915d00ea03f419e807905ca4bdc0fb8d9f1b9a140c1058779250e2574123879f03d21e7203cd2290eaa4a243a38a0f007a00647e6840b26e6140c94381191fc615e429e8533054e03742734075867e109c0604053853e0be401e804d00b2098442c886110ba2194412887d1fea469c15782712126014c07c8b21067e06242138abe80af48a414f801d24fe01343a080412452007402b89eb0031015e87f803d066e0a7c17c804d00b2098442c88651fea469c15780572125016631d808880af0a7c026805301f25a6a020d27f02d24a3201ec10b00460364144928d0032049487f80ef05ea5ba48e8403184ce052c026842504e20d2a00cc041002e0c7c0208195010200f401880570032052c15d8065009a4dcca6a8a6518364a241438a6d08ce2a12020c03d006200640a582bb24524a3403092890eaa00b4662403d806200640a582bb00ae0a24026803d0e824a3493f864f0ce500f6008806504ae016c3329481117a089409481270ade134c0ca94ba8063013403a8c1100324a3402b915d007a016401880410e8206a434892892b964a344af927e808301349148257029619f4138827909621a4494480410522344a020d229141e0ea439186450a0614543898d090c5e4a2c47285a11a0100c6018807500324a3402b8257009a4dcc21793550f622c0c60d802d0082283c32285150a0618c4945862914cd010600c8031029610bc9aa87b1005a156460d8b03084e0164946922922ba1eec42f889700ae0aec12b8289009a0eb403c837518ce06040aa403180b20064946922922ba1eec42f889702960aec026807518220a240438427049e00c41d883ad0d220dd4633928921fe079494582a30a2a0552018c04d0032052c946922900b2021c689824f26e601d46088741141e1d54018869f251213e428a8cb72c8e168c94540318032052c02c8087049e4dcc02d8211009a01d46088057008253ac13a930116061fd464c8ebb0061021e9148057004a052c026827117c5016600c928d245245743dd885b101e217c44b8861107200f402b814b057601942db807504ae0a2402d818900b2084412581ab25121d545948f7107620ebc943927f08520dd43328e97117a520492f84bf0a963eec2098a4680b30064040928d245245743dd885f112e01649ab95ee80b30134040801924524a3402b825702960a240438a0f2bde1094a9482f904ea1c4c02c4087810206240a58289198a109c1d84075a9ce01ecaf74059821e18c48e8928310fe4d9c57d401980ae196c12b801900b2078c24f405980b61a942254019803247440a5805724520abc84980a510c220bc24a928321fe02a40434019803218fc62a85c514a500660a5805724520abc84980a510c22094019865b04ae0a2402d804d04e2006493f805900ea3bbc944808d0c7e315434c832f0b8a19f429b96ea814b047c044c027251d01d602d91d100b2015c0a582af2126006493f8053087653340ca82f9006648a4144804d10b22184438882510fe3bbc03a80b900221e0c0898e1921fd01d60268d1303522aec5bf9373054a2e1202cc18900ae052c1579093003249fc029814721fd006602b814b04e60abc12b805b00b20844980801916720b540ac8ebb011a06ca00cc05b00b208449808057029609c41398195055e424c914804d00ea065c94490ff011a4e6407c94a915da0fc400c4075832a015c0a582af2126013455d80f921fd016602b814b04e60abc849922904ae016404480fb2512065c03a805b260212fca5480b3014253640d440a1877200440d9408980b601649808057029609cc157922904ae062c03a94a90e920f1c008842f017206b40d44075ae7e015a02cc057029609cc075939880af052c02d805700b20c3c1898211043e039c05594ad05f2111419291a7051248a4158905b24fe3fd44358865110a2164114915d002202f44d491f913f64a1a02cc14b00ae111421240578566052a02ac23702d650bc0b3404b8102040c01180590096005c02a807501121564813876d2bca124435486af27061f7c5fc8057156501d602a85590096008c3b6807480ab005c025810300460154a88963126020092041c7290381015603a84db002e0164262808101061ac4053812507f20f6435786a917f601545e58b4f17a22a345d8405580aa406c18d94830049)))) (q (q (ReplayFast.packedGroup 6 0x1c00183d9004e00e42628081005e00a45b9402f800600f200ec081005e00746df939b176d00be5b28029a736330200ec081003a30dc14c837b0996351200ec08127362d2c14c83bb09960c9c5c640038006001e01984031b9a001c0168033080600e426294531871001e0198403020d000e040803307f2005401c804b098a000c0038299064e514c017801d056200a45c6839b1a6100be26280330072000c00380810806514c00a8327062a0a641fc80270932012c64180e127120ba4a55835106c600ba003c02d004e300c00a802d00960ac4014966080070054013802d0096000c60582b100520c9c613400387b20054019804b0102001c020801d05620c9c0148003173900a6139802880830f6400380330806005401384990096020450489730e3e107c9c494ab05d20d44017c36100920b444294007804e00e424c84db098a020480d93ef0ab2167c0038969005e332a003c55909b6012c04082bb056228340038c1e802b009c01c8033005a131465f837d008601141ec83f9002a00746268e1101020a64a298d70802b02042628041002a011ca29808117664e6c6dd404781022fd49cd8e3a80831314020901b2736011a022c1250065010e01c803306fa00b42628de7187e514c6d2803307f20492013c027008a075401680430071009e19c804f0cd201140ea8289004e1072027c339008a07546e6833900660114262802d0072075404084db148a135c584891d21a21efc35a9405282230ea022c0450049011e26d84c50102111c14c8e12808b0df40194043898a02047088c4d179a37241d28298808302045ac8bf505322f0201cc03306fa136c6e3803909b632f419c95aa807300e401ec04b009d00e602582b1056e00a6019801d00960aec03f82b10cee074200ec04b05620aec33c849909b61ccc13b938905d22644801801d05a61224014403389b60134688807b049e53649ab81af09b602040268a65005a304411984c51a26589c48c8847122e226c2d18033009a33e2019c1ef1ebe116c09b834313b500be38f9518805b012c016802f009a0a54b3589e8805f1214016c04b080100a60ab80b4803b2c9c00e8048804f037c0d896310d8e26f2002c04b004e001415a86b102950016358816f06121c6402585ed0086001453d402782de095c013865b0c7e11aa013c25709dd0016144804b15121ff40b7871927a628c43fe81b108a5000e1cd8d3c8003000400c801f0a36001429080030a4a009c3cd92c3249a51cc287875116a5009e29280290a1e00b2002c5210a4a49cc964911f092607a495880a324e60bcc27040038a4214942878493000649cc964911f25824ac40f4857d0b52242c48980d310620014179853e8007124c287800324da4b0c88c92bd255a07a42be85a91216244446089491c8e180ca5340038926143c01385250006326c3b6802f24de49ac93280390afa09ec702402f805e18144a1880f0066431488e86331e1100ce302894b10c62062017d21b249a493c92490e7247e18cc36d81e90afa1bf44a285a88007011c28780270a4a048c01780330ea2000a017c493011e424490d91a321f249ac0cb802f059e498c0368077008900e63b68e12806742249289249036a4932016d091243649b4939926b0db604b2013c5250a42009c69f8a19038a1db40918bad021657bc32d808f008e0dac182815b02a20bdc12a817d136201a41a98092804f01342928521004e330400482bb02b6058403280292b7a53fc3e2812514ca2e241f493a3006a2e0408a935c8007013421486051296226445283b107de065c04a40018032007c00085250a36143c0138003258e4af436d84792231009e3a080268007000c3a085590a4a009e64d80098c865c5a001c55906ce000c6608bad0ed9000e1b083670ab2095c001865b009a33dc1c38a510a1e0aa401689b12bd9000e15d855900060d9c09192cb009a19cc32780092545000e2ac86f902460134001863b06c2097c905885f0dba5642001c003009a182c33940098926143c6374003809a18ccaa78afa8003007c00c800300021564292876d19360acc66040018032000428d8525258d00061b08019003e000c00480010072439c86290d9223a0ddc981886703f10026004851b2411002631d826310b2000c28d92c5236a002401a40038a360d9c1b08123000646d401a9099258e482401983771d82048428792bc8007146c0918027007a01143a0850f00ee000c31d822104c500f601e908920f2420c84b906b06ee00e452083471e7d00f601e80330c76098c43088250082466c77791aa808318ec131885f112e24e443088250082065c7778e9d23fd010631d954923dd00f63a8919b211248d40198f3f0c76216403e880d2941009e28d812324a2427c8dc810100660ddc0138741008a4a8c1288eee804f065c16081210a1e4b0200fc28900322b143388abc803b004421f4019803a00643d7801e803348a400e801f05c2009c00c805327ce0b2c00e801f007a424c020805904362164475853300ae01c402e8127025247e4aa9928680bb0104013801900a64f9c165801d00ae01c4089801f007a0a24026915d0172017a02bc01d003e009c01e8bc680a70074b9f8041803a007c01382b1007b068c82d4027804a007c00e801913d60a0200fd28d003a00f400c804d003e0be487f92290c02) (q (ReplayFast.packedGroup 6 0x1fbc53f8289009a0064ae6816b0856435c07a88af022e54cc09d81dd03d900a61388ce729060e3c6f882bd02ca13c2013c45911c1008e00380ff01e6109c00e8017067a00447088779002608ecaf7833700e60be420b8325009a06eca2a8e090046168470180371bfa37ec6f88027077e07b415e8877115e12ccaf586b529060f3c04e95cc804f001c19e8427066e01cc0b681730032053c6c340238ef21fbc011842705ea2a8ca4195cd14ae2ea2011c2f7057a1502009c3df07ba38440c78c4c800f109caf78073000e4bdc58c4011884e128a003c007084e57bc19b807300262cc420785c501620dac1b981f1024e00440be4013884e00242638b2d0ff2001c00c877907ba009c009802301360ea410a85eb11521be4062402387661c7c1b782e70b462cacae884430e6655da009c011026e109c00484c7165a1fe401395ef066e01cc35d85a302a22cac0be87db07aa57440114009884e57bc2069490800f109c19b95ef00e60c9400d84c7000e004c166801101165b5402495f5056206cc32d80090eca02fc13588ce8037103401d401380e6109c19b95ef00361ac4598832525ee2c6400382cb02b2004c015400780e6109c19b95ef25ee2c643588b3107be1de40a78b0f165a1fe4013841727ce2c9435b80070136030439481e71c59001e0038a5728a62caa009c14f084e0c9415e82cd288e226c45495eb0182004c01482b304ea0c1c46785b1025606ac3b640298cee23841ac88ce80270aec33c80128037006c042817d2bea096a013c427047e08dc1188b2b00322b7c56a4023884e026c00881372bde0cdc0398417064a008c013801704760cf46c38ba902c2131c1ee81bb1c5a22bc42581eb01e607b40b5815b0031009e2138b0f0182009c0b08ad4804f0c940398427066e57bc00880231632026c3949679026e08c41ee813f1c5a166c454802702a205f2013c6b50f9a1b1c1058b31081e26ac356402385920fe40c6825b01c50086207836b06d2052426c401f86860f740dd83b3084e0cdc19e823b00e61de4a8b889f1142226c44e888d115257ac00f8ba904fa525c1388ce7291600649f0800a803f1fbc21395ef066e01cc20b8325003e02b4ae6401f86865c8c6c395770ade37ec395817303be031c0f6401d884e57bc1fc842700e6172caf740179b3e0cf46d64015804657cc00f8015009a007400b8253100a5ad4688401f802a13e49b98020803b5c9c0268021281e344200bc0150046005c02693731a2213746d58e0b29ce53ac201853d189638341f2921a802b00b400a80230bbe54f400b80272d6e539ca7596b50806007c04b87cb0f9210bca29820d003a3cac1e98031068600bc1948d871616383a013c5df2a7a503c0138bb129ce53ac0148b4e804f177ca9e8033281e13e4a7394eb08062c2c0138ccd189e5a647094033a81e13e46b794e729d630aca298d8a805b005401185df2a7a005c026842516fa345427c8a90802b008c2ef953d009a4d5cb988805042227ac02d842518224c04a758e83057a0052014d45317a1008e00b94e729d64dcc01189eb08065ad421787e70f961f24115820d00525adc04b801f004200b400e8f2b07a60d0c01780310652383c4488d8680632c3c1168b2e805f35644488d34805b514c5468561299500a6a568ce728fe099c0148bd11c22384c70680991b1500a69f382bd295a099c67380291c1636ac6258bcb2a123612014d3e7057a339c01484c50bc6532c9fb856103b25be448d89170586226c6b79447185500a60138b63189e30ac5858b4e804f2ec46d78b0b1add008e9b994eb29ce005c02684250a72344468b8c11295a4f9c01882bd1a7e4d5c5b181c319f1005e0269529263250dc400801729ce3f8c1f88c11084a14e46888d1719f25a649f340219c122cac1948d54803f2b546268329184100766d68b190652350200bd31910021f9ca1b824b2a52315c0268fe307e205142128d131a1634445778d171a2a33e427c86b7274a10643bc808319d9000600582af0002005c00e85750365007600095ef002e0ab400582af004a0334a9e84dd0032036c2ac808d06e60cc41ec83f918d6007461c8dc728a6367a00ec01d067a382462694531b5900765878625165500665dc8bcd067a2b0a009c0210026214465981752e3e259200bc00b055e01ba000c4dd2a7a569c000400b89ba54f41588289001650ac00c40159a2e2d8c67c4007898a01aa002c0030216000c002801f01de008c00b820105c6000c0028001003e316c07b8003000a008c0008019002e1ac4249849d18b60b8c42c8861118220bc028911b221e433c40a857b0afa445c28685010eda1f1c3e280a717b50016002808108825b32002c10b000700143588002800b052c00186b1000a136c1fe804d002a00740038cfe803b136c0de4007800a005404080070cfa132c013400789b6020400284c5103a001c2bc891b12a2223441f8d13005a005480d83d903520654193806319ca4d0c02a8cd8800f00d46898005002a020433e84cb051d001600e800304b2001c33c80050e2e1a944cd4027802a009200ec015000605bc18e4015a9d6000a003c003000a30c2001c04507b200b404084db0066100c0148039098a005401383f90006001c00e802f28a60c9c223901b094e132c612939b168d00be04084c519824e6ca298b428053) (ReplayFast.packedGroup 5 0x5c1e782230141005e12687db0d6a1b246e085b51716033c6e6844f1b8500561c282230561004e2ac8011000e009419b95ef001e4bdc6cf800d1aea000404d8729163a15cc0ad856b1b8e176c6e1832b02e6246c446800b04ce0e241a1802106d237342069453098d002ea56800b0565003e0038011001a35d4000809b163a0cdc00c800f1b8e176c585400f802257bc007840d0b7d003e00883372bde003400080130636006404d80071aea13fc58e8009098e37340b5823505122974012804d25ee367c1ff856d001e03d41a280c9019604ec78640138022128a007c3e50ef206ec0b587f1077e091415e86b727ce3702000c0112bde001c00b8011001e131c003800100322c7411a80131b3e00243f583e5002a006c008800f098e57bc19b8025000e168c6e3871f2ba20a5c06a872d0cf205fa00dc0090022001c00085c51b9a1fac007801307fe166c2638b1d003208d46cf80158e3e0b9a007c011066e009400782732bde0c9420687452d56073c1658a71066100060008011066e006caf740018022001c0098d9f001a35d458e95ef004a0024263822f0376000430093e7058e37046e180cf0d6e1ac46e687eb089d000600883372bde0004b6a8013004a003c1398275001a0b341658307185e0c9415d85b1007e1db446781ab06b21232000c00700222c7426380131b3e003caf78337004a0abc33c8851016e25946e385db0002188ca2993e702623732009c011004a4bdcaf7400f80220cdc1598011004a52b4af7869d066e0c94470872d2ba20002006c0112bde0cdc012832504e21a740069723004e0ae2006c0112bde009419b8271070a001c00985df001a09a4158840d001e52ec2e1400d801a004419b814f0049003600884c7000e00546cf81bb08322c74117800901361fc419b802519ce370435b80cf2bde006464e8dc302da1c9c0068779002f1ac46e64015802257bc012833704e20b241a782848027004419b802519ce0004a454011801200540a5801115c20ca4643940f03ae2ffca758403271603a4666401180120cec00a814b0642503c58c9373081640045958b3115aa004415e8dbc8023100c6664009800e01346898dc9002a32fc190940f1b5a00249f3840b1c224dcc8008e092a7a514c6264009800e37240268d13002a32fc190940f1b5a2cb415e804d1a264dcc20590011c12384462683e50376511ca2988a101fe2772003c4270012131c0118007067a0044708801d002e1fbc009823b2bde0cdc0398325003e0784a068e030b4638240d0809e803f001c19e841700e6109c19b823b003a005c00980111c221de400484c7003e00a46c380230376))) (q (ReplayFast.packedGroup 2 0x344c50994df0f960f642ee80bb122e33b41f88cf90ef236f40dd82fd03f9000619280070012004401283372bde2c740068d750002026c3f8800f25ee367c0098cd303f6131c11781bb002a371c2ed800b28a63734207802109b213dc59f96d506b230bc17b4015804a334c97b8d9f049a09fc00a827504e6) (q (ReplayFast.packedGroup 1 0x65417a8001000e00940ca80df27ce579400280030326042a003c001009a0df40488001010201345be93731a2208e40ca8cdf2a223454a6a8d1714ca) (ReplayFast.packedGroup 0 0x1000653fc01281250329000e0008007004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38124 : (runProg 6 (evenMask 217) (s38124,get4 s38124 0) p38124).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [27, 36] [30] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h18 h24 h36 h70 h82 h88 h90 h92 h100 h102 h106 h118 h120
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s38124 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3294 127),Z6591,(R u1 Z3 1)⟩,⟨(R Z721 u70 70),Z4240,Z7604,(R Z721 u70 70)⟩,⟨Z1536,Z5062,Z1536,Z1536⟩,⟨(R u49 Z2509 49),(R (R Z5779 u36 36) u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z172,Z3555,Z6785,Z172⟩,⟨Z965,(R (R (R Z4580 u36 36) u100 100) u120 120),Z7736,Z965⟩,⟨(R u102 Z1900 102),Z5209,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2697 u100 100),Z6012,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u24 Z372 24),Z3729,(R Z6996 u70 70),(R u24 Z372 24)⟩,⟨(R u24 Z1136 24),(R (R Z4803 u36 36) u100 100),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u106 Z2164 106),Z5368,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z2988 u26 26) u42 42),Z6142,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z555 79),Z3998,Z7159,(R u79 Z555 79)⟩,⟨Z1355,Z4946,Z1355,Z1355⟩,⟨Z2303,(R (R Z5611 u36 36) u100 100),Z2303,Z2303⟩,⟨(R u127 Z3152 127),Z6440,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3352,Z6627,(R u65 Z28 65)⟩,⟨(R u79 Z752 79),Z4324,(R Z7639 u92 92),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5092 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2533 113),Z5833,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3595,Z6875,(R u1 Z200 1)⟩,⟨(R u24 (R u18 Z982 18) 24),Z4692,Z7778,(R u24 (R u18 Z982 18) 24)⟩,⟨Z1977,Z5247,Z1977,Z1977⟩,⟨(R u113 Z2744 113),(R Z6050 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3763,(R Z7022 u70 70),(R u1 Z426 1)⟩,⟨(R u24 Z1188 24),Z4857,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u106 Z2180 106),Z5410,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u90 Z3009 90),Z6250,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z591,Z4044,(R Z7340 u92 92),Z591⟩,⟨Z1403,Z4980,Z1403,Z1403⟩,⟨Z2358,Z5655,Z2358,Z2358⟩,⟨Z3200,(R Z6476 u92 92),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3437,Z6652,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u79 Z785 79),Z4456,(R Z7661 u92 92),(R u79 Z785 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5146,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2569 113),Z5890,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3642,(R Z6921 u70 70),(R Z271 u38 38)⟩,⟨Z1026,Z4740,Z7822,Z1026⟩,⟨Z2028,(R (R Z5275 u36 36) u100 100),Z2028,Z2028⟩,⟨(R u127 Z2846 127),(R Z6074 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z3842,Z7100,(R (R Z482 u26 26) u42 42)⟩,⟨(R u24 Z1208 24),(R Z4902 u120 120),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2212,(R (R Z5444 u36 36) u100 100),Z2212,Z2212⟩,⟨Z3071,Z6292,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z634 15),Z4104,Z7415,(R u15 Z634 15)⟩,⟨Z1478,(R Z5009 u120 120),Z1478,Z1478⟩,⟨(R u102 Z2388 102),(R (R Z5709 u36 36) u100 100),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3239 63),Z6534,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3495,Z6700,(R u65 Z115 65)⟩,⟨(R u18 (R Z887 u17 17) 18),Z4524,Z7692,(R u18 (R Z887 u17 17) 18)⟩,⟨(R Z1789 u36 36),Z5185,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2634 113),Z5980,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3689,(R (R Z6972 u70 70) u92 92),(R u79 Z335 79)⟩,⟨Z1075,(R (R Z4774 u36 36) u100 100),Z1075,Z1075⟩,⟨Z2095,Z5323,Z2095,Z2095⟩,⟨(R u49 Z2930 49),Z6106,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z3875,Z7133,(R u106 (R u90 Z504 90) 106)⟩,⟨(R u90 Z1320 90),Z4922,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2261,Z5497,Z2261,Z2261⟩,⟨Z3108,(R Z6402 u92 92),Z3108,Z3108⟩⟩,⟨⟨Z686,Z4176,Z7469,Z686⟩,⟨Z1508,Z5045,Z1508,Z1508⟩,⟨Z2465,Z5748,Z2465,Z2465⟩,⟨(R u127 Z3260 127),Z6555,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3316 u120 120),Z6603,(R u1 Z9 1)⟩,⟨(R u15 Z730 15),Z4250,Z7613,(R u15 Z730 15)⟩,⟨Z1540,Z5071,Z1540,Z1540⟩,⟨(R u49 Z2514 49),(R (R (R Z5783 u36 36) u100 100) u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z179,Z3561,(R Z6822 u92 92),Z179⟩,⟨Z970,Z4628,Z7749,Z970⟩,⟨(R u102 Z1907 102),Z5214,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u49 Z2712 49),Z6019,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z401 u70 70),Z3741,(R Z7004 u70 70),(R Z401 u70 70)⟩,⟨Z1168,Z4812,Z1168,Z1168⟩,⟨(R u106 Z2168 106),Z5372,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2992,Z6150,Z2992,Z2992⟩⟩,⟨⟨Z565,Z4006,Z7169,Z565⟩,⟨Z1367,Z4950,Z1367,Z1367⟩,⟨Z2318,(R (R Z5615 u36 36) u100 100),Z2318,Z2318⟩,⟨(R u127 Z3163 127),(R Z6455 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3372,Z6631,(R u65 Z32 65)⟩,⟨(R u79 Z757 79),Z4340,(R Z7645 u92 92),(R u79 Z757 79)⟩,⟨(R u24 Z1617 24),Z5116,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2537 113),(R Z5857 u120 120),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3614,(R (R Z6889 u70 70) u92 92),(R u1 Z213 1)⟩,⟨(R u18 Z986 18),(R Z4710 u120 120),Z7793,(R u18 Z986 18)⟩,⟨Z1989,Z5256,Z1989,Z1989⟩,⟨(R u118 (R u102 Z2789 102) 118),(R (R Z6055 u70 70) u92 92),(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩⟩,⟨⟨(R u65 Z441 65),Z3773,(R Z7030 u70 70),(R u65 Z441 65)⟩,⟨(R u24 Z1192 24),(R (R Z4863 u36 36) u100 100),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u106 Z2184 106),Z5414,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u63 Z3025 63),Z6260,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z606,Z4060,Z7357,Z606⟩,⟨Z1413,(R Z4988 u120 120),Z1413,Z1413⟩,⟨(R (R Z2373 u38 38) u42 42),Z5662,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u118 Z3211 118),(R Z6492 u92 92),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3454,Z6663,(R (R Z87 u70 70) u82 82)⟩,⟨(R u79 Z789 79),(R (R Z4476 u36 36) u100 100),(R Z7667 u92 92),(R u79 Z789 79)⟩,⟨Z1712,(R (R Z5152 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2594,Z5918,Z2594,Z2594⟩⟩,⟨⟨(R u15 Z302 15),Z3649,(R Z6933 u70 70),(R u15 Z302 15)⟩,⟨Z1051,(R Z4748 u120 120),Z7829,Z1051⟩,⟨Z2039,Z5303,Z2039,Z2039⟩,⟨(R u127 Z2852 127),(R Z6080 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u90 Z488 90),Z3848,(R Z7110 u92 92),(R u90 Z488 90)⟩,⟨(R (R Z1257 u17 17) u26 26),Z4908,(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2224,Z5460,Z2224,Z2224⟩,⟨Z3082,Z6310,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z648 79),(R Z4112 u120 120),(R Z7429 u92 92),(R u79 Z648 79)⟩,⟨Z1482,(R (R Z5015 u36 36) u100 100),Z1482,Z1482⟩,⟨(R u106 Z2393 106),(R (R (R Z5714 u36 36) u100 100) u120 120),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3248 127),Z6539,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3501,(R Z6723 u70 70),(R u65 Z126 65)⟩,⟨(R Z938 u17 17),(R Z4544 u120 120),Z7707,(R Z938 u17 17)⟩,⟨(R Z1813 u100 100),(R Z5190 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2647,Z5991,Z2647,Z2647⟩⟩,⟨⟨(R u79 Z344 79),Z3696,(R (R Z6976 u70 70) u92 92),(R u79 Z344 79)⟩,⟨(R u24 Z1079 24),Z4786,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2107 u42 42),Z5340,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2946 113),(R Z6124 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z517 15),Z3881,Z7140,(R u15 Z517 15)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R Z4927 u36 36) u100 100),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u106 Z2271 106),(R Z5506 u120 120),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3119 u92 92),Z6412,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z691,Z4190,Z7479,Z691⟩,⟨Z1515,Z5049,Z1515,Z1515⟩,⟨Z2470,Z5752,Z2470,Z2470⟩,⟨(R u63 Z3265 63),Z6560,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3323,Z6609,(R u65 Z20 65)⟩,⟨(R u79 Z744 79),(R (R Z4274 u36 36) u100 100),Z7626,(R u79 Z744 79)⟩,⟨(R u90 Z1545 90),(R (R Z5078 u36 36) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2525 113),(R (R (R Z5787 u36 36) u100 100) u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3579,Z6832,(R Z189 u100 100)⟩,⟨(R u18 Z974 18),(R Z4638 u120 120),Z7754,(R u18 Z974 18)⟩,⟨(R u118 (R u102 Z1953 102) 118),Z5221,(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R Z2724 u54 54),(R Z6030 u70 70),(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z3747,(R Z7010 u70 70),(R (R Z405 u70 70) u88 88)⟩,⟨(R Z1179 u88 88),Z4830,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2172 106),(R (R Z5378 u36 36) u100 100),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u90 Z2998 90),Z6160,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z579,Z4018,Z7331,Z579⟩,⟨(R Z1389 u92 92),(R (R Z4956 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2342,Z5638,Z2342,Z2342⟩,⟨Z3175,(R Z6461 u92 92),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3380,Z6636,(R u1 Z37 1)⟩,⟨(R u15 Z761 15),(R Z4360 u120 120),(R Z7651 u92 92),(R u15 Z761 15)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5128 u36 36) u100 100),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2541,Z5864,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z238 65),Z3619,(R Z6893 u70 70),(R u65 Z238 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z4724 u120 120),Z7802,(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2002,(R Z5265 u120 120),Z2002,Z2002⟩,⟨(R u118 (R u102 Z2799 102) 118),(R Z6063 u70 70),(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩⟩,⟨⟨(R u65 Z450 65),Z3799,Z7061,(R u65 Z450 65)⟩,⟨(R u24 Z1196 24),(R (R Z4867 u36 36) u100 100),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u106 Z2188 106),Z5431,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u127 Z3050 127),Z6267,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z614 u92 92),Z4078,Z7376,(R Z614 u92 92)⟩,⟨(R Z1420 u26 26),(R (R Z4992 u36 36) u100 100),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2378,(R (R Z5671 u36 36) u100 100),Z2378,Z2378⟩,⟨(R u118 Z3218 118),Z6500,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3463,Z6674,(R u1 Z91 1)⟩,⟨(R u79 Z793 79),Z4500,(R Z7672 u92 92),(R u79 Z793 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5156 u36 36) u100 100),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2598 49),Z5950,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3665,(R Z6941 u70 70),(R u15 Z314 15)⟩,⟨Z1058,Z4756,Z1058,Z1058⟩,⟨(R (R Z2052 u36 36) u38 38),Z5309,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u24 Z2878 24),(R Z6087 u70 70),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z3860,Z7119,(R u106 (R u90 Z495 90) 106)⟩,⟨(R u90 Z1264 90),Z4913,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2237,(R (R Z5467 u36 36) u100 100),Z2237,Z2237⟩,⟨Z3087,Z6320,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z659 79),Z4128,Z7446,(R u79 Z659 79)⟩,⟨Z1495,(R (R Z5020 u36 36) u100 100),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5727,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3252 127),Z6543,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3517,(R Z6730 u70 70),(R u65 Z130 65)⟩,⟨Z948,(R (R Z4560 u36 36) u100 100),Z7715,Z948⟩,⟨Z1871,Z5195,Z1871,Z1871⟩,⟨(R Z2670 u36 36),Z5998,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z354,Z3703,(R (R Z6981 u70 70) u92 92),Z354⟩,⟨(R u24 (R u18 Z1088 18) 24),Z4794,(R u24 (R u18 Z1088 18) 24),(R u24 (R u18 Z1088 18) 24)⟩,⟨(R u106 Z2113 106),Z5346,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2955 113),Z6131,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3885,Z7146,(R u15 Z525 15)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z4935,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u106 Z2280 106),(R Z5595 u120 120),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3123 u92 92),Z6422,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z695,Z4204,(R Z7572 u92 92),Z695⟩,⟨(R u90 Z1527 90),Z5053,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2479,(R (R (R Z5765 u36 36) u100 100) u120 120),Z2479,Z2479⟩,⟨(R u63 Z3269 63),Z6570,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3327,Z6615,(R u65 Z24 65)⟩,⟨(R u79 Z748 79),Z4296,(R Z7635 u92 92),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5086,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),Z5827,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R Z193 u100 100),Z3587,Z6864,(R Z193 u100 100)⟩,⟨Z978,Z4676,Z7771,Z978⟩,⟨(R u118 (R u102 Z1962 102) 118),Z5243,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6039 u70 70),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u1 Z415 1),Z3759,(R Z7017 u70 70),(R u1 Z415 1)⟩,⟨(R u24 Z1184 24),(R (R Z4839 u36 36) u100 100),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u106 Z2176 106),Z5395,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u90 Z3004 90),Z6242,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z586,Z4034,(R Z7335 u92 92),Z586⟩,⟨Z1399,(R Z4963 u120 120),Z1399,Z1399⟩,⟨Z2347,Z5648,Z2347,Z2347⟩,⟨Z3189,(R Z6467 u92 92),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3418,Z6642,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u15 Z765 15),Z4428,(R Z7655 u92 92),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5138 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),Z5871,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z261,Z3635,(R Z6897 u70 70),Z261⟩,⟨(R (R Z1021 u88 88) u92 92),Z4734,Z7808,(R (R Z1021 u88 88) u92 92)⟩,⟨Z2016,(R (R Z5271 u36 36) u100 100),Z2016,Z2016⟩,⟨(R u63 Z2815 63),(R Z6068 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z460,Z3823,Z7074,Z460⟩,⟨(R u24 Z1200 24),Z4892,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2198,Z5439,Z2198,Z2198⟩,⟨(R u127 Z3061 127),Z6276,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z618,Z4092,Z7382,Z618⟩,⟨Z1465,(R (R Z5002 u36 36) u100 100),Z1465,Z1465⟩,⟨(R u102 Z2383 102),Z5704,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3226,Z6512,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3488,Z6686,(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4512,(R Z7679 u92 92),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1783,Z5178,Z1783,Z1783⟩,⟨(R u113 Z2623 113),Z5960,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3680,(R Z6964 u70 70),(R u15 Z320 15)⟩,⟨Z1070,Z4768,Z1070,Z1070⟩,⟨Z2065,Z5314,Z2065,Z2065⟩,⟨(R u49 Z2917 49),(R Z6092 u70 70),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u106 Z500 106),Z3866,Z7123,(R u106 Z500 106)⟩,⟨(R u90 Z1271 90),(R Z4918 u120 120),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2242,(R (R Z5471 u36 36) u100 100),Z2242,Z2242⟩,⟨Z3094,Z6332,Z3094,Z3094⟩⟩,⟨⟨Z677,(R (R Z4152 u36 36) u100 100),Z7462,Z677⟩,⟨Z1500,Z5034,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5738,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),Z6550,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z162,Z3536,Z6772,Z162⟩,⟨Z952,(R (R Z4574 u36 36) u100 100),Z7724,Z952⟩,⟨(R Z1894 u38 38),Z5204,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2688,Z6004,Z2688,Z2688⟩⟩,⟨⟨(R u24 Z365 24),Z3719,(R Z6985 u70 70),(R u24 Z365 24)⟩,⟨Z1129,Z4798,Z1129,Z1129⟩,⟨Z2121,(R (R Z5353 u36 36) u100 100),Z2121,Z2121⟩,⟨Z2965,Z6137,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z544 79),Z3980,Z7152,(R u79 Z544 79)⟩,⟨Z1344,Z4940,Z1344,Z1344⟩,⟨(R Z2293 u100 100),(R Z5605 u120 120),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u63 Z3128 63),Z6428,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z716,(R (R Z4214 u36 36) u100 100),Z7590,Z716⟩,⟨(R u90 Z1531 90),Z5057,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2502,(R (R Z5775 u36 36) u100 100),Z2502,Z2502⟩,⟨(R u63 Z3273 63),Z6580,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3296 127),Z6592,(R u1 Z4 1)⟩,⟨(R Z722 u70 70),(R Z4242 u120 120),Z7606,(R Z722 u70 70)⟩,⟨(R u90 Z1537 90),(R (R Z5063 u36 36) u100 100),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u49 Z2510 49),(R (R (R Z5780 u36 36) u100 100) u120 120),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z173,Z3557,Z6811,Z173⟩,⟨Z966,(R (R Z4582 u36 36) u100 100),Z7741,Z966⟩,⟨(R u102 Z1901 102),Z5210,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2698 u100 100) u120 120),Z6014,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨Z386,Z3733,(R Z7001 u70 70),Z386⟩,⟨Z1148,Z4809,Z1148,Z1148⟩,⟨(R u106 Z2165 106),Z5369,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6143,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z556 79),Z4000,Z7162,(R u79 Z556 79)⟩,⟨Z1356,Z4947,Z1356,Z1356⟩,⟨Z2304,(R (R Z5612 u36 36) u100 100),Z2304,Z2304⟩,⟨(R u127 Z3153 127),Z6448,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3355,Z6628,(R u65 Z29 65)⟩,⟨(R u79 Z753 79),Z4328,(R Z7640 u92 92),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5099 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),Z5853,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3596,(R Z6885 u70 70),(R u1 Z201 1)⟩,⟨(R u24 (R u18 Z983 18) 24),Z4696,Z7781,(R u24 (R u18 Z983 18) 24)⟩,⟨Z1978,(R (R Z5248 u36 36) u100 100),Z1978,Z1978⟩,⟨(R u113 Z2745 113),(R Z6051 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3764,(R Z7023 u70 70),(R u65 Z434 65)⟩,⟨(R u24 Z1189 24),Z4858,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u106 Z2181 106),Z5411,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u106 (R u90 Z3010 90) 106),Z6254,(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨Z593,Z4046,Z7346,Z593⟩,⟨Z1404,(R (R Z4981 u36 36) u100 100),Z1404,Z1404⟩,⟨Z2364,Z5659,Z2364,Z2364⟩,⟨(R Z3201 u54 54),(R Z6480 u92 92),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3439,Z6654,(R u65 Z63 65)⟩,⟨(R u79 Z786 79),(R Z4460 u120 120),(R Z7662 u92 92),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5147,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2570 113),Z5891,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3644,(R Z6924 u70 70),(R Z272 u38 38)⟩,⟨Z1037,(R (R Z4741 u36 36) u100 100),Z7823,Z1037⟩,⟨Z2029,(R (R Z5276 u36 36) u100 100),Z2029,Z2029⟩,⟨(R u127 Z2847 127),(R Z6075 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z3843,Z7102,(R (R Z483 u26 26) u42 42)⟩,⟨Z1235,Z4904,Z1235,Z1235⟩,⟨Z2214,(R Z5451 u120 120),Z2214,Z2214⟩,⟨Z3073,Z6298,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z645 79),Z4106,(R Z7424 u92 92),(R u79 Z645 79)⟩,⟨Z1479,Z5010,Z1479,Z1479⟩,⟨(R u102 Z2389 102),(R (R Z5711 u36 36) u100 100),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3241 63),Z6535,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3496,Z6708,(R u65 Z116 65)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u26 26),Z4538,Z7698,(R (R u18 (R Z888 u17 17) 18) u26 26)⟩,⟨Z1791,(R Z5187 u120 120),Z1791,Z1791⟩,⟨(R u113 Z2635 113),(R Z5982 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3690,(R (R Z6973 u70 70) u92 92),(R u79 Z340 79)⟩,⟨Z1076,(R Z4781 u120 120),Z1076,Z1076⟩,⟨Z2096,(R Z5324 u120 120),Z2096,Z2096⟩,⟨(R u49 Z2932 49),Z6108,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z3878,Z7137,(R u106 (R u90 Z505 90) 106)⟩,⟨(R u90 Z1321 90),Z4924,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R (R Z2263 u36 36) u42 42),Z5499,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3111,(R Z6404 u92 92),Z3111,Z3111⟩⟩,⟨⟨Z688,(R Z4180 u120 120),Z7470,Z688⟩,⟨Z1509,Z5046,Z1509,Z1509⟩,⟨Z2466,Z5749,Z2466,Z2466⟩,⟨(R u127 Z3261 127),Z6556,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3317,Z6604,(R u1 Z12 1)⟩,⟨(R u15 Z741 15),Z4252,Z7615,(R u15 Z741 15)⟩,⟨Z1541,Z5072,Z1541,Z1541⟩,⟨(R u49 Z2515 49),(R (R Z5784 u36 36) u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z181,Z3572,(R Z6824 u92 92),Z181⟩,⟨(R u24 (R u18 Z971 18) 24),Z4632,Z7750,(R u24 (R u18 Z971 18) 24)⟩,⟨Z1911,Z5218,Z1911,Z1911⟩,⟨(R u49 Z2713 49),Z6020,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3742,(R Z7005 u70 70),(R (R Z402 u70 70) u88 88)⟩,⟨Z1171,Z4826,Z1171,Z1171⟩,⟨(R u106 Z2169 106),(R (R Z5374 u36 36) u100 100),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z2994 106),Z6152,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z568,Z4008,(R Z7295 u92 92),Z568⟩,⟨Z1381,Z4951,Z1381,Z1381⟩,⟨Z2319,(R (R Z5616 u36 36) u100 100),Z2319,Z2319⟩,⟨(R u127 Z3164 127),(R Z6456 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3375,Z6632,(R u65 Z34 65)⟩,⟨Z758,Z4348,(R Z7646 u92 92),Z758⟩,⟨Z1629,(R (R Z5117 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u113 Z2538 113),Z5859,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3615,(R Z6890 u70 70),(R u65 Z232 65)⟩,⟨(R u24 Z988 24),(R Z4712 u120 120),Z7797,(R u24 Z988 24)⟩,⟨Z1990,Z5257,Z1990,Z1990⟩,⟨(R u118 (R u102 Z2796 102) 118),(R (R Z6056 u70 70) u92 92),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩⟩,⟨⟨(R u65 Z446 65),Z3774,(R Z7033 u70 70),(R u65 Z446 65)⟩,⟨(R u24 Z1193 24),(R (R Z4864 u36 36) u100 100),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u106 Z2185 106),(R Z5415 u120 120),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u63 Z3037 63),Z6262,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z609,Z4064,Z7363,Z609⟩,⟨Z1414,Z4989,Z1414,Z1414⟩,⟨(R u106 Z2375 106),(R (R Z5668 u36 36) u100 100),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u118 Z3212 118),Z6494,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩,⟨⟨⟨Z88,Z3456,Z6664,Z88⟩,⟨(R u79 Z790 79),Z4484,(R Z7668 u92 92),(R u79 Z790 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5153 u36 36) u100 100),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2595 49),Z5922,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3651,(R (R Z6934 u70 70) u92 92),(R u15 Z305 15)⟩,⟨Z1052,Z4749,Z7831,Z1052⟩,⟨Z2040,Z5306,Z2040,Z2040⟩,⟨(R Z2855 u120 120),(R Z6082 u70 70),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u106 Z489 106),Z3849,(R Z7111 u92 92),(R u106 Z489 106)⟩,⟨(R (R Z1259 u17 17) u26 26),Z4909,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2229,(R Z5461 u120 120),Z2229,Z2229⟩,⟨Z3084,Z6311,Z3084,Z3084⟩⟩,⟨⟨(R u79 Z656 79),Z4116,Z7437,(R u79 Z656 79)⟩,⟨Z1490,(R (R Z5017 u36 36) u100 100),Z1490,Z1490⟩,⟨(R u102 Z2394 102),(R (R Z5715 u36 36) u100 100),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3249 127),Z6540,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3503,(R Z6724 u70 70),(R u65 Z127 65)⟩,⟨(R Z939 u17 17),Z4548,Z7712,(R Z939 u17 17)⟩,⟨(R Z1814 u100 100),(R Z5191 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2658,Z5992,Z2658,Z2658⟩⟩,⟨⟨(R u79 Z346 79),Z3697,(R (R Z6977 u70 70) u92 92),(R u79 Z346 79)⟩,⟨(R u18 Z1081 18),Z4787,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R Z2108 u42 42),Z5341,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2947 113),Z6125,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3882,Z7141,(R u15 Z518 15)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z4932,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u106 Z2272 106),(R Z5507 u120 120),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3120 u92 92),Z6414,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z692,Z4192,Z7480,Z692⟩,⟨Z1516,Z5050,Z1516,Z1516⟩,⟨Z2475,(R (R Z5762 u36 36) u100 100),Z2475,Z2475⟩,⟨(R u63 Z3266 63),Z6566,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3324,Z6610,(R u65 Z21 65)⟩,⟨(R u79 Z745 79),(R (R Z4275 u36 36) u100 100),Z7629,(R u79 Z745 79)⟩,⟨Z1550,Z5083,Z1550,Z1550⟩,⟨(R u113 Z2526 113),(R (R Z5788 u36 36) u100 100),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3581,Z6841,(R Z190 u100 100)⟩,⟨(R u24 Z975 24),(R Z4640 u120 120),Z7759,(R u24 Z975 24)⟩,⟨(R u118 (R u102 Z1956 102) 118),Z5235,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6031 u70 70),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z406,Z3749,(R Z7011 u70 70),Z406⟩,⟨(R Z1180 u88 88),(R Z4835 u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2173 106),(R (R (R Z5379 u36 36) u100 100) u120 120),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u106 (R u90 Z3001 90) 106),Z6166,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨Z580,Z4020,(R Z7332 u92 92),Z580⟩,⟨(R Z1390 u92 92),Z4958,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2343,Z5643,Z2343,Z2343⟩,⟨Z3177,(R Z6463 u92 92),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3412,Z6638,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u15 Z762 15),Z4364,(R Z7652 u92 92),(R u15 Z762 15)⟩,⟨(R Z1656 u88 88),Z5134,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2543 49),Z5868,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3620,(R Z6894 u70 70),(R u65 Z239 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z4728 u120 120),Z7803,(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2003,Z5266,Z2003,Z2003⟩,⟨(R (R u118 Z2801 118) u120 120),(R Z6064 u70 70),(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩⟩,⟨⟨(R u65 Z452 65),Z3800,Z7063,(R u65 Z452 65)⟩,⟨(R u24 Z1197 24),Z4878,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2189,Z5432,Z2189,Z2189⟩,⟨(R u127 Z3051 127),Z6270,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z615 u92 92),Z4080,Z7377,(R Z615 u92 92)⟩,⟨Z1447,(R Z4999 u120 120),Z1447,Z1447⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5693,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u118 Z3220 118),Z6504,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3464,Z6676,(R u1 Z92 1)⟩,⟨(R u79 Z794 79),(R Z4502 u120 120),(R Z7673 u92 92),(R u79 Z794 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5166,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2610 49),(R Z5954 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3666,(R Z6943 u70 70),(R u15 Z315 15)⟩,⟨Z1059,Z4757,Z1059,Z1059⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5310 u120 120),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2880 u54 54),(R Z6088 u70 70),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u90 Z497 90),Z3861,Z7120,(R u90 Z497 90)⟩,⟨(R u90 Z1265 90),Z4915,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2238,(R (R Z5468 u36 36) u100 100),Z2238,Z2238⟩,⟨Z3089,Z6322,Z3089,Z3089⟩⟩,⟨⟨(R u79 Z660 79),Z4132,Z7448,(R u79 Z660 79)⟩,⟨Z1496,Z5030,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5728,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),Z6544,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z139,Z3519,Z6733,Z139⟩,⟨Z949,(R (R Z4568 u36 36) u100 100),Z7717,Z949⟩,⟨Z1885,Z5196,Z1885,Z1885⟩,⟨(R Z2671 u36 36),Z6000,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u24 Z356 24),Z3704,(R Z6982 u70 70),(R u24 Z356 24)⟩,⟨(R u18 Z1093 18),Z4795,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u106 Z2115 106),Z5347,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2956 113),Z6132,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3886,Z7147,(R u15 Z531 15)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z4936,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u106 Z2281 106),Z5596,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3124,Z6423,Z3124,Z3124⟩⟩,⟨⟨Z704,Z4208,(R Z7577 u92 92),Z704⟩,⟨Z1528,(R Z5054 u120 120),Z1528,Z1528⟩,⟨Z2497,(R (R Z5766 u36 36) u100 100),Z2497,Z2497⟩,⟨(R u63 Z3270 63),Z6572,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,Z6616,(R u65 Z25 65)⟩,⟨(R u79 Z749 79),Z4300,(R Z7636 u92 92),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5087,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),Z5828,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z194,Z3589,Z6865,Z194⟩,⟨Z979,Z4680,Z7775,Z979⟩,⟨(R u118 (R u102 Z1964 102) 118),(R Z5244 u120 120),(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R u113 Z2738 113),(R Z6040 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3760,(R Z7018 u70 70),(R u1 Z421 1)⟩,⟨(R u24 Z1185 24),(R Z4846 u120 120),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u106 Z2177 106),Z5404,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u106 Z3005 106),Z6244,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z587,Z4036,(R Z7336 u92 92),Z587⟩,⟨Z1400,Z4964,Z1400,Z1400⟩,⟨Z2348,(R Z5650 u120 120),Z2348,Z2348⟩,⟨Z3196,(R Z6468 u92 92),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3420,Z6643,(R u1 Z42 1)⟩,⟨(R u15 Z766 15),(R (R Z4432 u36 36) u100 100),(R Z7656 u92 92),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5140,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z5872 u120 120),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩⟩,⟨⟨Z268,Z3637,(R Z6900 u70 70),Z268⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4735,Z7811,(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2024,(R (R Z5272 u36 36) u100 100),Z2024,Z2024⟩,⟨(R u63 Z2820 63),(R Z6070 u70 70),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z470,Z3829,Z7075,Z470⟩,⟨(R u24 Z1201 24),(R Z4898 u120 120),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2203,(R Z5440 u120 120),Z2203,Z2203⟩,⟨(R u127 Z3062 127),Z6278,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4098,Z7383,(R u15 Z621 15)⟩,⟨Z1469,Z5006,Z1469,Z1469⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z5705 u120 120),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u63 Z3235 63),Z6514,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3489,Z6688,(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4514 u36 36) u100 100),(R Z7681 u92 92),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1786 u36 36),Z5179,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2624 113),Z5968,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3684,(R Z6966 u70 70),(R u79 Z328 79)⟩,⟨Z1071,Z4769,Z1071,Z1071⟩,⟨(R u102 Z2071 102),Z5315,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u49 Z2920 49),(R Z6098 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u106 (R u90 Z501 90) 106),Z3868,Z7124,(R u106 (R u90 Z501 90) 106)⟩,⟨Z1274,Z4919,Z1274,Z1274⟩,⟨Z2248,(R (R Z5472 u36 36) u100 100),Z2248,Z2248⟩,⟨Z3096,Z6336,Z3096,Z3096⟩⟩,⟨⟨Z678,Z4160,Z7463,Z678⟩,⟨Z1502,Z5042,Z1502,Z1502⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5739,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),Z6551,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3546,Z6774,(R Z164 u36 36)⟩,⟨Z960,(R (R Z4576 u36 36) u100 100),Z7726,Z960⟩,⟨(R Z1896 u38 38),(R Z5205 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6006,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨Z366,Z3722,(R Z6987 u70 70),Z366⟩,⟨(R u24 Z1130 24),Z4800,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2122,(R Z5360 u120 120),Z2122,Z2122⟩,⟨Z2966,Z6139,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z545 79),Z3982,Z7153,(R u79 Z545 79)⟩,⟨Z1345,Z4941,Z1345,Z1345⟩,⟨Z2295,Z5606,Z2295,Z2295⟩,⟨(R u63 Z3138 63),Z6430,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z4216 u36 36) u100 100),Z7592,(R Z718 u70 70)⟩,⟨(R u90 Z1532 90),Z5058,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2503,(R (R (R Z5776 u36 36) u100 100) u120 120),Z2503,Z2503⟩,⟨(R u63 Z3274 63),Z6584,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3297 127),Z6600,(R u1 Z5 1)⟩,⟨(R Z723 u70 70),(R Z4244 u120 120),Z7611,(R Z723 u70 70)⟩,⟨(R u90 Z1538 90),Z5069,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2511 49),(R (R Z5781 u36 36) u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z175,Z3559,Z6817,Z175⟩,⟨Z967,(R (R Z4584 u36 36) u100 100),Z7743,Z967⟩,⟨(R u102 Z1905 102),Z5211,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2699 u100 100) u120 120),Z6016,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨Z397,Z3735,(R Z7002 u70 70),Z397⟩,⟨Z1155,(R Z4810 u120 120),Z1155,Z1155⟩,⟨(R u106 Z2166 106),(R Z5370 u120 120),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6144,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z557 79),Z4002,Z7163,(R u79 Z557 79)⟩,⟨Z1364,Z4948,Z1364,Z1364⟩,⟨Z2312,(R (R Z5613 u36 36) u100 100),Z2312,Z2312⟩,⟨(R u127 Z3154 127),(R Z6450 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3357,Z6629,(R u65 Z30 65)⟩,⟨(R u79 Z754 79),(R (R Z4330 u36 36) u100 100),(R Z7642 u92 92),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5100,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2535 113),Z5855,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3604,(R Z6886 u70 70),(R u1 Z206 1)⟩,⟨(R u18 Z984 18),Z4704,Z7782,(R u18 Z984 18)⟩,⟨Z1983,Z5254,Z1983,Z1983⟩,⟨(R u118 (R u102 Z2787 102) 118),(R Z6052 u70 70),(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3765,(R Z7026 u70 70),(R u65 Z437 65)⟩,⟨(R u24 Z1190 24),(R (R Z4860 u36 36) u100 100),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u106 Z2182 106),(R Z5412 u120 120),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 (R u90 Z3011 90) 106),Z6255,(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨Z600,Z4048,Z7348,Z600⟩,⟨Z1411,Z4986,Z1411,Z1411⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5660 u120 120),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R Z3203 u54 54),(R Z6484 u92 92),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,Z6656,(R u65 Z65 65)⟩,⟨(R u79 Z787 79),Z4464,(R Z7663 u92 92),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5149 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z5914,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R Z273 u38 38),Z3645,(R Z6925 u70 70),(R Z273 u38 38)⟩,⟨(R Z1046 u17 17),Z4745,Z7824,(R Z1046 u17 17)⟩,⟨Z2030,Z5299,Z2030,Z2030⟩,⟨(R u127 Z2849 127),(R Z6076 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3845,Z7103,(R (R Z484 u26 26) u42 42)⟩,⟨Z1247,Z4905,Z1247,Z1247⟩,⟨Z2217,Z5452,Z2217,Z2217⟩,⟨Z3075,Z6300,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z646 79),Z4108,(R Z7426 u92 92),(R u79 Z646 79)⟩,⟨Z1480,Z5011,Z1480,Z1480⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R Z5712 u36 36) u100 100),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3242 63),Z6536,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3498,(R Z6713 u70 70),(R u65 Z117 65)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u26 26),Z4540,Z7705,(R (R u18 (R Z889 u17 17) 18) u26 26)⟩,⟨Z1808,Z5188,Z1808,Z1808⟩,⟨(R u113 Z2636 113),(R Z5984 u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3691,(R (R Z6974 u70 70) u92 92),(R u79 Z341 79)⟩,⟨(R u24 (R u18 Z1077 18) 24),Z4782,(R u24 (R u18 Z1077 18) 24),(R u24 (R u18 Z1077 18) 24)⟩,⟨(R Z2104 u42 42),Z5325,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2940 113),Z6120,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z512,Z3879,Z7138,Z512⟩,⟨(R u90 Z1324 90),Z4925,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5503 u120 120),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3114,Z6408,Z3114,Z3114⟩⟩,⟨⟨Z689,Z4184,Z7471,Z689⟩,⟨Z1510,Z5047,Z1510,Z1510⟩,⟨Z2467,(R Z5750 u120 120),Z2467,Z2467⟩,⟨(R u127 Z3263 127),Z6558,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3318,Z6607,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z742 79),Z4268,Z7617,(R u79 Z742 79)⟩,⟨(R u90 Z1543 90),Z5073,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u49 Z2518 49),(R (R Z5785 u36 36) u100 100),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z184,Z3575,(R Z6826 u92 92),Z184⟩,⟨(R u18 Z972 18),Z4634,Z7751,(R u18 Z972 18)⟩,⟨Z1923,(R Z5219 u120 120),Z1923,Z1923⟩,⟨(R u49 Z2717 49),Z6026,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3745,(R Z7008 u70 70),(R (R Z403 u70 70) u88 88)⟩,⟨(R Z1176 u88 88),Z4827,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2170 106),(R (R Z5376 u36 36) u100 100),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u90 Z2995 90),Z6156,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z577,(R (R Z4010 u36 36) u100 100),Z7299,Z577⟩,⟨Z1382,Z4954,Z1382,Z1382⟩,⟨Z2327,(R Z5629 u120 120),Z2327,Z2327⟩,⟨(R u127 Z3165 127),(R Z6458 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨Z35,Z3376,Z6633,Z35⟩,⟨(R u15 Z759 15),Z4352,(R Z7647 u92 92),(R u15 Z759 15)⟩,⟨Z1648,(R Z5124 u120 120),Z1648,Z1648⟩,⟨(R u113 Z2539 113),(R Z5860 u120 120),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3616,(R Z6891 u70 70),(R u65 Z233 65)⟩,⟨(R u24 Z989 24),Z4716,Z7798,(R u24 Z989 24)⟩,⟨Z1996,(R (R Z5258 u36 36) u100 100),Z1996,Z1996⟩,⟨(R u118 Z2797 118),(R Z6059 u70 70),(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R u65 Z447 65),Z3793,(R Z7035 u70 70),(R u65 Z447 65)⟩,⟨(R u24 Z1194 24),(R (R (R Z4865 u36 36) u100 100) u120 120),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u106 Z2186 106),(R Z5416 u120 120),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u127 Z3045 127),Z6264,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z612 u92 92),Z4072,Z7365,(R Z612 u92 92)⟩,⟨(R Z1416 u26 26),Z4990,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u102 Z2376 102),(R (R (R Z5669 u36 36) u100 100) u120 120),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u118 Z3214 118),Z6495,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3458,Z6670,(R u1 Z89 1)⟩,⟨(R u79 Z791 79),Z4492,(R Z7669 u92 92),(R u79 Z791 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z5154 u36 36) u100 100) u120 120),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2596 49),Z5930,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3661,(R Z6935 u70 70),(R u15 Z308 15)⟩,⟨Z1053,Z4753,Z7834,Z1053⟩,⟨Z2050,(R Z5307 u120 120),Z2050,Z2050⟩,⟨(R u24 Z2866 24),(R Z6083 u70 70),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u90 Z491 90),Z3854,(R Z7112 u92 92),(R u90 Z491 90)⟩,⟨(R (R Z1260 u17 17) u26 26),Z4910,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2230,Z5462,Z2230,Z2230⟩,⟨Z3085,Z6312,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z657 79),Z4120,Z7439,(R u79 Z657 79)⟩,⟨Z1491,(R (R (R Z5018 u36 36) u100 100) u120 120),Z1491,Z1491⟩,⟨Z2401,(R (R Z5716 u36 36) u100 100),Z2401,Z2401⟩,⟨(R u127 Z3250 127),Z6541,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3505,(R Z6725 u70 70),(R u65 Z128 65)⟩,⟨(R Z940 u17 17),Z4551,Z7713,(R Z940 u17 17)⟩,⟨(R Z1815 u100 100),Z5192,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2665,Z5994,Z2665,Z2665⟩⟩,⟨⟨Z349,Z3699,(R (R Z6978 u70 70) u92 92),Z349⟩,⟨(R u18 Z1082 18),Z4788,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u106 Z2110 106),(R (R Z5342 u36 36) u100 100),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2952 113),Z6128,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3883,Z7144,(R u15 Z519 15)⟩,⟨(R (R u90 Z1337 90) u92 92),Z4933,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2275,Z5587,Z2275,Z2275⟩,⟨(R Z3121 u92 92),Z6416,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z693,Z4194,(R Z7567 u92 92),Z693⟩,⟨Z1520,(R Z5051 u120 120),Z1520,Z1520⟩,⟨Z2477,(R (R Z5763 u36 36) u100 100),Z2477,Z2477⟩,⟨(R u63 Z3267 63),Z6567,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,Z6611,(R u65 Z22 65)⟩,⟨(R u79 Z746 79),(R (R Z4276 u36 36) u100 100),Z7631,(R u79 Z746 79)⟩,⟨Z1553,Z5084,Z1553,Z1553⟩,⟨(R u113 Z2527 113),Z5824,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3582,Z6843,(R Z191 u100 100)⟩,⟨(R u24 Z976 24),Z4644,Z7760,(R u24 Z976 24)⟩,⟨(R u118 (R u102 Z1958 102) 118),Z5236,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6032 u70 70),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u1 Z411 1),Z3756,(R Z7015 u70 70),(R u1 Z411 1)⟩,⟨Z1181,Z4836,Z1181,Z1181⟩,⟨(R u106 Z2174 106),(R (R Z5380 u36 36) u100 100),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3002,Z6168,Z3002,Z3002⟩⟩,⟨⟨Z581,Z4028,(R Z7333 u92 92),Z581⟩,⟨(R Z1392 u92 92),Z4960,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2344,Z5645,Z2344,Z2344⟩,⟨Z3183,(R Z6464 u92 92),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3415,Z6639,(R u1 Z39 1)⟩,⟨(R u15 Z763 15),Z4368,(R Z7653 u92 92),(R u15 Z763 15)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5135 u120 120),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2544 49),(R Z5869 u120 120),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3632,(R Z6895 u70 70),(R Z244 u70 70)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4732,Z7804,(R (R Z1019 u82 82) u88 88)⟩,⟨Z2004,Z5267,Z2004,Z2004⟩,⟨Z2806,(R Z6066 u70 70),Z2806,Z2806⟩⟩,⟨⟨Z455,Z3806,(R Z7070 u92 92),Z455⟩,⟨(R u24 Z1198 24),(R Z4880 u120 120),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2191,(R (R Z5433 u36 36) u100 100),Z2191,Z2191⟩,⟨(R u127 Z3056 127),Z6272,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4082 u36 36) u100 100),Z7378,(R Z616 u92 92)⟩,⟨Z1452,Z5000,Z1452,Z1452⟩,⟨(R u106 Z2381 106),(R Z5702 u120 120),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u118 Z3221 118),Z6506,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3465,Z6679,(R u1 Z100 1)⟩,⟨Z810,(R Z4504 u120 120),(R Z7677 u92 92),Z810⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5167,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2621 113),(R Z5956 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3668,(R Z6945 u70 70),(R u15 Z317 15)⟩,⟨Z1063,(R (R Z4758 u36 36) u100 100),Z1063,Z1063⟩,⟨(R u102 Z2058 102),(R Z5311 u120 120),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2912,(R Z6090 u70 70),Z2912,Z2912⟩⟩,⟨⟨(R u106 Z498 106),Z3863,Z7121,(R u106 Z498 106)⟩,⟨(R u90 Z1267 90),Z4916,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2240,(R (R Z5469 u36 36) u100 100),Z2240,Z2240⟩,⟨Z3091,Z6328,Z3091,Z3091⟩⟩,⟨⟨Z669,Z4140,Z7453,Z669⟩,⟨Z1497,Z5031,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5729 u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),Z6547,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z141,Z3521,Z6741,Z141⟩,⟨Z950,(R (R Z4570 u36 36) u100 100),Z7718,Z950⟩,⟨(R Z1892 u38 38),Z5197,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2672 u36 36),Z6002,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u24 Z359 24),Z3706,(R Z6983 u70 70),(R u24 Z359 24)⟩,⟨(R u118 Z1111 118),(R Z4796 u120 120),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨(R u106 Z2116 106),Z5350,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2958 113),Z6134,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z539 79),Z3976,Z7148,(R u79 Z539 79)⟩,⟨Z1341,Z4937,Z1341,Z1341⟩,⟨(R u106 Z2284 106),(R (R Z5598 u36 36) u100 100),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u63 Z3126 63),Z6424,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z709,Z4210,Z7581,Z709⟩,⟨Z1529,(R Z5055 u120 120),Z1529,Z1529⟩,⟨Z2499,(R (R Z5767 u36 36) u100 100),Z2499,Z2499⟩,⟨(R u63 Z3271 63),Z6574,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3345,Z6618,(R u65 Z26 65)⟩,⟨(R u79 Z750 79),(R Z4302 u120 120),(R Z7637 u92 92),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5090,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),(R Z5829 u120 120),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3591,Z6866,(R u1 Z195 1)⟩,⟨Z980,(R Z4684 u120 120),Z7776,Z980⟩,⟨(R u118 (R u102 Z1967 102) 118),Z5245,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u113 Z2739 113),(R Z6042 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3761,(R Z7019 u70 70),(R u1 Z423 1)⟩,⟨(R u24 Z1186 24),(R (R Z4849 u36 36) u100 100),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u106 Z2178 106),Z5406,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u90 Z3006 90),(R Z6246 u92 92),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z588,(R Z4038 u120 120),(R Z7337 u92 92),Z588⟩,⟨Z1401,Z4965,Z1401,Z1401⟩,⟨Z2351,(R Z5651 u120 120),Z2351,Z2351⟩,⟨(R Z3198 u54 54),(R Z6472 u92 92),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3432,Z6644,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u15 Z767 15),Z4440,(R Z7659 u92 92),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5144,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z5874,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3639,(R Z6917 u70 70),(R Z269 u38 38)⟩,⟨Z1023,Z4736,Z7818,Z1023⟩,⟨Z2025,(R (R Z5273 u36 36) u100 100),Z2025,Z2025⟩,⟨(R u63 Z2821 63),(R Z6071 u70 70),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z480 u26 26),Z3830,Z7077,(R Z480 u26 26)⟩,⟨(R u24 Z1202 24),Z4899,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2204,Z5442,Z2204,Z2204⟩,⟨(R u127 Z3063 127),Z6280,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4100,Z7389,(R u15 Z622 15)⟩,⟨Z1470,Z5007,Z1470,Z1470⟩,⟨(R u106 Z2386 106),(R Z5706 u120 120),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3237 63),Z6520,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3491,Z6690,(R u1 Z104 1)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u26 26),(R (R Z4515 u36 36) u100 100),(R Z7684 u92 92),(R (R u18 (R Z885 u17 17) 18) u26 26)⟩,⟨(R Z1787 u36 36),Z5182,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2632 113),Z5970,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3686,(R Z6970 u70 70),(R u79 Z331 79)⟩,⟨Z1072,Z4771,Z1072,Z1072⟩,⟨(R (R Z2081 u100 100) u120 120),Z5316,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u49 Z2921 49),(R Z6099 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u90 Z502 90),Z3873,Z7130,(R u90 Z502 90)⟩,⟨Z1280,Z4920,Z1280,Z1280⟩,⟨Z2249,(R Z5485 u120 120),Z2249,Z2249⟩,⟨Z3099,Z6338,Z3099,Z3099⟩⟩,⟨⟨Z680,Z4168,Z7465,Z680⟩,⟨Z1503,Z5043,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5741,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),Z6552,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3547,Z6776,(R Z165 u36 36)⟩,⟨Z961,(R (R (R Z4578 u36 36) u100 100) u120 120),Z7731,Z961⟩,⟨Z1897,Z5206,Z1897,Z1897⟩,⟨(R Z2695 u120 120),Z6008,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u24 Z367 24),Z3724,(R Z6989 u70 70),(R u24 Z367 24)⟩,⟨(R u24 Z1132 24),Z4801,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2135,Z5361,Z2135,Z2135⟩,⟨(R Z2986 u42 42),Z6140,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z550 79),Z3986,Z7154,(R u79 Z550 79)⟩,⟨Z1349,(R (R Z4942 u36 36) u100 100),Z1349,Z1349⟩,⟨Z2300,Z5607,Z2300,Z2300⟩,⟨(R u63 Z3140 63),Z6432,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4224,Z7596,(R Z719 u70 70)⟩,⟨(R u90 Z1533 90),Z5060,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2504,(R (R Z5777 u36 36) u100 100),Z2504,Z2504⟩,⟨(R u127 Z3291 127),Z6588,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3300 127),Z6602,(R u1 Z8 1)⟩,⟨(R u15 Z728 15),Z4248,Z7612,(R u15 Z728 15)⟩,⟨(R u90 Z1539 90),(R Z5070 u120 120),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2512 49),(R (R Z5782 u36 36) u100 100),(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨Z178,Z3560,(R Z6819 u92 92),Z178⟩,⟨Z969,(R (R Z4588 u36 36) u100 100),Z7748,Z969⟩,⟨(R u102 Z1906 102),(R (R Z5212 u36 36) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2700,Z6018,Z2700,Z2700⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3737,(R Z7003 u70 70),(R (R Z400 u70 70) u88 88)⟩,⟨Z1167,Z4811,Z1167,Z1167⟩,⟨(R u106 Z2167 106),Z5371,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6148,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z562,Z4004,Z7166,Z562⟩,⟨Z1366,(R Z4949 u120 120),Z1366,Z1366⟩,⟨Z2315,(R (R (R Z5614 u36 36) u100 100) u120 120),Z2315,Z2315⟩,⟨(R u127 Z3162 127),(R Z6454 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3359,Z6630,(R u65 Z31 65)⟩,⟨(R u79 Z755 79),(R (R Z4332 u36 36) u100 100),(R Z7643 u92 92),(R u79 Z755 79)⟩,⟨Z1606,Z5101,Z1606,Z1606⟩,⟨(R u113 Z2536 113),Z5856,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3613,(R Z6888 u70 70),(R u1 Z207 1)⟩,⟨(R u18 Z985 18),Z4708,Z7786,(R u18 Z985 18)⟩,⟨Z1984,(R Z5255 u120 120),Z1984,Z1984⟩,⟨(R u118 Z2788 118),(R (R Z6054 u70 70) u92 92),(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u65 Z440 65),Z3771,(R Z7027 u70 70),(R u65 Z440 65)⟩,⟨(R u24 Z1191 24),(R (R Z4862 u36 36) u100 100),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u106 Z2183 106),Z5413,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u63 Z3024 63),Z6256,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z602,Z4052,Z7355,Z602⟩,⟨Z1412,Z4987,Z1412,Z1412⟩,⟨(R (R Z2370 u38 38) u42 42),Z5661,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u118 Z3208 118),(R Z6490 u92 92),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3452,Z6660,(R u65 Z70 65)⟩,⟨(R u79 Z788 79),Z4468,(R Z7666 u92 92),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5151 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z5915,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨Z300,Z3647,(R Z6927 u70 70),Z300⟩,⟨(R Z1048 u17 17),Z4747,Z7826,(R Z1048 u17 17)⟩,⟨Z2038,Z5302,Z2038,Z2038⟩,⟨(R u127 Z2850 127),(R Z6079 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z3847,(R Z7109 u92 92),(R (R Z485 u26 26) u42 42)⟩,⟨(R (R Z1256 u17 17) u26 26),Z4906,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2223,(R (R Z5454 u36 36) u100 100),Z2223,Z2223⟩,⟨Z3080,(R Z6302 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z647 79),(R Z4110 u120 120),(R Z7427 u92 92),(R u79 Z647 79)⟩,⟨Z1481,(R (R Z5013 u36 36) u100 100),Z1481,Z1481⟩,⟨(R u106 (R u102 Z2392 102) 106),(R (R Z5713 u36 36) u100 100),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3247 63),Z6538,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3500,(R Z6721 u70 70),(R u65 Z118 65)⟩,⟨Z917,(R Z4542 u120 120),Z7706,Z917⟩,⟨(R Z1812 u100 100),Z5189,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2645,Z5990,Z2645,Z2645⟩⟩,⟨⟨(R u79 Z343 79),Z3694,(R (R Z6975 u70 70) u92 92),(R u79 Z343 79)⟩,⟨(R u24 Z1078 24),Z4784,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2105 u42 42),Z5326,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2943 113),(R Z6122 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z513 15),Z3880,Z7139,(R u15 Z513 15)⟩,⟨(R u90 Z1333 90),Z4926,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u106 Z2269 106),Z5504,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3118,Z6410,Z3118,Z3118⟩⟩,⟨⟨Z690,Z4188,Z7474,Z690⟩,⟨Z1514,(R Z5048 u120 120),Z1514,Z1514⟩,⟨Z2469,(R Z5751 u120 120),Z2469,Z2469⟩,⟨Z3264,Z6559,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3320,Z6608,(R u65 Z19 65)⟩,⟨(R u79 Z743 79),Z4270,Z7623,(R u79 Z743 79)⟩,⟨(R u90 Z1544 90),Z5077,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R (R Z5786 u36 36) u100 100) u120 120),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩⟩,⟨⟨Z188,Z3578,(R Z6828 u92 92),Z188⟩,⟨(R u18 Z973 18),Z4636,Z7753,(R u18 Z973 18)⟩,⟨(R u102 Z1951 102),Z5220,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u49 Z2719 49),Z6028,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3746,(R Z7009 u70 70),(R Z404 u88 88)⟩,⟨(R Z1177 u88 88),(R (R Z4828 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2171 106),(R (R Z5377 u36 36) u100 100),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z2997 106),Z6159,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z578,(R (R Z4012 u36 36) u100 100),Z7302,Z578⟩,⟨(R Z1388 u92 92),Z4955,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2338,Z5631,Z2338,Z2338⟩,⟨(R u127 Z3166 127),(R Z6460 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3378,Z6634,(R u1 Z36 1)⟩,⟨(R u15 Z760 15),Z4356,(R Z7648 u92 92),(R u15 Z760 15)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5125,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2540 113),(R Z5863 u120 120),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3618,(R Z6892 u70 70),(R u65 Z237 65)⟩,⟨Z1006,Z4720,Z7799,Z1006⟩,⟨Z2001,Z5264,Z2001,Z2001⟩,⟨(R u118 (R u102 Z2798 102) 118),(R Z6062 u70 70),(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩⟩,⟨⟨(R u65 Z449 65),Z3794,Z7060,(R u65 Z449 65)⟩,⟨(R u24 Z1195 24),(R (R Z4866 u36 36) u100 100),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u106 Z2187 106),Z5417,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3049 127),Z6266,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z613,Z4076,Z7372,Z613⟩,⟨(R Z1418 u26 26),Z4991,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2377,(R (R Z5670 u36 36) u100 100),Z2377,Z2377⟩,⟨(R u118 Z3217 118),Z6496,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3460,Z6672,(R u1 Z90 1)⟩,⟨(R u79 Z792 79),Z4496,(R Z7670 u92 92),(R u79 Z792 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5155 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2597 49),Z5942,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3663,(R Z6939 u70 70),(R u15 Z309 15)⟩,⟨Z1057,Z4755,Z7843,Z1057⟩,⟨(R (R Z2051 u36 36) u38 38),Z5308,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u24 Z2869 24),(R Z6084 u70 70),(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R u106 Z492 106),Z3858,(R Z7113 u92 92),(R u106 Z492 106)⟩,⟨(R u90 Z1262 90),(R (R Z4911 u36 36) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2236,Z5463,Z2236,Z2236⟩,⟨Z3086,Z6314,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z658 79),Z4124,Z7445,(R u79 Z658 79)⟩,⟨Z1494,(R (R Z5019 u36 36) u100 100),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5726,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3251 127),Z6542,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3506,(R Z6727 u70 70),(R u65 Z129 65)⟩,⟨(R Z941 u17 17),(R (R Z4558 u36 36) u100 100),Z7714,(R Z941 u17 17)⟩,⟨Z1817,Z5193,Z1817,Z1817⟩,⟨Z2669,Z5996,Z2669,Z2669⟩⟩,⟨⟨Z353,Z3701,(R (R Z6979 u70 70) u92 92),Z353⟩,⟨(R u24 (R u18 Z1087 18) 24),(R (R Z4789 u36 36) u100 100),(R u24 (R u18 Z1087 18) 24),(R u24 (R u18 Z1087 18) 24)⟩,⟨(R u106 Z2112 106),Z5344,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2953 113),Z6130,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3884,Z7145,(R u15 Z524 15)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z4934 u120 120),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2278,(R (R Z5588 u36 36) u100 100),Z2278,Z2278⟩,⟨(R Z3122 u92 92),Z6420,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z694,Z4196,(R Z7571 u92 92),Z694⟩,⟨(R Z1526 u26 26),Z5052,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨Z2478,(R (R Z5764 u36 36) u100 100),Z2478,Z2478⟩,⟨(R u63 Z3268 63),Z6568,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,Z6612,(R u65 Z23 65)⟩,⟨(R u79 Z747 79),Z4292,(R Z7633 u92 92),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5085 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),Z5826,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R Z192 u100 100),Z3585,Z6849,(R Z192 u100 100)⟩,⟨(R u24 Z977 24),Z4648,Z7770,(R u24 Z977 24)⟩,⟨(R u102 Z1961 102),(R (R Z5237 u36 36) u100 100),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6038 u70 70),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3758,(R Z7016 u70 70),(R u1 Z414 1)⟩,⟨(R u24 Z1183 24),Z4837,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u106 Z2175 106),(R (R Z5381 u36 36) u100 100),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u106 Z3003 106),Z6234,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z585,Z4032,(R Z7334 u92 92),Z585⟩,⟨Z1393,Z4962,Z1393,Z1393⟩,⟨Z2345,(R Z5647 u120 120),Z2345,Z2345⟩,⟨Z3184,(R Z6466 u92 92),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3417,Z6640,(R u1 Z40 1)⟩,⟨(R u15 Z764 15),Z4424,(R Z7654 u92 92),(R u15 Z764 15)⟩,⟨Z1659,Z5136,Z1659,Z1659⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z5870 u120 120),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩⟩,⟨⟨Z249,Z3633,(R Z6896 u70 70),Z249⟩,⟨(R (R Z1020 u82 82) u92 92),Z4733,Z7807,(R (R Z1020 u82 82) u92 92)⟩,⟨Z2010,(R (R Z5269 u36 36) u100 100),Z2010,Z2010⟩,⟨(R u63 Z2814 63),(R Z6067 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z459,Z3808,Z7071,Z459⟩,⟨(R u24 Z1199 24),Z4890,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2197,Z5435,Z2197,Z2197⟩,⟨(R u127 Z3057 127),Z6274,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4084 u36 36) u100 100),Z7379,(R Z617 u92 92)⟩,⟨Z1464,Z5001,Z1464,Z1464⟩,⟨(R u102 Z2382 102),Z5703,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u118 Z3223 118),Z6507,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3467,Z6680,(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4508,(R Z7678 u92 92),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5170,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2622 113),Z5958,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3670,(R (R Z6959 u70 70) u92 92),(R u15 Z318 15)⟩,⟨Z1069,(R Z4765 u120 120),Z1069,Z1069⟩,⟨(R u102 Z2060 102),Z5312,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u49 Z2914 49),(R Z6091 u70 70),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u90 Z499 90),Z3864,Z7122,(R u90 Z499 90)⟩,⟨(R u90 Z1268 90),Z4917,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2241,(R (R (R Z5470 u36 36) u100 100) u120 120),Z2241,Z2241⟩,⟨Z3092,Z6330,Z3092,Z3092⟩⟩,⟨⟨Z671,Z4144,Z7456,Z671⟩,⟨Z1499,Z5032,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5731,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3255 127),Z6548,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z146,Z3524,(R Z6767 u92 92),Z146⟩,⟨Z951,(R (R Z4572 u36 36) u100 100),Z7723,Z951⟩,⟨(R Z1893 u38 38),(R (R Z5198 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2682,Z6003,Z2682,Z2682⟩⟩,⟨⟨Z364,Z3716,(R Z6984 u70 70),Z364⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z4797,(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R u106 Z2119 106),Z5352,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z2961,Z6136,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z543 79),Z3978,Z7151,(R u79 Z543 79)⟩,⟨Z1343,Z4939,Z1343,Z1343⟩,⟨Z2287,Z5604,Z2287,Z2287⟩,⟨(R u63 Z3127 63),Z6426,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z710,Z4212,Z7583,Z710⟩,⟨Z1530,Z5056,Z1530,Z1530⟩,⟨Z2501,(R (R Z5774 u36 36) u100 100),Z2501,Z2501⟩,⟨(R u63 Z3272 63),Z6576,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,Z6620,(R u65 Z27 65)⟩,⟨(R u79 Z751 79),Z4320,(R Z7638 u92 92),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5091,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2532 113),(R Z5832 u120 120),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3593,Z6868,(R u1 Z199 1)⟩,⟨(R u24 (R u18 Z981 18) 24),Z4688,Z7777,(R u24 (R u18 Z981 18) 24)⟩,⟨(R u102 (R Z1972 u70 70) 102),Z5246,(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R u113 Z2743 113),(R Z6043 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3762,(R Z7021 u70 70),(R u1 Z424 1)⟩,⟨(R u24 Z1187 24),(R Z4856 u120 120),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u106 Z2179 106),Z5408,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z6248 u92 92),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨Z590,(R Z4040 u120 120),(R Z7338 u92 92),Z590⟩,⟨Z1402,Z4979,Z1402,Z1402⟩,⟨Z2352,(R (R Z5653 u36 36) u100 100),Z2352,Z2352⟩,⟨(R Z3199 u54 54),(R Z6474 u92 92),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3434,Z6651,(R u1 Z44 1)⟩,⟨(R u15 Z768 15),Z4452,(R Z7660 u92 92),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5145 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z5882,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R Z270 u38 38),Z3641,(R (R Z6920 u70 70) u92 92),(R Z270 u38 38)⟩,⟨Z1025,Z4738,Z7819,Z1025⟩,⟨Z2027,(R (R (R Z5274 u36 36) u100 100) u120 120),Z2027,Z2027⟩,⟨(R u63 Z2826 63),(R Z6072 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z481 u42 42),Z3832,Z7078,(R Z481 u42 42)⟩,⟨(R u24 Z1203 24),(R Z4901 u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2210,Z5443,Z2210,Z2210⟩,⟨Z3068,Z6290,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z632 15),Z4102,Z7391,(R u15 Z632 15)⟩,⟨Z1471,Z5008,Z1471,Z1471⟩,⟨(R u106 Z2387 106),Z5707,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3238 63),Z6522,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z113,Z3493,Z6692,Z113⟩,⟨(R (R u18 (R Z886 u17 17) 18) u26 26),(R (R Z4516 u36 36) u100 100),Z7690,(R (R u18 (R Z886 u17 17) 18) u26 26)⟩,⟨(R Z1788 u36 36),Z5183,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2633 113),Z5978,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3688,(R (R Z6971 u70 70) u92 92),(R u79 Z334 79)⟩,⟨Z1074,Z4773,Z1074,Z1074⟩,⟨Z2083,(R (R Z5317 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u49 Z2926 49),(R Z6100 u70 70),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u106 Z503 106),Z3874,Z7132,(R u106 Z503 106)⟩,⟨Z1287,Z4921,Z1287,Z1287⟩,⟨Z2252,Z5495,Z2252,Z2252⟩,⟨Z3105,Z6340,Z3105,Z3105⟩⟩,⟨⟨Z682,Z4172,Z7467,Z682⟩,⟨Z1504,(R Z5044 u120 120),Z1504,Z1504⟩,⟨Z2454,(R Z5747 u120 120),Z2454,Z2454⟩,⟨(R u127 Z3259 127),Z6554,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3553,(R Z6781 u92 92),(R Z167 u36 36)⟩,⟨Z964,(R (R (R Z4579 u36 36) u100 100) u120 120),Z7734,Z964⟩,⟨(R u102 Z1899 102),Z5207,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6010,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R u24 Z369 24),Z3727,(R Z6994 u70 70),(R u24 Z369 24)⟩,⟨(R u24 Z1135 24),Z4802,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u106 Z2163 106),(R (R Z5363 u36 36) u100 100),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z2987 u26 26),Z6141,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z551 79),Z3992,Z7157,(R u79 Z551 79)⟩,⟨Z1350,Z4944,Z1350,Z1350⟩,⟨Z2302,(R (R Z5609 u36 36) u100 100),Z2302,Z2302⟩,⟨(R u127 Z3151 127),Z6436,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z720,Z4236,Z7598,Z720⟩,⟨Z1534,Z5061,Z1534,Z1534⟩,⟨Z2505,(R (R Z5778 u36 36) u100 100),Z2505,Z2505⟩,⟨(R u127 Z3293 127),Z6590,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38124 ok38124)
