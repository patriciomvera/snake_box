import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s38693 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326229) (lf 111058459811914) (lf 57349)) (node (lf 10537361549) (lf 98966985769012) (lf 7305793448880598712356) (lf 10537361549)) (node (lf 12550840477) (lf 1008892084881031196) (lf 12550840477) (lf 12550840477)) (node (lf 1892455) (lf 107764958093380) (lf 1892455) (lf 1892455))) (node (node (lf 1677860873) (lf 3195211) (lf 7748380183268449107976) (lf 1677860873)) (node (lf 55528357437477) (lf 1117005968225271886) (lf 7231952437086679138354) (lf 55528357437477)) (node (lf 50032947060747) (lf 1008919572671741992) (lf 50032947060747) (lf 50032947060747)) (node (lf 1957999) (lf 990868890211549196) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 3424633) (lf 7748371178268217606156) (lf 11745222791)) (node (lf 1351104630041640972) (lf 8265105194513416765456) (lf 8707809066472044118084) (lf 1351104630041640972)) (node (lf 14765670596) (lf 1135030259721961516) (lf 14765670596) (lf 14765670596)) (node (lf 8121147447) (lf 1004418176631062564) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910023) (lf 89620667007004) (lf 8560036929110215540756) (lf 1677910023)) (node (lf 1499191) (lf 1134990677303099416) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441861148) (lf 117653516156992) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1007727) (lf 990889780932476978) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1597575) (lf 3260709) (lf 122610311397468) (lf 1597575)) (node (lf 221207) (lf 1008913531129298998) (lf 8707908128071660404772) (lf 221207)) (node (lf 1564855) (lf 9150666010240467468316) (lf 1564855) (lf 1564855)) (node (lf 7584161893) (lf 882810539452432392) (lf 7584161893) (lf 7584161893))) (node (node (lf 2885804043) (lf 3277139) (lf 7748434226463977652232) (lf 2885804043)) (node (lf 30239321546759) (lf 1117015863829921888) (lf 891810590539431986) (lf 30239321546759)) (node (lf 42336231399437) (lf 1135039055815114792) (lf 42336231399437) (lf 42336231399437)) (node (lf 70926084186217) (lf 860280997248581652) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731940489) (lf 3506559) (lf 6789203536828359393292) (lf 9731940489)) (node (lf 16174669969) (lf 8264843990133075312664) (lf 1062958371496099910) (lf 16174669969)) (node (lf 1108007568553951382) (lf 9150404814656219037748) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528306077753) (lf 1004400584578973734) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13745439023113) (lf 1135014318951071772) (lf 8560117993903508357140) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 8265123213309972791320) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 1135030259721961536) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 1004423675531460664) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630683653) (lf 3162419) (lf 7305541231908302716936) (lf 4630683653)) (node (lf 1564823) (lf 117658683621440) (lf 8560181054193896308774) (lf 1564823)) (node (lf 11953940561512599404548) (lf 1008901980485435432) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315742795) (lf 1062924286098661384) (lf 7315742795) (lf 7315742795))) (node (node (lf 24740957888523) (lf 3293533) (lf 7453376393276635529224) (lf 24740957888523)) (node (lf 31338833174565) (lf 9150287701274697891856) (lf 8707746009480191049784) (lf 31338833174565)) (node (lf 16040714443) (lf 100059853537324) (lf 16040714443) (lf 16040714443)) (node (lf 17248952557) (lf 1004413777510744084) (lf 17248952557) (lf 17248952557))) (node (node (lf 14161191059) (lf 963877532305375248) (lf 8117450174931155845132) (lf 14161191059)) (node (lf 100617462112403) (lf 819738698689380376) (lf 100617462112403) (lf 100617462112403)) (node (lf 67626072694859) (lf 8265105214304626065460) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615675) (lf 1044940128051331110) (lf 8389615675) (lf 8389615675))) (node (node (lf 6789122479188201341064) (lf 100060054863916) (lf 6567788577942053109796) (lf 6789122479188201341064)) (node (lf 66524816023605) (lf 1116978477548240924) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925349) (lf 1080987063388209228) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 1004423676336767044) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2617368583) (lf 3473729) (lf 8707529810309797806088) (lf 2617368583)) (node (lf 15100813469) (lf 117653516156963) (lf 8560118005998136262698) (lf 15100813469)) (node (lf 1035941177349128326) (lf 5100797992) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129722662957) (lf 765688908842614796) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 85771370446980) (lf 3244397) (lf 1044909888126124040) (lf 85771370446980)) (node (lf 90067113590792198824411146) (lf 810727102059282448) (lf 945857084602859576) (lf 90067113590792198824411146)) (node (lf 50033618214931) (lf 123151745384492) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880243) (lf 1004396186398179364) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268876947) (lf 837759151089598488) (lf 945832895347048460) (lf 10268876947)) (node (lf 31339638464533) (lf 9150395792063801491480) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029675162) (lf 1116992771199696950) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227619436) (lf 990885382885965866) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14698111123) (lf 819750800632234030) (lf 6789203550022498926628) (lf 14698111123)) (node (lf 1531963) (lf 8264952078723155656732) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 8855446079352376918102) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 1044943978019749958) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 90119) (lf 3473693) (lf 1044950569250971730) (lf 90119)) (node (lf 10805813397) (lf 1008905283517022260) (lf 8707745998485074772004) (lf 10805813397)) (node (lf 12483723420) (lf 9150512887853136592924) (lf 12483723420) (lf 12483723420)) (node (lf 6912794663) (lf 666607515869544456) (lf 6912794663) (lf 6912794663))) (node (node (lf 84122371432583) (lf 3342667) (lf 747672312719130632) (lf 84122371432583)) (node (lf 88255274378863047984037892) (lf 1008923977362178134) (lf 828760195756130354) (lf 88255274378863047984037892)) (node (lf 99740291179273090748661770) (lf 1008923970718318632) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449731119) (lf 1044957718492545036) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 3219847) (lf 738667312487628812) (lf 1187857)) (node (lf 1433647) (lf 8265123208911926280208) (lf 8707908145663846449220) (lf 1433647)) (node (lf 14765555860) (lf 6715425586424339398702) (lf 14765555860) (lf 14765555860)) (node (lf 16712130791) (lf 1044940127917113380) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 89620667170844) (lf 765693308298412052) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 1008889885857775640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353243) (lf 136347495530560) (lf 16980353243) (lf 16980353243)) (node (lf 115457138689183988937637950) (lf 1062972119552196658) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1335443) (lf 3424553) (lf 127551134302303) (lf 1335443)) (node (lf 778255) (lf 927843788759089210) (lf 7231925408891845099558) (lf 778255)) (node (lf 11806492703664705568800) (lf 102258474057768) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8121032745) (lf 891787499385962504) (lf 8121032745) (lf 8121032745))) (node (node (lf 10403029131) (lf 3539287) (lf 801715508247674888) (lf 10403029131)) (node (lf 56628003266567) (lf 1135043458626453624) (lf 909824989048946738) (lf 56628003266567)) (node (lf 59929625468997) (lf 837765192095219756) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657395039200723052) (lf 801722103908155412) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1319057) (lf 734172510832263184) (lf 801717707270930444) (lf 1319057)) (node (lf 16107552912) (lf 83565836828696) (lf 8560280153176907939914) (lf 16107552912)) (node (lf 8120967255) (lf 927840484519837748) (lf 8120967255) (lf 8120967255)) (node (lf 136905775456441) (lf 882796792805621798) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1677893641) (lf 13086752808) (lf 882786898610257940) (lf 1677893641)) (node (lf 35737953558581) (lf 8855446045267516456984) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827023) (lf 963883575726948428) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 1062950674377728056) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 8559919828922833928200) (lf 11074084997)) (node (lf 2214830105) (lf 123151745286179) (lf 8560235097389424853030) (lf 2214830105)) (node (lf 5839118407) (lf 963869282075574312) (lf 5839118407) (lf 5839118407)) (node (lf 16040960235) (lf 74774576095240) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217707533) (lf 3408225) (lf 891787500795248648) (lf 42334217707533)) (node (lf 57728185999399) (lf 79169937801232) (lf 8117459206319666413624) (lf 57728185999399)) (node (lf 8781650092016033906830) (lf 1116992771199516716) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974505) (lf 1004423673115541524) (lf 1974505) (lf 1974505))) (node (node (lf 14161240211) (lf 1008913528579162128) (lf 7453376395475658784780) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 981868287690637336) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104576584825608357357895706) (lf 8855446060660679245876) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 1062972118746890278) (lf 16980599003) (lf 16980599003))) (node (node (lf 828750302635278472) (lf 13086752812) (lf 8117315080136474017828) (lf 828750302635278472)) (node (lf 35737953443865) (lf 85766202294300) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925351) (lf 1135039055815114828) (lf 1925351) (lf 1925351)) (node (lf 1157563659344281824) (lf 1062957277017636932) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 6567779555349635563528) (lf 10134560903)) (node (lf 1008894837687255184) (lf 123158389325900) (lf 7453367404769078444074) (lf 1008894837687255184)) (node (lf 7047012421) (lf 123151745286184) (lf 7047012421) (lf 7047012421)) (node (lf 68726792233005) (lf 828739303625916428) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3154255887) (lf 3285391) (lf 7231790286609372577804) (lf 3154255887)) (node (lf 102816082649227) (lf 9150395787665754980368) (lf 8707908139066776682552) (lf 102816082649227)) (node (lf 12470512451469747699730) (lf 981897974504865836) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727597867123) (lf 828752497765449764) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 86321931657349) (lf 107212584878104) (lf 1044912087149379596) (lf 86321931657349)) (node (lf 11363716797751741530132) (lf 7896026202248525037592) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53332555817037) (lf 9150593966940080570422) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105067180253) (lf 1062972119015325738) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8043618171440365453450) (lf 95668450983982) (lf 7748434241857140441124) (lf 8043618171440365453450)) (node (lf 11585104751532957843482) (lf 9150404801462079504412) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315693637) (lf 9298276023513268551766) (lf 7315693637) (lf 7315693637)) (node (lf 3260685) (lf 1062972120894373958) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 115456506323026) (lf 1106053)) (node (lf 10537312397) (lf 837769597188259894) (lf 891802893958037540) (lf 10537312397)) (node (lf 138550948823196) (lf 9150548916650155622428) (lf 138550948823196) (lf 138550948823196)) (node (lf 15638257831) (lf 860277697908342792) (lf 15638257831) (lf 15638257831))) (node (node (lf 79174032212100) (lf 3359055) (lf 7305676339897124077576) (lf 79174032212100)) (node (lf 98967120789636) (lf 1008926169741606947) (lf 8117450195821876772914) (lf 98967120789636)) (node (lf 120410416439435) (lf 1008926169741606952) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194287) (lf 105012756643852) (lf 16175194287) (lf 16175194287))) (node (node (lf 1224996691971784716) (lf 3473789) (lf 7305658327697637818380) (lf 1224996691971784716)) (node (lf 11745452199) (lf 9298167898639304491024) (lf 8560199086184591867974) (lf 11745452199)) (node (lf 5839151127) (lf 8264979110216524578862) (lf 5839151127) (lf 5839151127)) (node (lf 16577880247) (lf 1062939679261450276) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429659287) (lf 107212853313564) (lf 7453286327881157722132) (lf 14429659287)) (node (lf 135802102669491) (lf 7896134288639582126104) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101304989) (lf 1080981565829988416) (lf 15101304989) (lf 15101304989)) (node (lf 2105567) (lf 882810542673657912) (lf 2105567) (lf 2105567)))) (node (node (node (lf 872488965) (lf 3309867) (lf 129757338304620) (lf 872488965)) (node (lf 1319055) (lf 1008913531397734458) (lf 8117396146029278461990) (lf 1319055)) (node (lf 581699) (lf 123151745122344) (lf 581699) (lf 581699)) (node (lf 1117024664621465828) (lf 945860934235734024) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13624270987) (lf 3391835) (lf 8560117987306438590472) (lf 13624270987)) (node (lf 100617059360903) (lf 684626313297985552) (lf 990889782341763122) (lf 100617059360903)) (node (lf 12249124496039062568972) (lf 819754091852234796) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175194349) (lf 882810540257738772) (lf 16175194349) (lf 16175194349))) (node (node (lf 3422724115) (lf 878297594512916496) (lf 7748461250260765179916) (lf 3422724115)) (node (lf 32439284441139) (lf 83567984312344) (lf 1062960570519355466) (lf 32439284441139)) (node (lf 8120885273) (lf 1116991671687970868) (lf 8120885273) (lf 8120885273)) (node (lf 140754200477880) (lf 909832139229970470) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 84626873552489231146975240) (lf 119857706909736) (lf 8707773011286746021908) (lf 84626873552489231146975240)) (node (lf 35737953558569) (lf 85764860084252) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101304993) (lf 1008923970718318668) (lf 15101304993) (lf 15101304993)) (node (lf 8658034801) (lf 1004411581708681284) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 6124985639985762959368) (lf 13221601413)) (node (lf 2214797329) (lf 131952334995520) (lf 6789203553321033809962) (lf 2214797329)) (node (lf 56630687948871) (lf 100059853537320) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943819) (lf 1004384090159480844) (lf 16040943819) (lf 16040943819))) (node (node (lf 81000834017446539126980612) (lf 3539297) (lf 8707773004689676255240) (lf 81000834017446539126980612)) (node (lf 57727112224777) (lf 1116971880478474256) (lf 7748542339243313807416) (lf 57727112224777)) (node (lf 16175079569) (lf 117653516058668) (lf 16175079569) (lf 16175079569)) (node (lf 8255348851) (lf 1062930883168428052) (lf 8255348851) (lf 8255348851))) (node (node (lf 29139004497941) (lf 1134996725959720976) (lf 891789699818504204) (lf 29139004497941)) (node (lf 8929061901273685835922) (lf 1134990677302935576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439131) (lf 9298276004821570879540) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250203) (lf 860285396771553322) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959660571) (lf 119857706909740) (lf 6567806592340562624548) (lf 3959660571)) (node (lf 101717107974297) (lf 981870486713892892) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990891) (lf 9150548944137946316878) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 107759924928580) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 7453223270889304653832) (lf 13355835527)) (node (lf 417827) (lf 136352529055820) (lf 8560181056392919564330) (lf 417827)) (node (lf 7047012361) (lf 113254932774952) (lf 7047012361) (lf 7047012361)) (node (lf 139104396091627) (lf 891789698409218060) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301723143) (lf 3506545) (lf 8707529812508821061644) (lf 5301723143)) (node (lf 1053944579064422562) (lf 8264979093723850162192) (lf 8560181070686570725444) (lf 1053944579064422562)) (node (lf 14430134419) (lf 1080981565829988396) (lf 14430134419) (lf 14430134419)) (node (lf 112434676557187077582389300) (lf 891817740586237988) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10268876933) (lf 981891931351760920) (lf 6789140490831622602772) (lf 10268876933)) (node (lf 12148170917) (lf 837753098675372056) (lf 12148170917) (lf 12148170917)) (node (lf 51133398229021) (lf 8265069188806141919290) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249050861) (lf 882810542271004722) (lf 17249050861) (lf 17249050861))) (node (node (lf 51129237020685) (lf 981880387217866798) (lf 7231952429390097743908) (lf 51129237020685)) (node (lf 12550758555) (lf 981870486714056732) (lf 12550758555) (lf 12550758555)) (node (lf 6778560549) (lf 9298239996915272777818) (lf 6778560549) (lf 6778560549)) (node (lf 3408145) (lf 1004418179181199434) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 1044957723861254236) (lf 1597573)) (node (lf 8117288054694580748428) (lf 927841589735833654) (lf 8707809048879858073636) (lf 8117288054694580748428)) (node (lf 516155) (lf 9298140883638609985564) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 1004393985495842824) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 3539279) (lf 8707628889501600137224) (lf 1138699)) (node (lf 1026919682161262724) (lf 1117012567442522202) (lf 7453376416366379712562) (lf 1026919682161262724)) (node (lf 1053962173196812426) (lf 1080987063388209192) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040714415) (lf 1004392886789505044) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956873) (lf 3383707) (lf 7305676342096147333132) (lf 9731956873)) (node (lf 16040452263) (lf 702645109048705048) (lf 8707809067571555745862) (lf 16040452263)) (node (lf 135804116164759) (lf 9150593962542034059310) (lf 135804116164759) (lf 135804116164759)) (node (lf 9150697582724241866934) (lf 122606553301028) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642887) (lf 1008913529384468508) (lf 7231952420594004721684) (lf 14429642887)) (node (lf 100617327796375) (lf 8043744270026546003992) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 1080983764853276736) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 909828286174543928) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409392645) (lf 3522861) (lf 6272523563778688778248) (lf 1409392645)) (node (lf 1269903) (lf 10939367488) (lf 7305793449980110340134) (lf 1269903)) (node (lf 1630403) (lf 810743593928343592) (lf 1630403) (lf 1630403)) (node (lf 136355549880550) (lf 1044940126038065160) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 7453367386077380771848) (lf 7453250302387237781643)) (node (lf 1035927981531652258) (lf 6641530507245635469328) (lf 7453367412465659838520) (lf 1035927981531652258)) (node (lf 61028197556239) (lf 963869282075574316) (lf 61028197556239) (lf 61028197556239)) (node (lf 141303419347177) (lf 891794096455729172) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5570453523) (lf 89619861962768) (lf 828739305035202572) (lf 5570453523)) (node (lf 63225878470707) (lf 1080947480969150488) (lf 1062977063193772136) (lf 63225878470707)) (node (lf 991257) (lf 1116991671688069172) (lf 991257) (lf 991257)) (node (lf 2056315) (lf 1004418176765280294) (lf 2056315) (lf 2056315))) (node (node (lf 88520954912905) (lf 95668450738220) (lf 8707908119275567382548) (lf 88520954912905)) (node (lf 66524279136297) (lf 963856087935942684) (lf 66524279136297) (lf 66524279136297)) (node (lf 942183) (lf 1008926169741606988) (lf 942183) (lf 942183)) (node (lf 8657969217) (lf 945863686705791044) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 7305577260705321746440) (lf 7231862348606289805445)) (node (lf 6509830161) (lf 138549404860480) (lf 7305739408983605051434) (lf 6509830161)) (node (lf 127008023109831) (lf 1080963973643681832) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 860278797688422412) (lf 15772246187) (lf 15772246187))) (node (node (lf 702640716170477700) (lf 3309923) (lf 8560280116893024223240) (lf 702640716170477700)) (node (lf 1400875) (lf 79169937834000) (lf 909828287583830072) (lf 1400875)) (node (lf 131956429406352) (lf 138546787123244) (lf 131956429406352) (lf 131956429406352)) (node (lf 7986896947) (lf 860278799299035172) (lf 7986896947) (lf 7986896947))) (node (node (lf 10182836931262867980292) (lf 783715955561054232) (lf 8707773006888699510796) (lf 10182836931262867980292)) (node (lf 64325255864371) (lf 810731500911099928) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410684874907) (lf 1008906378532094006) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 882798991828877354) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 136350381572140) (lf 7748398213060121411620) (lf 10537361547)) (node (lf 101717040857240) (lf 1134992876326191132) (lf 101717040857240) (lf 101717040857240)) (node (lf 1990819) (lf 8265123247394833252438) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 945864779774967878) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7305658333200028598407) (lf 3293511) (lf 8707601867903835865096) (lf 7305658333200028598407)) (node (lf 1466531) (lf 981897979403911246) (lf 8707773023381373927466) (lf 1466531)) (node (lf 860169) (lf 131948912148520) (lf 860169) (lf 860169)) (node (lf 131957302051044) (lf 1004413776973873164) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 11745239183) (lf 3309941) (lf 6789140486433576091660) (lf 11745239183)) (node (lf 24741897609229) (lf 963849490866470928) (lf 8117477227315245695044) (lf 24741897609229)) (node (lf 14832787653) (lf 1080983764853276716) (lf 14832787653) (lf 14832787653)) (node (lf 13724936103172250566708) (lf 909817291058266148) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12147990677) (lf 1116982327987077144) (lf 8707601874500905631764) (lf 12147990677)) (node (lf 12416622741) (lf 981868287690801176) (lf 12416622741) (lf 12416622741)) (node (lf 68725987057693) (lf 8855446063959214129210) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056891) (lf 1004411580500721714) (lf 1056891) (lf 1056891))) (node (node (lf 10478164980977407000588) (lf 1080959579020197934) (lf 8117396144929766834212) (lf 10478164980977407000588)) (node (lf 138001260109995) (lf 1134992876326354972) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906676933) (lf 9298276029010826690656) (lf 15906676933) (lf 15906676933)) (node (lf 3522833) (lf 1044946171204460618) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 90117) (lf 3424537) (lf 122609103437898) (lf 90117)) (node (lf 121506572230797) (lf 107214463828020) (lf 7453367401470543560740) (lf 121506572230797)) (node (lf 16980074677) (lf 1080949679992700956) (lf 16980074677) (lf 16980074677)) (node (lf 7047274567) (lf 12818743391) (lf 7047274567) (lf 7047274567))) (node (node (lf 2751602697) (lf 3244363) (lf 8117315064743311228936) (lf 2751602697)) (node (lf 29139809902597) (lf 1117005970372755534) (lf 7305739413381651562546) (lf 29139809902597)) (node (lf 58829979639883) (lf 1080977167783411752) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 1004423672578670604) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 3449251) (lf 8117306059743079727116) (lf 13892706439)) (node (lf 1351139264859291684) (lf 8855401004873196158992) (lf 945863681672626244) (lf 1351139264859291684)) (node (lf 14765670548) (lf 1117024657037197356) (lf 14765670548) (lf 14765670548)) (node (lf 7986798679) (lf 990896932388569124) (lf 7986798679) (lf 7986798679))) (node (node (lf 3691192343) (lf 783715955829489692) (lf 747678909788897300) (lf 3691192343)) (node (lf 31339772796967) (lf 927825091357147160) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101305051) (lf 119852807848000) (lf 15101305051) (lf 15101305051)) (node (lf 974959) (lf 1004423675128807474) (lf 974959) (lf 974959)))) (node (node (node (lf 1204363) (lf 3309861) (lf 1062977062656868447) (lf 1204363)) (node (lf 221199) (lf 1116999922186387510) (lf 1044925281288912932) (lf 221199)) (node (lf 1564847) (lf 95660598984744) (lf 1564847) (lf 1564847)) (node (lf 8121098345) (lf 882780300131205128) (lf 8121098345) (lf 8121098345))) (node (node (lf 2885902347) (lf 3293523) (lf 8117369107938839773192) (lf 2885902347)) (node (lf 56628540153895) (lf 1117015865977405536) (lf 7748542335944778924082) (lf 56628540153895)) (node (lf 59929625469003) (lf 1135043453861691432) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132323242088) (lf 765693306889125908) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10805715085) (lf 3539327) (lf 7231925394598193938444) (lf 10805715085)) (node (lf 1425552) (lf 8855139800492854706200) (lf 8560235117180634153034) (lf 1425552)) (node (lf 1108007568553853078) (lf 8264979113515059462196) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131065) (lf 860288695038050342) (lf 8121131065) (lf 8121131065))) (node (node (lf 1677910037) (lf 10939105320) (lf 8707691946493453205524) (lf 1677910037)) (node (lf 9076653869361651826838) (lf 8855419023669752184856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 1117024657037197376) (lf 1843423) (lf 1843423)) (node (lf 1958079) (lf 1044940129259290680) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630814725) (lf 3309875) (lf 7453115184498247565320) (lf 4630814725)) (node (lf 1826967) (lf 117660831105088) (lf 8707755006783841157158) (lf 1826967)) (node (lf 15369543813) (lf 819754091852234792) (lf 15369543813) (lf 15369543813)) (node (lf 7315742763) (lf 1062972116733624328) (lf 7315742763) (lf 7315742763))) (node (node (lf 42333143932939) (lf 3342685) (lf 7748524298456525225992) (lf 42333143932939)) (node (lf 22542605918217) (lf 79167790317584) (lf 882806689819557944) (lf 22542605918217)) (node (lf 13893197967) (lf 963870381587218476) (lf 13893197967) (lf 13893197967)) (node (lf 1974509) (lf 945837291984273428) (lf 1974509) (lf 1974509))) (node (node (lf 12013723795) (lf 981874338628845584) (lf 8560172032700990390284) (lf 12013723795)) (node (lf 133602945179827) (lf 83567179038744) (lf 133602945179827) (lf 133602945179827)) (node (lf 104576584825608357357961290) (lf 9150548929844295155764) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8255135803) (lf 1044957720237375526) (lf 8255135803) (lf 8255135803))) (node (node (lf 720660063086346376) (lf 102259078152236) (lf 6789149506826970382372) (lf 720660063086346376)) (node (lf 31339638497305) (lf 1134992876326158364) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990885) (lf 1117015860944044108) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 1044942878508122180) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4765048839) (lf 3506497) (lf 666607519426314248) (lf 4765048839)) (node (lf 10805780625) (lf 117660831105100) (lf 8707691958588081111082) (lf 10805780625)) (node (lf 1035945575395639430) (lf 113254932676648) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930637) (lf 1004396184787566604) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 85771571798148) (lf 3260781) (lf 1062924286635638792) (lf 85771571798148)) (node (lf 90068884478223274941366282) (lf 810727102864588816) (lf 8560280143281303289912) (lf 90068884478223274941366282)) (node (lf 63228026183699) (lf 131948912148524) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846315731) (lf 860285396368900132) (lf 16846315731) (lf 16846315731))) (node (node (lf 99516339626131) (lf 89620398735384) (lf 8560280119092047478796) (lf 99516339626131)) (node (lf 64325255864357) (lf 9297969744653746339864) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956933029609626) (lf 9150548930943806783542) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227619420) (lf 1004423674591936554) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12550627467) (lf 837765199141748782) (lf 7231925407792333471780) (lf 12550627467)) (node (lf 32439015923739) (lf 9150395794262824747036) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258181) (lf 9150593984532266614870) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 1044943972181205062) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155655) (lf 3490077) (lf 1044957723190165586) (lf 155655)) (node (lf 10805813389) (lf 1008913530995081268) (lf 882795694703280164) (lf 10805813389)) (node (lf 16912957620) (lf 8043744272225569259548) (lf 16912957620) (lf 16912957620)) (node (lf 16040927463) (lf 860268901815189512) (lf 16040927463) (lf 16040927463))) (node (node (lf 84122371432581) (lf 3375437) (lf 6567806576947399835656) (lf 84122371432581)) (node (lf 88255274414891845003001860) (lf 1080981571400237142) (lf 7305793456577180106802) (lf 88255274414891845003001860)) (node (lf 99740291233316286277107722) (lf 1080981565829988392) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194347) (lf 1062954524816015372) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035172900632860393480) (lf 3375485) (lf 6272640659568023879692) (lf 10035172900632860393480)) (node (lf 25841409253391) (lf 8855419019271705673744) (lf 1044942873474957380) (lf 25841409253391)) (node (lf 1761367) (lf 8264952088618760306734) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 1044925280483532836) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893331) (lf 107212853215260) (lf 6789203541226405904404) (lf 10268893331)) (node (lf 93696104730989123407757334) (lf 1080947480969445400) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853149) (lf 138546787221568) (lf 14832853149) (lf 14832853149)) (node (lf 2105595) (lf 105015306780722) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597587) (lf 3506473) (lf 127558315049064) (lf 1597587)) (node (lf 86441664369572614215221262) (lf 963872585778118714) (lf 801732000922091558) (lf 86441664369572614215221262)) (node (lf 1441222253865320480) (lf 4295327784) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 108807751488355205487820840) (lf 1004411577682149384) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11476770955) (lf 3211609) (lf 7231952413996934955016) (lf 11476770955)) (node (lf 56628540137479) (lf 684626311150501904) (lf 8560235103986494619698) (lf 56628540137479)) (node (lf 51132458639373) (lf 95661806960684) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657395039200723048) (lf 1004400583371014164) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1204243) (lf 89619861667856) (lf 7231952416195958210572) (lf 1204243)) (node (lf 16107552912) (lf 810731499300388888) (lf 8707854105766852788298) (lf 16107552912)) (node (lf 6510272537) (lf 963869282075672628) (lf 6510272537) (lf 6510272537)) (node (lf 141303956185273) (lf 1004410480183771174) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3825410069) (lf 10939367464) (lf 8560181044298291658772) (lf 3825410069)) (node (lf 31339772813353) (lf 9150593950447406153752) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843297) (lf 981897974504865868) (lf 1843297) (lf 1843297)) (node (lf 8658067569) (lf 1062972119954849848) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 8707493781512778776584) (lf 13221568645)) (node (lf 2214830097) (lf 123156241842240) (lf 8560280133385698639910) (lf 2214830097)) (node (lf 6912860231) (lf 1008905279020367912) (lf 6912860231) (lf 6912860231)) (node (lf 16846266603) (lf 122604674252808) (lf 16846266603) (lf 16846266603))) (node (node (lf 42334217805837) (lf 3473761) (lf 7748542312855034740744) (lf 42334217805837)) (node (lf 57727112241161) (lf 963849490866176016) (lf 8560181064089500958776) (lf 57727112241161)) (node (lf 16175079631) (lf 102258876825644) (lf 16175079631) (lf 16175079631)) (node (lf 2105585) (lf 1044916484390510612) (lf 2105585) (lf 2105585))) (node (node (lf 14161436819) (lf 1080953530431176720) (lf 7748524300655548481548) (lf 14161436819)) (node (lf 8929061901273753084066) (lf 1008889885857513496) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104576584825607806998102042) (lf 9150593965840568942644) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980598971) (lf 105014501474342) (lf 16980598971) (lf 16980598971))) (node (node (lf 828750302635262088) (lf 10939367468) (lf 8560036937906308562980) (lf 828750302635262088)) (node (lf 66524816023593) (lf 85767007600668) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990887) (lf 1135043453861691468) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 1062957271447494724) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 6789140484234552836104) (lf 11208302727)) (node (lf 303139) (lf 131952334995532) (lf 8560172049193664806954) (lf 303139)) (node (lf 4765294601) (lf 131948912050216) (lf 4765294601) (lf 4765294601)) (node (lf 110016824881924623630630988) (lf 882810539720867852) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5301739535) (lf 3408241) (lf 7305577262904345001996) (lf 5301739535)) (node (lf 129205167055019) (lf 819734301314039824) (lf 1044936276405190712) (lf 129205167055019)) (node (lf 12470512453668770955282) (lf 1008919572671741996) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727597867061) (lf 882810541331480612) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 99516339658901) (lf 927848735823216664) (lf 1062926485658894348) (lf 99516339658901)) (node (lf 12416622771) (lf 8264961083723387158552) (lf 12416622771) (lf 12416622771)) (node (lf 68725987057755) (lf 1008908577555349562) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599021) (lf 105014769909802) (lf 16980599021) (lf 16980599021))) (node (node (lf 1286173) (lf 107214061273134) (lf 8560090981101837107236) (lf 1286173)) (node (lf 12550824107) (lf 8264979100320919928860) (lf 12550824107) (lf 12550824107)) (node (lf 7315693605) (lf 8855446081551400173658) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 108859436556358) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 122609640308818) (lf 1138821)) (node (lf 121506572181645) (lf 878304194132918326) (lf 8560199067492894195748) (lf 121506572181645)) (node (lf 16912908444) (lf 9298122869240100470812) (lf 16912908444) (lf 16912908444)) (node (lf 16040911047) (lf 738665112055087112) (lf 16040911047) (lf 16040911047))) (node (node (lf 83572078723204) (lf 3408207) (lf 7453250292487068925960) (lf 83572078723204)) (node (lf 125356406513826) (lf 1008926176385433690) (lf 8560172053591711318066) (lf 125356406513826)) (node (lf 1053962173398212802) (lf 1080983764853276712) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943823) (lf 76973599350796) (lf 16040943823) (lf 16040943823))) (node (node (lf 1224996691971784712) (lf 3506557) (lf 8560036924712169029644) (lf 1224996691971784712)) (node (lf 11745452175) (lf 9298275985030361579536) (lf 8707773038774536716358) (lf 11745452175)) (node (lf 103367511432038389123694614) (lf 1116988373153087534) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 1062972118612672548) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 927848736091652124) (lf 8560090972305744085012) (lf 12282159251)) (node (lf 101717107859607) (lf 8043708241229526974488) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218653) (lf 1117010363385823296) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105535) (lf 882806688410271800) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409359877) (lf 3326251) (lf 5460866824533992112136) (lf 1409359877)) (node (lf 1564833) (lf 1080966176089964602) (lf 8560118003799113007142) (lf 1564833)) (node (lf 614467) (lf 131948911886376) (lf 614467) (lf 614467)) (node (lf 1117024664621465828) (lf 945830694914506760) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11476885643) (lf 3440987) (lf 8707691939896383438856) (lf 11476885643)) (node (lf 127005875364007) (lf 8043465042451602014224) (lf 1044932977870307378) (lf 127005875364007)) (node (lf 12249124504285601153036) (lf 837768490630152236) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194345) (lf 882786897200971796) (lf 16175194345) (lf 16175194345))) (node (node (lf 5570207763) (lf 878301992559493136) (lf 8117396131735627300876) (lf 5570207763)) (node (lf 30240126951443) (lf 963853888912687128) (lf 8707908153360427843666) (lf 30240126951443)) (node (lf 991329) (lf 1135006070465888308) (lf 991329) (lf 991329)) (node (lf 136905708339384) (lf 1004413778718703654) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 84122774184073) (lf 123156241842216) (lf 909808496374530068) (lf 84122774184073)) (node (lf 35737953558553) (lf 819740897712603164) (lf 35737953558553) (lf 35737953558553)) (node (lf 1153045214564941984) (lf 1080981565829988428) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034785) (lf 909834889686761540) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 6272559592575707807752) (lf 11074183301)) (node (lf 4362346521) (lf 131954482479168) (lf 7231925411090868355114) (lf 4362346521)) (node (lf 56630151012359) (lf 100060658843688) (lf 56630151012359) (lf 56630151012359)) (node (lf 16040943787) (lf 860277698176778252) (lf 16040943787) (lf 16040943787))) (node (node (lf 81000834017453136196747268) (lf 3162467) (lf 909801899304763400) (lf 81000834017453136196747268)) (node (lf 57728185999369) (lf 1134986279256391696) (lf 8117477220718175928376) (lf 57728185999369)) (node (lf 16107962574) (lf 123151745286188) (lf 16107962574) (lf 16107962574)) (node (lf 7852679251) (lf 1062972117538930708) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182728842672787832836) (lf 878287699444989976) (lf 7748542315054057996300) (lf 10182728842672787832836)) (node (lf 1482805) (lf 783709902341521432) (lf 1482805) (lf 1482805)) (node (lf 138003542139083) (lf 837769590544482358) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 828755794152849450) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107144219) (lf 123156241842220) (lf 6789167521225479897124) (lf 6107144219)) (node (lf 136901614297269) (lf 1008892084880769052) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925315) (lf 9298122896727891165262) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 122608700784708) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 7748371176069194350600) (lf 11208417415)) (node (lf 1351843) (lf 138546787221539) (lf 8707755008982864412714) (lf 1351843)) (node (lf 860229) (lf 117653516156968) (lf 860229) (lf 860229)) (node (lf 139104396091621) (lf 1004411577950584844) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301985295) (lf 3539313) (lf 666609718449569804) (lf 5301985295)) (node (lf 1053937981793255562) (lf 79169937997840) (lf 8707755023276515573828) (lf 1053937981793255562)) (node (lf 16309248211) (lf 1117010363385823276) (lf 16309248211) (lf 16309248211)) (node (lf 13724936103172250681396) (lf 891802892548751396) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12147957909) (lf 1008895936929988632) (lf 7231862348601457147924) (lf 12147957909)) (node (lf 12148170901) (lf 8264979098121896673304) (lf 12148170901) (lf 12148170901)) (node (lf 68725718605853) (lf 8265105217603160948794) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050845) (lf 882803389875388466) (lf 17249050845) (lf 17249050845))) (node (node (lf 10477894764999764770828) (lf 981891932828155950) (lf 7305739405685070168100) (lf 10477894764999764770828)) (node (lf 16845856939) (lf 1008892084880932892) (lf 16845856939) (lf 16845856939)) (node (lf 15906709733) (lf 9298276025712291807322) (lf 15906709733) (lf 15906709733)) (node (lf 3440913) (lf 990902975072010314) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 1062970465587028060) (lf 1138823)) (node (lf 270363) (lf 963877534855512118) (lf 945846089486581796) (lf 270363)) (node (lf 516151) (lf 8855446047466539712540) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 860280996443275272) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 3162451) (lf 765686711228645384) (lf 1006739467)) (node (lf 1368103) (lf 1135026965952036954) (lf 7748524321546269409330) (lf 1368103)) (node (lf 8634058124478159274122) (lf 1117015860944044072) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 860278798225293332) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956873) (lf 3408255) (lf 7453250294686092181516) (lf 9731956873)) (node (lf 131403384971407) (lf 702645109854011416) (lf 8707854103567829532742) (lf 131403384971407)) (node (lf 135804116066455) (lf 6863008549512073887796) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 860280998456541222) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 1080953531236483100) (lf 7305739396888977145876) (lf 14429905047)) (node (lf 135801968418983) (lf 8265105198911463276568) (lf 135801968418983) (lf 135801968418983)) (node (lf 794719) (lf 1135026961187029056) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 1004413779926663224) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483134469) (lf 3359023) (lf 6567671468958578475016) (lf 2483134469)) (node (lf 1564827) (lf 13086851136) (lf 7453367402570055188518) (lf 1564827)) (node (lf 1663171) (lf 819750793317302312) (lf 1663171) (lf 1663171)) (node (lf 136355549880548) (lf 1044909887320743944) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 1155085) (lf 3178845) (lf 8560172030501967134728) (lf 1155085)) (node (lf 1035923583015338118) (lf 702640711002193936) (lf 7748515317645549535288) (lf 1035923583015338118)) (node (lf 12322920488879339945998) (lf 1008905279020367916) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175177961) (lf 1004411578487455764) (lf 16175177961) (lf 16175177961))) (node (node (lf 10134659219) (lf 107212048007184) (lf 7305793435686459179020) (lf 10134659219)) (node (lf 92487031301390908245950482) (lf 1116976278524985368) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1549304248956272664) (lf 8265069185507607035956) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8389615731) (lf 990896932522786854) (lf 8389615731) (lf 8389615731))) (node (node (lf 101715631349909) (lf 95662008287276) (lf 1044916485195890708) (lf 101715631349909)) (node (lf 66524279136281) (lf 981870486713860124) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 1080983764853276748) (lf 942187) (lf 942187)) (node (lf 8657838145) (lf 945863680263340100) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1105927) (lf 3375425) (lf 7453151213295266594824) (lf 1105927)) (node (lf 6510092321) (lf 138551552344128) (lf 7453313361573549899818) (lf 6510092321)) (node (lf 118211393151111) (lf 1116992771199516712) (lf 118211393151111) (lf 118211393151111)) (node (lf 9224444023324234301610) (lf 747674510333100044) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 702640716170477700) (lf 3342691) (lf 8707854069482969071624) (lf 702640716170477700)) (node (lf 32438747504683) (lf 963849490866208784) (lf 8117513249515194957880) (lf 32438747504683)) (node (lf 131956429406352) (lf 113254932774956) (lf 131956429406352) (lf 131956429406352)) (node (lf 8255332435) (lf 1004393987374891044) (lf 8255332435) (lf 8255332435))) (node (node (lf 10182836931263069331460) (lf 878297595049787416) (lf 909804098328018956) (lf 10182836931263069331460)) (node (lf 29140480991253) (lf 7896017195049270280216) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003407790235) (lf 1116992771199598646) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732084845) (lf 1004411579963850794) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550643867) (lf 136352529055788) (lf 8117333094534983532580) (lf 12550643867)) (node (lf 136351858475188) (lf 810733699129049116) (lf 136351858475188) (lf 136351858475188)) (node (lf 8929278100447367282850) (lf 8855419057754612645974) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408135) (lf 1004418178912763974) (lf 3408135) (lf 3408135)))) (node (node (node (lf 1122313) (lf 3342663) (lf 738665113464373256) (lf 1122313)) (node (lf 1351717) (lf 1008919577168183374) (lf 945849388021465130) (lf 1351717)) (node (lf 1477237857080344584) (lf 136347495530536) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 138554573168874) (lf 945860934504169484) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 13892722831) (lf 3342709) (lf 7231862344203410636812) (lf 13892722831)) (node (lf 59926403964965) (lf 981863889644388368) (lf 8560199085085080240196) (lf 59926403964965)) (node (lf 14832787605) (lf 1117012562409111596) (lf 14832787605) (lf 14832787605)) (node (lf 2023543) (lf 1004413778584485924) (lf 2023543) (lf 2023543))) (node (node (lf 12147925125) (lf 1116999920173121560) (lf 738671710534139924) (lf 12147925125)) (node (lf 101716973625493) (lf 1008889885857677336) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725718491165) (lf 9150593969139103825978) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056879) (lf 909832140035276850) (lf 1056879) (lf 1056879))) (node (node (lf 10478164982626875768844) (lf 1116988376039227438) (lf 8560118002699601379364) (lf 10478164982626875768844)) (node (lf 138001260109979) (lf 927827290380402716) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906676901) (lf 9298276037806919712880) (lf 15906676901) (lf 15906676901)) (node (lf 3178773) (lf 1044957722653294666) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155653) (lf 3375389) (lf 990907373118521426) (lf 155653)) (node (lf 14832345243) (lf 927840490224205876) (lf 7748515306650433257508) (lf 14832345243)) (node (lf 16980074653) (lf 1116978477548535836) (lf 16980074653) (lf 16980074653)) (node (lf 7047274535) (lf 630578720997998600) (lf 7047274535) (lf 7047274535))) (node (node (lf 2751668233) (lf 3260747) (lf 8560036922513145774088) (lf 2751668233)) (node (lf 88253503491431971867082756) (lf 1135020366734786638) (lf 7748461271151486107698) (lf 88253503491431971867082756)) (node (lf 99740291233317385855918146) (lf 1117005965339246632) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584210991) (lf 1044940126306500620) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892968591) (lf 3473785) (lf 8560027917512914272268) (lf 13892968591)) (node (lf 1351139264859291660) (lf 9150548910053085855760) (lf 8560280149878373056580) (lf 1351139264859291660)) (node (lf 14094467220) (lf 1135039055815114796) (lf 14094467220) (lf 14094467220)) (node (lf 7986667575) (lf 990882084351082532) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691175955) (lf 878297595318222876) (lf 6567806583544469602324) (lf 3691175955)) (node (lf 31339772796951) (lf 963853888912982040) (lf 31339772796951) (lf 31339772796951)) (node (lf 139103322218715) (lf 123151745384512) (lf 139103322218715) (lf 139103322218715)) (node (lf 909407) (lf 1044957721042681906) (lf 909407) (lf 909407)))) (node (node (node (lf 1335435) (lf 3326245) (lf 1062977070374420584) (lf 1335435)) (node (lf 778267) (lf 102265520652346) (lf 1062939679798427684) (lf 778267)) (node (lf 1441187619047669792) (lf 98959536521256) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 66528037642281) (lf 1004410478170505224) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5033517067) (lf 3342675) (lf 8560090965708674318344) (lf 5033517067)) (node (lf 56627600613383) (lf 1117024662070427760) (lf 8117477217419641045042) (lf 56627600613383)) (node (lf 51132458688525) (lf 810743593928343596) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577380161132323242088) (lf 1004396185324437524) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1187981) (lf 734170311808974864) (lf 7305712370893166362636) (lf 1187981)) (node (lf 1966254) (lf 9150287705672744402968) (lf 8707809069770579001418) (lf 1966254)) (node (lf 9076798001593970114710) (lf 9150422829054728552500) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121032761) (lf 1004403883113906214) (lf 8121032761) (lf 8121032761))) (node (node (lf 31338296188949) (lf 4496654376) (lf 7453367392674450538516) (lf 31338296188949)) (node (lf 9076653868811560468630) (lf 9150566928849641881624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 1135039055815114816) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 1044936275599810616) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9463472261) (lf 3326259) (lf 7748263089678137262088) (lf 9463472261)) (node (lf 1564815) (lf 119857706909760) (lf 7748542329347709157414) (lf 1564815)) (node (lf 125357547602052) (lf 98960341893160) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449960523) (lf 74774575833096) (lf 7449960523) (lf 7449960523))) (node (node (lf 24740957921293) (lf 3318163) (lf 8560181037701221892104) (lf 24740957921293)) (node (lf 57727112241189) (lf 819734300642836496) (lf 7453376419664914595896) (lf 57727112241189)) (node (lf 16040714439) (lf 1008906378532012076) (lf 16040714439) (lf 16040714439)) (node (lf 17248952553) (lf 1004418175557320724) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161207443) (lf 981891930814890000) (lf 8707745985290935238668) (lf 14161207443)) (node (lf 102816485367955) (lf 83567984345112) (lf 102816485367955) (lf 102816485367955)) (node (lf 104575551798932480008470554) (lf 8265123228703135580212) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599027) (lf 1062954526560845862) (lf 16980599027) (lf 16980599027))) (node (node (lf 828750302635278484) (lf 10939269164) (lf 7231871364596804927524) (lf 828750302635278484)) (node (lf 66524279119913) (lf 783712100156801052) (lf 66524279119913) (lf 66524279119913)) (node (lf 1876163) (lf 1135030259721961548) (lf 1876163) (lf 1876163)) (node (lf 17249018081) (lf 1044942872669577284) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 79187223900077411688054791) (lf 3522881) (lf 6125057697579801018376) (lf 79187223900077411688054791)) (node (lf 15100813465) (lf 119859854393420) (lf 828755797709619242) (lf 15100813465)) (node (lf 8486466157489704943750) (lf 117653516058664) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930605) (lf 860285394758287372) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171471) (lf 3309933) (lf 6051198665889813790732) (lf 1171471)) (node (lf 90068884532266470469812234) (lf 7896017190651223769104) (lf 8707854095871248138296) (lf 90068884532266470469812234)) (node (lf 12470512453668972421186) (lf 136347495530540) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315699) (lf 1004400584444756004) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537312403) (lf 107212584779800) (lf 8707854071681992327180) (lf 10537312403)) (node (lf 64325255864341) (lf 819738699360550936) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956382669815962) (lf 9150566945342316298294) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227553884) (lf 1044928579018416170) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14698111115) (lf 95668450885678) (lf 7305712384087305895972) (lf 14698111115)) (node (lf 67623924949035) (lf 819740898383806492) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258149) (lf 9298167937122211463254) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 1044957722384859206) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155659) (lf 3522845) (lf 1062964968028889170) (lf 155659)) (node (lf 121506840682637) (lf 1116991671687872547) (lf 8560181053094384680996) (lf 121506840682637)) (node (lf 138550948823196) (lf 8265105201110486532124) (lf 138550948823196) (lf 138550948823196)) (node (lf 16577798375) (lf 666607518017028104) (lf 16577798375) (lf 16577798375))) (node (node (lf 684626317392527492) (lf 3457357) (lf 6789167505832317108232) (lf 684626317392527492)) (node (lf 88255274414894044026257412) (lf 1117010368419266646) (lf 7453367409167124955186) (lf 88255274414894044026257412)) (node (lf 99740291233317385788735498) (lf 1117010363385823272) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194343) (lf 1062926485121916940) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035172900632860393480) (lf 3391869) (lf 6789149493632830849036) (lf 10035172900632860393480)) (node (lf 11142328850567594852366) (lf 9150566924451595370512) (lf 1062957271984472132) (lf 11142328850567594852366)) (node (lf 5839151175) (lf 9150395804158429397038) (lf 5839151175) (lf 5839151175)) (node (lf 16712130743) (lf 1044957720103157796) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893319) (lf 89620667269148) (lf 7231925398996240449556) (lf 10268893319)) (node (lf 101717107957927) (lf 1116976278525280280) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766813) (lf 981902372551442496) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105591) (lf 122607492825138) (lf 2105591) (lf 2105591)))) (node (node (node (lf 7158066364012550996100) (lf 3162411) (lf 129755190820972) (lf 7158066364012550996100)) (node (lf 1319067) (lf 963877535123947578) (lf 7231952430489609371686) (lf 1319067)) (node (lf 1597507) (lf 5100634152) (lf 1597507) (lf 1597507)) (node (lf 136905372803303) (lf 909801897895477256) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624254603) (lf 3277145) (lf 7305739390291907379208) (lf 13624254603)) (node (lf 88859811084653856798556166) (lf 6641512492847125954576) (lf 945853786067976242) (lf 88859811084653856798556166)) (node (lf 59928551661581) (lf 963865983540641836) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657395039200706664) (lf 828743701672427540) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1543675923) (lf 89619861700624) (lf 7305739392490930634764) (lf 1543675923)) (node (lf 1966224) (lf 819738698689347608) (lf 8707908148962381332554) (lf 1966224)) (node (lf 991319) (lf 981883680853590068) (lf 991319) (lf 991319)) (node (lf 140754200477928) (lf 891817740720455718) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 3825475609) (lf 117658683621416) (lf 891794097865015316) (lf 3825475609)) (node (lf 31339772813337) (lf 9298167903037351002136) (lf 31339772813337) (lf 31339772813337)) (node (lf 12987084341976450695200) (lf 1008919572671742028) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067553) (lf 891820491177246788) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 630578722407284744) (lf 10000375941)) (node (lf 4362346525) (lf 123151745310784) (lf 8707908129171172032550) (lf 4362346525)) (node (lf 5302181895) (lf 1116991671687872552) (lf 5302181895) (lf 5302181895)) (node (lf 15906726091) (lf 860268902083624972) (lf 15906726091) (lf 15906726091))) (node (node (lf 80999653353768227677749252) (lf 3490145) (lf 8117477194329896861704) (lf 80999653353768227677749252)) (node (lf 31338833158153) (lf 981863889644093456) (lf 8707755016679445807160) (lf 31338833158153)) (node (lf 15101190289) (lf 1008908577555300396) (lf 15101190289) (lf 15101190289)) (node (lf 1990771) (lf 1044957719029415956) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 1116982327450206224) (lf 8560181039900245147660) (lf 7748434236364146507923)) (node (lf 8929043885775664726162) (lf 1080947480969183256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510733439179) (lf 9298167918430513791028) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 91267250511910) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 113260637044780) (lf 8707610890496253411364) (lf 1269787)) (node (lf 66524816023577) (lf 927827290380140572) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892547) (lf 8043744299713359953998) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 1062972120760156228) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355786375) (lf 3260741) (lf 7231862342004387381256) (lf 13355786375)) (node (lf 319523) (lf 131954482479180) (lf 8707746001783609655338) (lf 319523)) (node (lf 860231) (lf 136347495432232) (lf 860231) (lf 860231)) (node (lf 110016382146554406048989228) (lf 882782499154460684) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5301723147) (lf 3457393) (lf 7453151215494289850380) (lf 5301723147)) (node (lf 129204361715851) (lf 8264961079325340647440) (lf 1062950674914705464) (lf 129204361715851)) (node (lf 14698602707) (lf 981902372551442476) (lf 14698602707) (lf 14698602707)) (node (lf 66528306044981) (lf 882795693293994020) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10537345173) (lf 963859940656201752) (lf 6125057704176870785044) (lf 10537345173)) (node (lf 101716973740197) (lf 9150404799263056248856) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332555816989) (lf 1116994970222854202) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599005) (lf 93466273767466) (lf 16980599005) (lf 16980599005))) (node (node (lf 15944730714125) (lf 963865988708352046) (lf 8707664933691781955620) (lf 15944730714125)) (node (lf 12550824091) (lf 85767007764508) (lf 12550824091) (lf 12550824091)) (node (lf 7852564549) (lf 9150593986731289870426) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 122608835002438) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 1044956072647655516) (lf 1204357)) (node (lf 14832345237) (lf 100066497396790) (lf 8707773020082839044132) (lf 14832345237)) (node (lf 1564735) (lf 8265123215508996046876) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 1004392885984198664) (lf 16040911015) (lf 16040911015))) (node (node (lf 83572548509830) (lf 3457359) (lf 8117333079141820743688) (lf 83572548509830)) (node (lf 125355399856260) (lf 1080983768276009050) (lf 8707746006181656166450) (lf 125355399856260)) (node (lf 981897982089117834) (lf 1117012562409111592) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943791) (lf 860277698713649172) (lf 16040943791) (lf 16040943791))) (node (node (lf 1224996691971768328) (lf 3539325) (lf 6789167508031340363788) (lf 1224996691971768328)) (node (lf 16040452267) (lf 702645107438092312) (lf 909835984165224518) (lf 16040452267)) (node (lf 135804116164807) (lf 963865983540887598) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 105014367256612) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 963877533110681628) (lf 8707664924895688933396) (lf 14429642899)) (node (lf 135802102669479) (lf 8265069170114444247064) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353181) (lf 1135024762163740736) (lf 16980353181) (lf 16980353181)) (node (lf 2056439) (lf 1004410481391730744) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483101701) (lf 3391789) (lf 6051162634893771505672) (lf 2483101701)) (node (lf 1826977) (lf 1116994973108994106) (lf 8707691956389057855526) (lf 1826977)) (node (lf 680003) (lf 136347495268392) (lf 680003) (lf 680003)) (node (lf 131957033582820) (lf 990866691188293640) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13624369291) (lf 3473755) (lf 828737106011947016) (lf 13624369291)) (node (lf 127005338427527) (lf 702640709391581200) (lf 1062947376379822130) (lf 127005338427527)) (node (lf 1695823) (lf 98960341893164) (lf 1695823) (lf 1695823)) (node (lf 16175194345) (lf 1004410478975811604) (lf 16175194345) (lf 16175194345))) (node (node (lf 3422740499) (lf 89619861864464) (lf 8560117989505461846028) (lf 3422740499)) (node (lf 63225610018867) (lf 981868287690604568) (lf 8707908158857985982556) (lf 63225610018867)) (node (lf 794649) (lf 981883680853688372) (lf 794649) (lf 794649)) (node (lf 1153058410315186360) (lf 945860936248999974) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 101715094462613) (lf 131952334995496) (lf 8560280123490093989908) (lf 101715094462613)) (node (lf 66524816023607) (lf 85766202261532) (lf 66524816023607) (lf 66524816023607)) (node (lf 843877) (lf 1117010363385823308) (lf 843877) (lf 843877)) (node (lf 8658034753) (lf 909834883244310596) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13221666949) (lf 3440955) (lf 6567707497755597504520) (lf 13221666949)) (node (lf 6509830169) (lf 136350381572160) (lf 801734199945347114) (lf 6509830169)) (node (lf 56630687883271) (lf 981884780365135912) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846250187) (lf 738667311078342668) (lf 16846250187) (lf 16846250187))) (node (node (lf 86321394720907) (lf 3228003) (lf 8560235080896750436360) (lf 86321394720907)) (node (lf 10920940896786378440712) (lf 810727101253910544) (lf 8560199078488010473528) (lf 10920940896786378440712)) (node (lf 15034073232) (lf 131948912050220) (lf 15034073232) (lf 15034073232)) (node (lf 7852679219) (lf 105013293514772) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182836931263069331474) (lf 89620398571544) (lf 8117477196528920117260) (lf 10182836931263069331474)) (node (lf 31339638579237) (lf 6715425574329711493144) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510733373595) (lf 8264979114614571089974) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 1004403883382341674) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 123158389325868) (lf 7231889378995314442276) (lf 6107389979)) (node (lf 136901614297241) (lf 1080949679992438812) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925283) (lf 8855419053356566134862) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 909835982755938374) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 8117306057544056471560) (lf 13355901063)) (node (lf 1368227) (lf 138551552344140) (lf 891806192492920874) (lf 1368227)) (node (lf 565257) (lf 119852807847976) (lf 565257) (lf 565257)) (node (lf 1135039063399416036) (lf 909832137485139980) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731956875) (lf 3178869) (lf 6125057699778824273932) (lf 9731956875)) (node (lf 1053944578863022218) (lf 1008885487811166224) (lf 891820486144081988) (lf 1053944578863022218)) (node (lf 14698569875) (lf 1135024762163740716) (lf 14698569875) (lf 14698569875)) (node (lf 13724918087124272316468) (lf 1004411579561197604) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 99516339626117) (lf 1008913529116033048) (lf 7305649324896429572116) (lf 99516339626117)) (node (lf 99517816152213) (lf 83567984508952) (lf 99517816152213) (lf 99517816152213)) (node (lf 68725987057741) (lf 8855419042361449857082) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980484317) (lf 1004410480989077554) (lf 16980484317) (lf 16980484317))) (node (node (lf 10478164982626875818004) (lf 1008901984982138926) (lf 7453313358275015016484) (lf 10478164982626875818004)) (node (lf 16845856923) (lf 1080949679992602652) (lf 16845856923) (lf 16845856923)) (node (lf 15638241477) (lf 9150666047623862812768) (lf 15638241477) (lf 15638241477)) (node (lf 3457297) (lf 1004423676739420234) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1062972122370768988) (lf 1204359)) (node (lf 270351) (lf 981891933365026870) (lf 8560280132286187012132) (lf 270351)) (node (lf 516143) (lf 9150593952646429409308) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 1004396184519131144) (lf 1908841) (lf 1908841))) (node (node (lf 2885787659) (lf 3195219) (lf 7231925392399170682888) (lf 2885787659)) (node (lf 30239724216359) (lf 1080987066810892384) (lf 8117459203021131530290) (lf 30239724216359)) (node (lf 51132458688581) (lf 1135030259721961512) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974385) (lf 747678908379611156) (lf 1974385) (lf 1974385))) (node (node (lf 1187983) (lf 3441023) (lf 8117333081340843999244) (lf 1187983)) (node (lf 131403384938639) (lf 7895909108658213191704) (lf 8707908146763358076998) (lf 131403384938639)) (node (lf 1108007568553951430) (lf 819754092523339828) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 70926621122617) (lf 1004396186532397094) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 7896026202252887867526) (lf 1080971123422527516) (lf 7453313349478921994260) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 9150548914451132366872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 1080987063388209216) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 990893079265796152) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630618117) (lf 3408175) (lf 6789032397843495747592) (lf 4630618117)) (node (lf 1826971) (lf 113260637044800) (lf 8560172046994641551398) (lf 1826971)) (node (lf 1728707) (lf 837765192095219752) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 1044957718224109576) (lf 1925227) (lf 1925227))) (node (node (lf 15944059559947) (lf 3244381) (lf 8707745983091911983112) (lf 15944059559947)) (node (lf 1035927981061849222) (lf 702640711807500304) (lf 8117450199120411656248) (lf 1035927981061849222)) (node (lf 12322920488879339913230) (lf 1116991671687872556) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175177961) (lf 909832138022010900) (lf 16175177961) (lf 16175177961))) (node (node (lf 10403094675) (lf 927831143100301328) (lf 7453367388276404027404) (lf 10403094675)) (node (lf 92487031319405306755432466) (lf 1134990677302902808) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1794139) (lf 9150512901047276126260) (lf 1794139) (lf 1794139)) (node (lf 8389615723) (lf 990883183862710310) (lf 8389615723) (lf 8389615723))) (node (node (lf 101715094446217) (lf 98960543219756) (lf 1062930883705405460) (lf 101715094446217)) (node (lf 35737953542185) (lf 1008892084880736284) (lf 35737953542185) (lf 35737953542185)) (node (lf 106994141370981130044981282) (lf 1117012562409111628) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 1004418178778546244) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2617319431) (lf 3408193) (lf 8117233999950018412552) (lf 2617319431)) (node (lf 10805813401) (lf 113260637044812) (lf 7748461266753439596586) (lf 10805813401)) (node (lf 1035945575865442498) (lf 1008908577555300392) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1941613) (lf 1004393985764278284) (lf 1941613) (lf 1941613))) (node (node (lf 79174300680324) (lf 3211625) (lf 990866692597579784) (lf 79174300680324)) (node (lf 32438613270539) (lf 1008885487811002384) (lf 8560235107285029503032) (lf 32438613270539)) (node (lf 16107962512) (lf 117653516156972) (lf 16107962512) (lf 16107962512)) (node (lf 7718199347) (lf 860280998322323492) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321931657363) (lf 819744752580083736) (lf 8560235083095773691916) (lf 86321931657363)) (node (lf 64324987412517) (lf 8264952076524132401176) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029675210) (lf 1135007169977516086) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889558125) (lf 945849386612178986) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698127515) (lf 138549404860460) (lf 8560054952304818077732) (lf 14698127515)) (node (lf 136351858475160) (lf 810733699934355484) (lf 136351858475160) (lf 136351858475160)) (node (lf 1876069) (lf 9150566962934502342742) (lf 1876069) (lf 1876069)) (node (lf 3424519) (lf 990900776048754758) (lf 3424519) (lf 3424519)))) (node (node (node (lf 1140924421) (lf 3424585) (lf 6272640657369000624136) (lf 1140924421)) (node (lf 29140078370853) (lf 1008919579315667022) (lf 8707854088174666743850) (lf 29140078370853)) (node (lf 1663051) (lf 138546787221544) (lf 1663051) (lf 1663051)) (node (lf 138554371817700) (lf 945832893937762316) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11745222795) (lf 3252619) (lf 7305649320498383061004) (lf 11745222795)) (node (lf 59926403964941) (lf 1008885487811264528) (lf 8707773037675025088580) (lf 59926403964941)) (node (lf 14161584277) (lf 1080987063388209196) (lf 14161584277) (lf 14161584277)) (node (lf 8121147495) (lf 945860936114782244) (lf 8121147495) (lf 8121147495))) (node (node (lf 6641530511650192507012) (lf 1135014318682636312) (lf 6789149498030877360148) (lf 6641530511650192507012)) (node (lf 12148056213) (lf 1080947480969347096) (lf 12148056213) (lf 12148056213)) (node (lf 12839492374438441861196) (lf 9298276008120105762874) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1056863) (lf 945860937054306354) (lf 1056863) (lf 1056863))) (node (node (lf 86322065875085) (lf 1116999921649516590) (lf 8707691955289546227748) (lf 86322065875085)) (node (lf 138001260044443) (lf 963856087936237596) (lf 138001260044443) (lf 138001260044443)) (node (lf 15369543845) (lf 105014367084580) (lf 15369543845) (lf 15369543845)) (node (lf 3277077) (lf 1062960569982378058) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 548869) (lf 3391773) (lf 1004423677276291154) (lf 548869)) (node (lf 88521223348365) (lf 963877534721294388) (lf 8560172045895129923620) (lf 88521223348365)) (node (lf 16980025501) (lf 1134992876326453276) (lf 16980025501) (lf 16980025501)) (node (lf 7449927719) (lf 1004379691844468744) (lf 7449927719) (lf 7449927719))) (node (node (lf 79790579942186610048679940) (lf 3293515) (lf 8707610875103090622472) (lf 79790579942186610048679940)) (node (lf 88255274414894044227608610) (lf 981902379597906006) (lf 8707691962986127622194) (lf 88255274414894044227608610)) (node (lf 99739700883462732043010058) (lf 981902372551442472) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927727) (lf 1044912086343999500) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842263877932630150) (lf 3187075) (lf 8707601870102859120652) (lf 7600842263877932630150)) (node (lf 1351139264859242508) (lf 9298122862643030704144) (lf 8707854102468317904964) (lf 1351139264859242508)) (node (lf 120960373522580) (lf 1135043453861691436) (lf 120960373522580) (lf 120960373522580)) (node (lf 16712130803) (lf 1004423674189283364) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838659591) (lf 878301993364799516) (lf 6789167512429386874900) (lf 5838659591)) (node (lf 65424767508531) (lf 981868287690899480) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709890977949) (lf 131948912148544) (lf 123709890977949) (lf 123709890977949)) (node (lf 909375) (lf 1062954527366152242) (lf 909375) (lf 909375)))) (node (node (node (lf 1597579) (lf 3162407) (lf 127556167565416) (lf 1597579)) (node (lf 188431) (lf 107214866481210) (lf 8560054953404329705510) (lf 188431)) (node (lf 1441222253865320504) (lf 100059182366760) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7584161833) (lf 891817738707189768) (lf 7584161833) (lf 7584161833))) (node (node (lf 9597722763) (lf 3424599) (lf 8707664918298619166728) (lf 9597722763)) (node (lf 30239724199943) (lf 1135039058432458864) (lf 8560199075189475590194) (lf 30239724199943)) (node (lf 59928551710733) (lf 819750793317302316) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657386792662171752) (lf 860285395295158292) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1187977) (lf 878285499884830736) (lf 8560090967907697573900) (lf 1187977)) (node (lf 16107552912) (lf 9297861658262689251352) (lf 945866980207509578) (lf 16107552912)) (node (lf 794711) (lf 98961147297844) (lf 794711) (lf 794711)) (node (lf 113643749955258445950943288) (lf 882810541465698342) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 31337759285257) (lf 10939269160) (lf 8707745989688981749780) (lf 31337759285257)) (node (lf 1515577) (lf 9298140881439586730008) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 1135043453861691456) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 1044957721445335096) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000343173) (lf 3424565) (lf 8117197971152999383048) (lf 10000343173)) (node (lf 8191210140627507527822) (lf 119859854393408) (lf 8707773021182350671910) (lf 8191210140627507527822)) (node (lf 1630279) (lf 98961147199528) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 105012488208392) (lf 7181262891) (lf 7181262891))) (node (node (lf 42333143965709) (lf 3375457) (lf 8707754990291166740488) (lf 42333143965709)) (node (lf 31338833174537) (lf 79169132494864) (lf 7748524324844804292664) (lf 31338833174537)) (node (lf 13893165199) (lf 1080963973643681836) (lf 13893165199) (lf 13893165199)) (node (lf 17248952553) (lf 990873288258060308) (lf 17248952553) (lf 17248952553))) (node (node (lf 12013756563) (lf 1008885487811190800) (lf 882782500563746828) (lf 12013756563)) (node (lf 102816619585683) (lf 963853888912719896) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357961242) (lf 9150566944242804670516) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 1062940778773078054) (lf 16980599019) (lf 16980599019))) (node (node (lf 828746454143238280) (lf 4496818220) (lf 7453232293481722200100) (lf 828746454143238280)) (node (lf 66524279119897) (lf 819740897712635932) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876131) (lf 1117024657037197388) (lf 1876131) (lf 1876131)) (node (lf 17248952545) (lf 1044957722250641476) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 6272631650169745866760) (lf 9597689991)) (node (lf 15100813457) (lf 123156241842252) (lf 7305793452179133595690) (lf 15100813457)) (node (lf 581701) (lf 119852807749672) (lf 581701) (lf 581701)) (node (lf 62129722466349) (lf 860288693293219852) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1140973579) (lf 3342701) (lf 6789068428839538032652) (lf 1140973579)) (node (lf 90068884532267569981440010) (lf 8264952072126085890064) (lf 990893080876646456) (lf 90068884532267569981440010)) (node (lf 12470404365078690807826) (lf 138546787221548) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16309182643) (lf 860288694903832612) (lf 16309182643) (lf 16309182643))) (node (node (lf 12147925139) (lf 89620398833688) (lf 8707908114877520871436) (lf 12147925139)) (node (lf 64324987297813) (lf 819738700165857304) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810525) (lf 8855446061760190873654) (lf 1810525) (lf 1810525)) (node (lf 14020102025498824900700) (lf 1044957720505810986) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14698373275) (lf 107214061174830) (lf 7453286336677250744356) (lf 14698373275)) (node (lf 11585104751532957909018) (lf 819740899189112860) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852630117) (lf 9298239994716249522262) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 1062958370959122502) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 1062972121699680338) (lf 77978150488493595035746308)) (node (lf 14832378013) (lf 1116991671687995444) (lf 8707755005684329529380) (lf 14832378013)) (node (lf 16912957596) (lf 8855401011470265925660) (lf 16912957596) (lf 16912957596)) (node (lf 15638257863) (lf 1004384089891045384) (lf 15638257863) (lf 15638257863))) (node (node (lf 684626317392527492) (lf 3490125) (lf 7231889363602151653384) (lf 684626317392527492)) (node (lf 125906229436549) (lf 1135024766928781398) (lf 7748515314347014651954) (lf 125906229436549)) (node (lf 129207314800843) (lf 1135024762163740712) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 1062972117002059788) (lf 16175194319) (lf 16175194319))) (node (node (lf 1224988445433233416) (lf 3416479) (lf 7231871351402665394188) (lf 1224988445433233416)) (node (lf 11142328850567594819598) (lf 9150593946049359642640) (lf 8117477228414757322822) (lf 11142328850567594819598)) (node (lf 7986667603) (lf 9150404811357684154414) (lf 7986667603) (lf 7986667603)) (node (lf 16577880279) (lf 1062954526426628132) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282175639) (lf 85767007789084) (lf 7305712375291212873748) (lf 12282175639)) (node (lf 101717107957911) (lf 1134990677303197720) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980386013) (lf 1008923970718318656) (lf 16980386013) (lf 16980386013)) (node (lf 2105583) (lf 882806686598291512) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1089541) (lf 3244331) (lf 129750157590623) (lf 1089541)) (node (lf 1319063) (lf 1008908582051905594) (lf 7748461264554416341030) (lf 1319063)) (node (lf 565315) (lf 117653515894824) (lf 565315) (lf 565315)) (node (lf 136905372803301) (lf 1004413776705437704) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476787339) (lf 3359067) (lf 8117396129536604045320) (lf 11476787339)) (node (lf 88859811120682653817520134) (lf 684626312492679184) (lf 8560280139982768406578) (lf 88859811120682653817520134)) (node (lf 59929625468941) (lf 1008901980485435436) (lf 59929625468941) (lf 59929625468941)) (node (lf 132507192107241) (lf 1004403881905946644) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1812111379) (lf 783715955024183312) (lf 7453313345080875483148) (lf 1812111379)) (node (lf 1466419) (lf 83567179005976) (lf 1044946172009840714) (lf 1466419)) (node (lf 712729) (lf 1008905279020466228) (lf 712729) (lf 712729)) (node (lf 1153058410315186360) (lf 1004411579695415334) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3825410057) (lf 117660831105064) (lf 8560199058696801173524) (lf 3825410057)) (node (lf 66524279136309) (lf 9298239960631389061144) (lf 66524279136309) (lf 66524279136309)) (node (lf 17248821469) (lf 981902372551442508) (lf 17248821469) (lf 17248821469)) (node (lf 8658067521) (lf 891820484734795844) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11074117765) (lf 3522871) (lf 6051198663690790535176) (lf 11074117765)) (node (lf 6509830173) (lf 123158389325888) (lf 1044926380800540710) (lf 6509830173)) (node (lf 6912925767) (lf 837769590141796392) (lf 6912925767) (lf 6912925767)) (node (lf 15906726059) (lf 666609717040283660) (lf 15906726059) (lf 15906726059))) (node (node (lf 81000833945388945089052676) (lf 3514795) (lf 8560199052099731406856) (lf 81000833945388945089052676)) (node (lf 57728185999397) (lf 1008885487810969616) (lf 891813889074315320) (lf 57728185999397)) (node (lf 16174932113) (lf 5100797996) (lf 16174932113) (lf 16174932113)) (node (lf 7986913395) (lf 1062954525352886292) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220629) (lf 1116999919636250640) (lf 8707754992490189996044) (lf 1220629)) (node (lf 8929061900174174208146) (lf 1116976278525018136) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003542139091) (lf 9150666023434607001652) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315707) (lf 122606687518758) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946378251) (lf 117658683621420) (lf 747687705881919524) (lf 1946378251)) (node (lf 66524279021593) (lf 963856087935975452) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892515) (lf 8855401038958056620110) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 107764958265412) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 7305649318299359805448) (lf 11208351879)) (node (lf 352291) (lf 136347495530531) (lf 7453376411968333201450) (lf 352291)) (node (lf 581641) (lf 138546787123240) (lf 581641) (lf 581641)) (node (lf 110016824868412175078228012) (lf 1004410478438940684) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3154239495) (lf 3482023) (lf 8559955859918876213260) (lf 3154239495)) (node (lf 837765199679471754) (lf 9150404794865009737744) (lf 7453376426261984362564) (lf 837765199679471754)) (node (lf 16309215443) (lf 1008923970718318636) (lf 16309215443) (lf 16309215443)) (node (lf 13724936103172250681444) (lf 1004410480049553444) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 99516071190661) (lf 963877532842246168) (lf 6272631656766815633428) (lf 99516071190661)) (node (lf 101716973740181) (lf 837753097870065688) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725718605901) (lf 1008908577555447866) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224653533) (lf 122606955954218) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 18143888187405) (lf 963877534318641198) (lf 801730901410463780) (lf 18143888187405)) (node (lf 16845856947) (lf 963856087936139292) (lf 16845856947) (lf 16845856947)) (node (lf 7852564517) (lf 9298167939321234718810) (lf 7852564517) (lf 7852564517)) (node (lf 3375377) (lf 945866978798223434) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 1044956066809110620) (lf 1335429)) (node (lf 14832345229) (lf 107214598144054) (lf 909817292467552292) (lf 14832345229)) (node (lf 532543) (lf 8855419025868775440412) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 860278797419986952) (lf 16577781959) (lf 16577781959))) (node (node (lf 83572548509828) (lf 3490127) (lf 8560054936911655288840) (lf 83572548509828)) (node (lf 1026919682161262724) (lf 1080983770423492698) (lf 882803391284674610) (lf 1026919682161262724)) (node (lf 1053955576127045770) (lf 1135026961187029032) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911023) (lf 738671709124853780) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956877) (lf 3359103) (lf 7231889365801174908940) (lf 9731956877)) (node (lf 11745419407) (lf 702645107706527768) (lf 8560235114981610897478) (lf 11745419407)) (node (lf 118211661586583) (lf 1008901980485681198) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 90167738884132) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 981891931620196380) (lf 801722105317441556) (lf 12282159239)) (node (lf 135802102669463) (lf 9150512885654113337368) (lf 135802102669463) (lf 135802102669463)) (node (lf 1135030266232520860) (lf 1008926169741606976) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056431) (lf 1004411580903374904) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630585349) (lf 3457325) (lf 6124949611188743929864) (lf 4630585349)) (node (lf 1269911) (lf 1116999922454822970) (lf 828753598686363686) (lf 1269911)) (node (lf 1614019) (lf 138546786959400) (lf 1614019) (lf 1614019)) (node (lf 136355080093924) (lf 1004423672310235144) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 13624500363) (lf 3490139) (lf 7305793433487435923464) (lf 13624500363)) (node (lf 819750800901554310) (lf 702640709660016656) (lf 7305793459875714990136) (lf 819750800901554310)) (node (lf 61028197556295) (lf 98961147199532) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974511) (lf 891817739512496148) (lf 1974511) (lf 1974511))) (node (node (lf 5570256915) (lf 107212047908880) (lf 8707691942095406694412) (lf 5570256915)) (node (lf 32439284424723) (lf 1008889885857480728) (lf 1044956067614490716) (lf 32439284424723)) (node (lf 8120967193) (lf 1008905279020564532) (lf 8120967193) (lf 8120967193)) (node (lf 140754200363192) (lf 945847187588923430) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 101715094462601) (lf 138549404860456) (lf 990873289667346452) (lf 101715094462601)) (node (lf 31339772715033) (lf 85767007567900) (lf 31339772715033) (lf 31339772715033)) (node (lf 942181) (lf 1135024762163740748) (lf 942181) (lf 942181)) (node (lf 8657969249) (lf 1004413780731969604) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 6789068426640514777096) (lf 13221798021)) (node (lf 4362346513) (lf 136352529055808) (lf 7231952432688632627242) (lf 4362346513)) (node (lf 98531217821735768159698950) (lf 1008906378532012072) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250155) (lf 1004392886252634124) (lf 16846250155) (lf 16846250155))) (node (node (lf 86321394720901) (lf 3260771) (lf 8707809033486695284744) (lf 86321394720901)) (node (lf 10920940896786378424328) (lf 79169132527632) (lf 8707773031077955321912) (lf 10920940896786378424328)) (node (lf 16107815056) (lf 136347495432236) (lf 16107815056) (lf 16107815056)) (node (lf 7986896979) (lf 122605479559188) (lf 7986896979) (lf 7986896979))) (node (node (lf 10182836929063844724740) (lf 107212584615960) (lf 8560199054298754662412) (lf 10182836929063844724740)) (node (lf 31339638579221) (lf 810731500105793560) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003542139035) (lf 100060658925622) (lf 138003542139035) (lf 138003542139035)) (node (lf 9298289549712696230074) (lf 882810541734133802) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361555) (lf 131952334995500) (lf 7305676355290286866468) (lf 10537361555)) (node (lf 136901614280857) (lf 1116978477548273692) (lf 136901614280857) (lf 136901614280857)) (node (lf 1990851) (lf 9150593980134220103758) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 1004413780866187334) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3260743) (lf 8560027915313891016712) (lf 13356032135)) (node (lf 1400995) (lf 963883583041880142) (lf 8560199070791429079082) (lf 1400995)) (node (lf 7046995977) (lf 123151745384488) (lf 7046995977) (lf 7046995977)) (node (lf 1135039063399416036) (lf 909804096918732812) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731956871) (lf 3277173) (lf 6567779557548658819084) (lf 9731956871)) (node (lf 8633913991695749628042) (lf 1116971880478670864) (lf 7748542345840383574084) (lf 8633913991695749628042)) (node (lf 8929206034056095482002) (lf 1008926169741606956) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936101522781798452) (lf 909832139095752740) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10537312389) (lf 1080971123154092056) (lf 8560027921910960783380) (lf 10537312389)) (node (lf 12416622757) (lf 963853888912883736) (lf 12416622757) (lf 12416622757)) (node (lf 53332555702301) (lf 9150566947541339553850) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153060609606910172) (lf 891817741525762098) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10478164982626875817996) (lf 1008913530592428078) (lf 7748461263454904713252) (lf 10478164982626875817996)) (node (lf 102816351084699) (lf 1116978477548437532) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638241445) (lf 9298240000213807661152) (lf 15638241445) (lf 15638241445)) (node (lf 3490065) (lf 1044946177043005514) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 120954064461916) (lf 1335431)) (node (lf 778273) (lf 1008906383028650038) (lf 8707854084876131860516) (lf 778273)) (node (lf 1564859) (lf 9298167905236374257692) (lf 1564859) (lf 1564859)) (node (lf 62129454243881) (lf 1004403881100640264) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5033271307) (lf 3227987) (lf 7305712368694143107080) (lf 5033271307)) (node (lf 25841275035655) (lf 1080987068958376032) (lf 8560181060790966075442) (lf 25841275035655)) (node (lf 59928551710789) (lf 1117024657037197352) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856946281) (lf 1004393986301149204) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731940489) (lf 3473791) (lf 8560054939110678544396) (lf 9731940489)) (node (lf 8781505959233624260750) (lf 8043483061248158040088) (lf 1044943972986585158) (lf 8781505959233624260750)) (node (lf 999917328870719638) (lf 8264961099116549947444) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121131113) (lf 860285396503117862) (lf 8121131113) (lf 8121131113))) (node (node (lf 1253401) (lf 1116999920441557020) (lf 8117396136133673811988) (lf 1253401)) (node (lf 9076653869361651925158) (lf 9298122867041077215256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 1117015860944044096) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 990893079467360312) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483200005) (lf 3506479) (lf 7231754255613330292744) (lf 2483200005)) (node (lf 1237135) (lf 113262784528448) (lf 8707745999584586399782) (lf 1237135)) (node (lf 1613893) (lf 95661806960680) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 1062954524547579912) (lf 7449976939) (lf 7449976939))) (node (node (lf 24740152582155) (lf 3277149) (lf 882780301540491272) (lf 24740152582155)) (node (lf 8486322024707295297670) (lf 8264843985735028801552) (lf 8560172056890246201400) (lf 8486322024707295297670)) (node (lf 13893198023) (lf 837769590141796396) (lf 13893198023) (lf 13893198023)) (node (lf 17248952557) (lf 909808494965243924) (lf 17248952557) (lf 17248952557))) (node (node (lf 12013707411) (lf 927848735286345744) (lf 7748515293456293724172) (lf 12013707411)) (node (lf 102816619602099) (lf 810731499300421656) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133398278219) (lf 8043744285419708792884) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 1004423674323501094) (lf 8389615707) (lf 8389615707))) (node (node (lf 101715631349897) (lf 100066497314860) (lf 6272640672762163413028) (lf 101715631349897)) (node (lf 35737953542169) (lf 1080949679992406044) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892581) (lf 1135026961187029068) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 990899676537126980) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4764803079) (lf 3440961) (lf 8559955857719852957704) (lf 4764803079)) (node (lf 10805813393) (lf 113262784528460) (lf 8117396148228301717546) (lf 10805813393)) (node (lf 963883583311200390) (lf 1080966172666970152) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 59930564993069) (lf 860280996711710732) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 85771571798154) (lf 3178861) (lf 8707908112678497615880) (lf 85771571798154)) (node (lf 58827831877675) (lf 1116971880478507024) (lf 8707809059874974351416) (lf 58827831877675)) (node (lf 1728595) (lf 119852807847980) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 765702102982148132) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516071190675) (lf 878301993096364056) (lf 8707809035685718540300) (lf 99516071190675)) (node (lf 64324987412501) (lf 8855247886883911794712) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191345281055680184474) (lf 1008906378532192310) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 1004418177033715754) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627475) (lf 810743601377476654) (lf 765702104391434276) (lf 12550627475)) (node (lf 136351858458776) (lf 7896017197248293535772) (lf 136351858458776) (lf 136351858458776)) (node (lf 7315726437) (lf 9298140915524447191126) (lf 7315726437) (lf 7315726437)) (node (lf 3457287) (lf 1004423676470984774) (lf 3457287) (lf 3457287)))) (node (node (node (lf 22541666230281) (lf 3162443) (lf 6789149491433807593480) (lf 22541666230281)) (node (lf 24741763391493) (lf 1080977171206242382) (lf 8707908131370195288106) (lf 24741763391493)) (node (lf 50033081294923) (lf 981897974504865832) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554573168868) (lf 1004418175020449804) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 13892706443) (lf 3408249) (lf 7453223273088327909388) (lf 13892706443)) (node (lf 59926403915789) (lf 1116971880478769168) (lf 909834884653596740) (lf 59926403915789)) (node (lf 14832672917) (lf 1117015860944044076) (lf 14832672917) (lf 14832672917)) (node (lf 8121147479) (lf 945846088077295652) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 89620666974236) (lf 7453232284685629177876) (lf 1237015)) (node (lf 828761849185206420) (lf 1116976278525181976) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12839366271999406604316) (lf 113254932774976) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1007735) (lf 990896933328093234) (lf 1007735) (lf 1007735))) (node (node (lf 10537361557) (lf 1135002774548742190) (lf 828752499174735908) (lf 10537361557)) (node (lf 9224227823600260169882) (lf 981870486714155036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1062977070777794724) (lf 105014501302310) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3293461) (lf 1062972121162809418) (lf 3293461) (lf 3293461)))))))
set_option maxRecDepth 524288 in
private def p38693 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x524e18980af05e552463ff88f8a91f19c433985daa91b07949c0431d8f4a0c74123548b80ee186c2325489820203f401654878032171414a548588421c340c783a0a907163c2d9548184e618449b28011057951fe12681d103e951f62f98636a8f7093c46881f5101b219c40654798d1a1a2c2ed4c518842063c1ce490192062402596d47918a22cbc1da8b2c98a30f341dd8c50a8f30f3c1dc83cb16c951de0359475808e0232a39c31105e1456e24f84ad22b550c62fe9430a8e30cec4208868a8cb1e343ca877698b7316ca32546f887a10dc282546d8b4e4d44a3087130a4551ae2d182650f8216caa34c22d046e0702a33c2650b6520ce42c883298b7519c1e483b318b5519e63683b71ab551965b68b3b07622dfaa31d45f28c301ac15e545f8c3218543d2433b84e20ceaa2ec25d03814f9e3df93e6a8b717ec14a47e3918a1f8aa2cc2630391515e13a861105715156074830ea8a7196405b82f4a8a31ea4375876285c309bc04e82e0a2ab09bc04e82e48f9b0bf43e651419a9e351ca158d5096ab2d548aa9141093e45928aacb5522aa12748a2515589462d568ac9155095244f21d6c3ad16aa514468e83cd1a4151461d983bb1a612d561d68b6116aa0ed45ab544f80a605f2a26c7950f161cd26e4cdbb1b9215ac6e0544b8f561d8aa24c1910a41511e25284a1260d511601e8440a88708b411b81c2a88309bc05282e4853309cc14c44418bd211023e6c4ad0bd2190c217826f013a00f43e6486f918a21baa1fc22d046e072214bc5fd00ae0a5aa1ec133007e0d9c9c7943ba70e055a3ffc8c50ffd50e636386b50f490a460278290914317bc13588a1113623a4483882111ea0a2ca1bc3cf0de90a660278298a86b10bc25581f1272a4f74a19c87110032164400543180ae0a52a17c5c90b961d5aa16c5c10b861d5a9a8c61b26a150ae3d5873f0cc615bc3b294298d52509e486890f11d510ae3d6841704b610aaa12c7af0851508e2cd87b70b5950862f5864304de02749de82e3283f4dc440d541d8daa04c40ab833b283721043fd541981c61ef43d25417887216a42d38464a82b1ca439587a4a82706a40ab5411863e02c40828496a81f02941714841920e2102a06d40d0cca199c6e2540d99c2198c680540b84e60dec02982968397072c2f785eb2619072e90485e72415071e0e3822f039550260a584f68713106c1c4533b882e4cea15dc27500ee0c6415d5407815a1252a02c1dd03b21252a01c5a70cfe00b40eb8246a803216c41dc9191075201e4878806a7ff06440e440e38e8e1d142ed40df81be004c07153fd84ea0aea9a8c27526a14fee1118110a7f3074c2a453f7815a12629fac74d09e615829f9c5f30c9a19e29f8c59b04b64cec2d68863119b233c46653ef8bee4fb60278294a7d71d0c0ea83e6a7d3107c3a993e78d161e929f2c5a30b2216ca9f1c5a5083e1d543d2444580aa11129f0c0530a114f7e373814b06994f761af813102b14f6e1e483b71aad4f662f2828a8fc3207448487e0a7af048404853d5808a048406d53d3824a03729e8c6c309ad1cde3a587a48e671cdc3c68732a79f085c07053cd8f7e1dda9e5c8e1103d4f26168933ca78f1d7c257866ea78b1b0c9e1c7750cf54f062e285bf08c14efe3af86f6a77b09ac01d82ff05194eee320866ca74f01149d353b983d605629dbc42f08814ed632182fd0cd94ece0cf8156a763049c19653af84ba07129d6c66f275721ac470c8fd11c14ea634e8326a74f047c06e539d8b8e1704179482da73a20b29d2c25d08111f36172882d0f9a21a422053a38e2e066c1d053a1824e02429cfc6270cd921fe43f939d920e21a29cdc1f101a54e6643f890710350a2601e826f05f217c41445397837206cc12353958bda010422046b98d721abc3d253938dca1d541a75391826605629c7c5ef06ce0a329c6c717033614829c5c4350da604cc275538982b24e1e41087fd91d21ff29c2c66d096a042434e84d6a707014422253818e92158204bc5f70525025604b801101294de621d9378a6ff18441c9807305794df69bd81bb02f94dee09d8247036a05f29bcc659016e125a09ec0ab06220bca09dc13d0276091a9bbc437097e11142e08496a6d716a434c84c8800f001c001936aa6eb063c1e881c090f3231443c5373920e21fa439c7cd10e52236477888ca6e3241c416536f8322091a3e9c7d3114123762fe82948f9f1f3c46e536d8bea221a43ac7cf10e94dae3208488a6d309cc1bd8290a6cf220c47e889ea6cb17dc14a53638d9218d29b0c2730521221e21b84448faf1f5c443429584e60a52413c907104d20be47e882ea6bf09cc14c535d91961fd647787f48cff06540cc802c8cf719fc2e0867aa6b7065c0c9802ca6b306340c5802ca6af1d240ee8560a6ab03a408953538cd20324259535180ee0af29a7c41708554d361b7813f06994d2e9a583c107520ef462d534ba696356c1d58c6ca6970ebc1e28c50875b4d2c1d683c7075e2d921d6d34b1ab60eb45bf534b87820ea41df8b6ca6934d2495e84a125a54d2625284ab25714d1e5c68dc30a5636d29a2c25d031e07229a1c1d903ba12629a0d34125ae12b495c5341894e1284960533f8bc21c84377533d84d60a22819d33d206600c401a90e4a0674cf4827803b20654cf60198039007e40d299dc25b0851) (ReplayFast.packedGroup 6 0x4d3aa7fc7650f021aa2a4ed49d1a7153f69a78113299b1fdc431549da93a5334a79cd310b2653cc6a554fb84b61eec9a7885d106a0c0418184af295953e669894f384b652b429385691a86351c9abc5a709da4d5a2c9c59329ad53969a78307106e2182a66cbe3299a352ca7294f2a9ef1eec9a754f580924d7aa79cbe3299a352c12794f19a6252b63dd94aca9df071c0c783daa9db03ac25d54eb8fea044aa74c8ed0d55539e0e881f6a9a71eeca6954e58aee34e2a6cc66719795336a6c94cca9c71d242b154e18d06537e22484bca9b309942d9858f2939533e43288f2a99b2f8c6268b6129b2537c574807f049234c4a6788630fee5332a6fc56729bb099c2d954db8196199c1835473809251caa6ccb61293a3134a508ae900fe34c41ef83c90b1e42bca0991f8a99f0f2421254a184ce2cb2a4ecd51293a533ca5054d784c216caa4ecd511a621ebca678d4b04b6527421554d5a8da0242a69c3c9267553462c88218a99f4f9420954cd822a031c69c54cb8c4e1a0c35554c98b5a531e46688f08ff31fe408954c591221fbaa61c12701295306344830ea97f1844a3054bd82261fe435554bb83ee0454a5cc7f5101152de3e9886ca96b1cfc2a354b38d3a0cb2a58c23f039152be3b288f7119152b6a4e934ea95710a4a4ec863119a16b2a41c833102d51ce2fb935ea8db019c0348246a8c71f5440a54558be618ca9fdd3fb03ed511e11588d8a88b044435487f98ff223caa1ec01b0119187e2f086f50c3e23a42de54358ace1422a12c25d2939508639f88fca83b03ac089541380924d82a08c8ed0d51503e42883e6a7f30b641f453f182961b9c1a753e78ec6179c3b2431d88460c729eec27528d94f6613a946291430d8c45053d784e250729e3c43b28214efe0199412a71f179c9df53558bce4f1a62dc41727e12cb62d194829247129ca234921895a511248fc74727cd247613a947292371074a2a4919965a316a487c41728492436135943c888310bc220490985fe5082483c0412869240e323940e91fb16749fc48ef807e4e3a467c26b27b1231602093dc916f01149eb413d84ee04f2142c26b05090c3620e830c85cb09bc17242e784de0b9a171c26f05c51236219848c90cf095c9aa45ad8b3616b21c5c41b07150abe13682ae855b09b4156430f883a0c3a244c43309110a2e135828a850f09ac143428d84d60a3219ec271067910a620b8428884f105c2134425882e1092274c43509d1115e218845689cb10d427244e7886a139a2a2c59d0a8915262ce85488977168425d45438b3a150a407c867101d21964338864909f219c427483990ce20e23fcc8670ff108ae467822a9017233c405488f919e223a44bc8cf112d216646788b68fef233c3fb400f90b2003a412c85910491fb642c87ec908b216442247d5918a1f52460c8c511811fae46287ea9147231445147d991de1f62476c8ef11d922564778894906f23bc41b47dd92061f72423c903108d229e48188a690fb240c43e48f7921e2432458c90f1161214e4878852906b243c41a48d5923223523edc9190fb522be48c88ae91232464448485192322142424c919109123a647488f6917f23a445f48ad91d222b245ec8fd1179220e47e88828fcf23f43f348ab921222aa40cc90710311f2e48387ca9137241c44d4789923e1e2248bc9230f11236e48d878891b324843c448d7923a1e2246ac9170f1116f646b85bc91a723542de481991a616f240bc8db0b79205646c85bc8457205c1154813902a08aa407c81904551f7e409822a8fb7203c11540658fb601923eec7dd00c91f663ef8064801f1f6400747d58faa003a3e8c7d1001d1f2e3e5800e87cf10641f343e988320fa22a5c59d0a95151e2ce85468a27167c28944bd8b4212f2243c433090d122e219848a890b10cc24244eb886a13aaa49c277292552362d2948ca70316949c054678b46519aa30c27528c151262d39448852309cc14854a984b2508aa53c7bb267551063239440a80b10eca0254078876501aa04c6e728114fde21d93f6a72b10bc9ca53bd8bd64ef29f2c26127c94f0603693c0a72709e49c953eb88324faa04bc273012d111621b8444a70710dc9c153f58b4a4fd29abc58d26ad4da60299368863f108c18f429384e60a4a264c5a909910bbe13b82ee85e709dc17942f184ee0bc22aec5a50ab9126e21d849a892b10ec24a44938876124a9a6c27926990e7e210839e874710841d143a588420e921ffc41f07fd0af613a82bc857309d415c42bf84ea0afa17ac27705e90d2613c8348869b09e41a644f7887a13da15bc275056d118e21c84628a4b169c29245238b4e148a290c5a70a410e76210839c874310841d0435184f20d421a5c27906950d3e13c834e85ef09dc17b446588721192230c43908c1117621c845c88bf10e422f44978876125a24cc43b093114762d3851c8a3f169c28f45b38b4616ca2b2c5a50ac915862d285608abf16942af45638b4a158a9a1c43b2685522e21c948aa90b0f54a4254a58bf64fb2a29c27728a50a5e1398296a71b169c9c653df84f24f7a9d1c4212745528e028936ca6ff09d49bf48039206200aa50cd4b293f15d469c549d82da070a15dc61b0575526e33290b290232044115549983fe091a414c903105151b60c8946d0385212e481884aa92f1bd4a4ac86f11f1)) (q (ReplayFast.packedGroup 6 0x3c7aa05c42128160f64120841f0466070c0b68408a817502cb01c7930f421cc2b00c6c90655502ea05842102360f6c79183b507723112affcf4b0842014c9af85f71e8257f408d83db0e423c8aafec7930f421cb2a05c79308421e84afc8f1f2bfe3b647a5835f06b23a6c791940b2bfa0f6aaffd5f92bf63c7aafcc41f084257e2afec5f70e5957ee1ae8f4aabf30d2c1a4957f0b86005474d935f1e960d9c76c55f787ae05cc0e255f58842108caf9c06b056d57c634286a8abdf10643a088d4abdb1ee46a8c2571aa157aea87933c8dc31b9437047658e821d92af4c0c7049607daaf3c265032216cc3c68522aa7f03cca9f55e58322070aaf1c8cd10b216b410d8548abc3079c3aa8560abbf1ef439855dd8f8a1cc207ac0f501ee00b2aedc5910f8a535aaecc1d903ae575e045808900595756a668428839f030c0e781f6aba707443a083e6aba31c541d255cf8f5a15ac2d655cd84b2554aae5c70503120e2aae4c825102d0d069ad802d06820e82ae3c6830d51571685981a923455036ae2940d19f95716a068df70cd23702ae1d5c325d21c8c99c55c38e3e1c9497655c1ab822eac2968b9aab8314bc29c8de2ab7f33fc29c8b4aab7b188c65155b98a6a56e2292c19b0a4956ee39f8ae8ab7314cc2938b9cab6f2d5449192f9095a4caaadac537268d05160a48145048d56ce33386631a0d30662ba85770ad23062ad8cb510cc62d32ad7c667175d56b6276851c964f2c9c2ba857916352c9e5c78577164d56ae26484d29aeb1d0439f8d74ab53094c3d783bf0851569e20f81db048d56963a08df2aaef0624abb55a385b61d9aad0c2090275567e1f4934f2b3b214c42e559b8c9e0bcaa95d401061953de12d94f6a82315ec33187ab049e54aca088ae8aa67092c3d580c72a6518e631c85bf0c754fee12587f710164feaaccd52b26ba0442acbc463099156560b081710059204e4098110ab27011406c559189da1482ac2d58503c20d22ac7c05d055d56169ef95850695563632b82f4ab17054412481f4ab13093ca9555878e7e1d92ac2c6e50ac1560e0eb81650431560619893eaaaff04fc1a4557d8336148aabdc1910a4555e6427891695d31eb4574455f887a10ec2af55778e0a0e22abac08f2ae700740be55718f56092c33280c5288955be4078898aadb5314089556b9a6207da692c6651a4950464658781282155a6276938caacf1e043b25565808e51b40165563a8da0232ab0c61708c5557e42c81d30e7e08ac2888546aabb063c0e2555b8f8252829ced3610526004c9ce5531aa6212eaaacc8b11191555e9a781f72aab202c431555381d60442a99c6632a6555463a188fcaa9f035ca01554d83ae0764016554b848e0e6418f48138fea204a449c8b1112552f63138083297955260b681c4aa8f111c25e55458f5e546aaa1c70f0f49550623f953f8d1212ea370c6e10f4954f6344830caa77014c9af55398fae2052a9bc4ed0ac21e5429055358f822cb2a99c0e90d0a5112a98d4c5022154be0748110aa5b1e7418f552b8af254a63d685acaa4f07443a083e8aa4b193c178536f8b4e4dbaa91c7af2a434d3ca8fc7652a3b23dc42e551b84ae03246a8415d82d2057401655198d0212f2a8bc2db07d154560408112aa2705b40e354ad84b652b26a5c7b91a9554461118d50aa1f2094438550d8e8611fc2a4550ba6b60e8aa84c0f30979540e1268579295953f63aa8564a97313b42b254af831e0e82a4fc0e91aa1527602680da9aa34d3ca6681109a9754146a3d4cf0d511cee33187ab0af6074c39f847f0eca1cec2a44d39900e2042698c80d12291d9e0ea874307d1046e698811b1a961d9c69c4d43a9720442698c11b1a963544698825b293e52b2690c231047e070a686c18f0745313603593fc95d352bc2d6491b84360fa208dc11b189a1f1ca4e94fd1a621f1c2d184d1099634e45748d3d0106095c07581130fde1fd441d889110c210949a783b105821dec690891b097612f42108d0d08fe11243488d471a861d2438b87a4a9fb53f46a854ff8c224ff2a7ec11b189a13442658ae91a7a020c0758d310f5e095ca7e54f9a99a4d3aa78c7af269d52662fd82929a9f07742b14be38d0612ea507c0830225283630d84628d5b074c2b9873f0a91046e3568d390236352c3e48767a9e253e45f1411b9a721ab43d38d4f189a1f046a88d310cc6046c5748257269e218439ec8ed0c3f189c353411b989a353c35687a70f221e4c69c87c10c3e34c46a886630c4e1a9c47988652a02109c12983a707622d84690818f04c24d140e2811b29311cee42c89128c3f34c46a88663141e28345f1857b2a0a217443088f711da1d9c3b287810e7a1cec30f86a4a9e74f2c33754d984ba05b410c514185f20fa2692c7ab29fe52a265ec1e70eaa158a356cd39197a1ab4a798be28d5b31346a786271a7234c4a82886111da5364353c6ad0ef61a9a65ecc4d1a9e189c69c8d510f56198c35688f1119a32f46a585752a0532f669c8c4d1a9e189c6a886630f561ab447888cd111e23ac47b8cbd17c6098469287650f0245042c385b29a4b159c2d94cbd9a9e354433187ab0af61d9439c87810e82450469281e7197a032c259847d0ac6160c6a59507849e16b2a82c24d2a0153c6127857729e1540e2d6825b1a6153fe46488cb11ee23b4a7f55018f72) (q (ReplayFast.packedGroup 6 0x191ca4194408187030c3e542e5a6e20b92684c2f11a120bba793cf270bca178c7754f279f8617c47844e279e4e389c0e0564d8b9219d2b25c69d0cf13f862df85c90cf13a6e20f8421027e0d42713ce9b1c4e3eb47e195f508e23882713cfe108ee389a7f0ce9b1fc257d42358e38ac9302ac17b5647813a0342713ce9b08d257d47135645883e108c32c80b705ed590e01a835d119d3c9e0e08f27084610842df82b8ab6b58f46d895b5170959060088886ac7f191c244563d8a164d1c2948531171158ee2e484969e4f07047938886ac5f14dc6ec4f1b8bc20d7c78d561d8fa621daa2bc52b1bd94e1e39683da9e971eec2b48c5a8fc31f8499e4f458f2610843d0872d07b93d06098835b270d3c9e210842300220ada78dc6d5070d3b663ea88229d371084211861b00ee0afa72cc4210846515a684c5c900360afa1f2c64d27ed07060e08f271e363a6c1f28f4116a717d422243e596a63b642f28e59104223a468483531e960f941c34e5996a63b64b178e591e363a6c0e08f271a120d4c9de8f452c1317e42224f3b811e3cb600d80da9c2f108c19141c19c2e3cec0e084a909563d1472c8f2388461b0c61fc125065107065a98ed9008617c478d8e9b038234241a993b710e221b441288e905160de47918f4b079630fa70bcf1b1d3613fc7938e1708ce3cb270bd6091e363a6cb0e8f4109fe3c9c3078e16ac6f1b242694e1784821e84290847508c601b470b5631813e208c3f580d2ac3f12fc9bc561d9e363a6c239961cac133c6c27d8e9aabff01b42314f35814a191c2454f31842e103a78dcb531db200fc1358d0906a6108c7a585ef1e6223bc1458f351e360bec17c8323064a3d1472c86bd023e57fc7a04f319e960f945a98ed90bde3cc401f8d0906a637fe41188210ffe23a46ff4f1f8d7a19ea6ffc1590dee1d646ff43878e3e1bd20e0cd091e960f940e08b531db20e1c7a085e506a63c7cb0495fd050d58261c38f4116a63b6416896091c2d57fe1688e169e3f1c7c7a54d13824e023a0e0c3871e82342420f87930f42108c79a8f1b03823a6c1bc8f231e961cbc3908d6d05b6344a0e0cb531db23cd478d82f91cb2108cb1881c0987f0f9437a41c19e622d4c76c803f1e6a3c6c1c38f410bca34241a984231c2e0b44145881b108207041b58f4b1e3e0f9419e82db187d07061c38f4116a63b6470b82d1029e09041198f23038258da1c3cb531db2108c1c38f351e360becb1a8f449e6b2d4c76c96172a4a57fa1c3cb531db20e1c2f78f4a9bff07ac20f840e870f3d2c5a98ed91a120d4c1c3803f051a208447488230ffe3cc421083e51bfe33021f2c6d507ca3c7a798c13302623cd46658f1e9bff34241a986f516a63b6401f81571bfe0eec7914dff96a63b6401f8d0906a6108437a81570e36067c1ee4ccb883e1084655c14b0dce0d424e3c04b110d1c763ac840e87cb107c21086cd0da60d440a58f34870f3a6cb1d8f4516a63b647a585ef07ca0e1c72c82ff2c3d0f967a5841f0eb21d7c20782151e750e1e74d963b1e8a3cc468483731e3e3d2c36a8b531db20de479183531bfe1e6c20f8793082a10843d0842301760844b0b840f1e361ddc17d85671956271c6658cc117920f941f1838703f2201438e873119ad1c762f7826b0e3a0ee446a82870d0e5722b1dc4232c6b1af4192561f9e622d4c76c8d0906a64ef4b0f94f29e63190c7988f1aac671f9c068562d8eb219d2b0fc4af2c3e3ceaa1bc4232c012d4ea1b93ef1a122d4c1be8e9a96a72d4c7a08f4b0bc23d2cb198f231a120d4ca188f27008258b41b88f1e96a750dc2118b532c63047c1914b53829e50dcb0b8f1b2c663c8c120841f0466108c70b81c1034e2dbc5a982db1685585e20f84232c2d50deb198f23083e1e4c3d084231e9658d4b1894371e821cbc3908d6d1a260b6c78d963985e20bbc2e08013052950deb188e591a120df474d80391e960dc478f96331e460d4c120823328624d9479380490bda385c0e094372c6f069c59756319cb234241be8e9b00723d2c1b88f1f2c663c8c1a996312c5958d672c8d0906fa3a6c01c83711e3e3d2cb198f2306a658c4b169437185558c67a585ed2c6158ce1bb8d08ac6350c4793562f884604941915525883e108ca92562d8daa04c4b15833b108621043ff88f502ae0f3437a562b876a0eccb135629a922055aa1bc6d5026258a419d884310821ffc47a943702ad58a61db83b92c4f055ca4886f4ac4b084420456238bfa0a62b10c5fb0531587e256961d89fe3c9ab0dc09d01a53cc620f84230c7a190417b80b71e611f9e3f3881eac331c7c08d561781560bba9c3c157270e233ab0ac60f08c5583636e813909d157e60d58156a81757f41454d09a8163c7cafc8d08ac0b0a34afec6f52bf723a4410540babfa3b64afd8d098842108ca058d09083e346cafe8ed919620b6c78d82f105de193c05595ff9e8a0bfc72c55fdac263c7c14b8f272c1a502c2108f4b2bfa3a6cb0280412bfe347436a833b108621043ff88f502ae1bd40cf83cd07b23c8ab09c41f084258461a583490b8600549af55ffabf20d7c78f55fd9e96107c210957f00a657fc78f935f06b217dc79195fd07b558367a585ef0bda5832b07c04b26d9583676c82971e4d582e36a86f4a817502cb04c4232c0f049c1915605883e108409581310692) (ReplayFast.packedGroup 6 0x9b420a8e1b0262356c7b58e03205a0bec146881b10461ffc437815902ae4edc0f5819f049212a473a805d03421f2c05080a31a72073a6adc1310be2010c36a8d5b1bfe0a326adc1c10846356c7714e1b9c2e17c402181c104da3d447c38f8b05f623bcb3988231efa21bc9db84a9093e3dfc7bd854d280e12fc2338f769c2f386c75383671f150b7e0d681a51ee239ac7588e1705be3f247e7803f034a3dc4098835b1cd6585c7ab82fb051a1b546ff42df82620d6c0e08fcf0daa3b8c16282c31f86388408f966c85bb0b7c16e82a29dc700fc2f78dff05150a8e13682a10546518a76ec24d2aad3a6e09280de9ceb391c73a8e3e9ca71b54098882310421ffc47481570a721bd270dc35d06b63b526fec1390dba13aa6adc2c51c360c8a687c8e911c52db619e8845102d2316432842887cb1ed421441ad834a3b8c77581ad1dce394c20f83e5118a589474a48c587ca394c09888c511f23c5436a835f16d923163ff8f15083e23140f5840887cb394c20f835306f23a5478a813100821b545b688f90ffe05640f583e5081d2db62f68041083e1bdc3ac840f03d6085c0ac8f030ffa4e3c4368f0f276e127433d8ef70d7602b43268f09092e11a45b643e59e2a1b542f6804102620d4c2178e531bfa07043cd8793082a1d6437b961711ea23e447d8edd10821ffc437833b067a05640ab93b703060f8c12480df07ca1f6c40281f70ace12743bb8ef7024202b43268e11092e11ac5b6c4bf1de10f9613680a100c2003a0d6c1ad0bda3c520d6cee307ca394c74a8f3116da07041c183a70f2608cc21087a11e2a3a6c77e84fb0e6216cc39181af035a356c6b48e110f7610846ad84231a1e394c090949f15dd3a6e36a81c1070604e474d4f31883e0d4cb124b6d9d2a07041c183a70f2610843d08f150e621c8c08d817316d93a6e19d884111ea332e39186f487cb3b8c0e08383026201041ab81ab02ae1fec420833b0daa3c520d2c1a52c220f9478a47a3802a008c9e943e5834a584472983e52c2e3b721f2c1a51996584477e86d3204e394cb3c83531dd6592474d8e95083e10841a880150256008c020802b04f21e8c7988f0f07ca14f427588a510025952798c1a51996584477e86d3204e394cb3c83531dd6592474d8e95083e10841a880150256008cb3b86f70eb24e3c79847a39dfa1b4cb3b86f50e360b6421781c104da1e6c3d18ef70c8e59fc2de967d0c02181432d947d1e1159fe02087fd2ca959f621781c104da21b42de93950c02181424f85db1e1217cc7875677808223e43ff965582b207ac070564999963bf43698353085e17442e196491dba59dc78796552d021bdc47a889b09d614f49fb8ef70c8e59f2b2ad6771e1e332cb2a8e950ba2170c77e86d306a610bcb3f86f72d031d64b34567f91ea0134b248edd0f3608ecb3e86471dee02b41f285610427084c070567d838209b440c86051e1259ee35e8678acef59dcb2a967aacef59dcb3dc3731d2959de2e88ccb1dfa1b4c1a9967711f21bdc3ac967aacef1b4cb3b567b883e1d7c798cf311e0559e6665841f084255fc20f8409042e141ab3bc8a310de13ac9ca853d093e4fdc77b5611883e10841b89610ac270db4b095675904e0ab2813c1a5204e17842f68fc31dd64fbc7355027834a3f3c2f18f151d224fbc81341a5834a17c470bc5ef1f9d06960d28e16ace3005401180dcacd7190c3365437808a023c79dc01b01b9399e0f580de9c7f011479d4e31802a0bde01180da834f4edc9d5866c834b59ac0d281251c9906960e082f705820424a1b80432cd60d84145882310421ffc3f188e9034e38fc0d281c10086042416083610516208c3f181a71ce90696665811f1c6204cc369939102ae1bd40d28e669cf71dd433e4e6799960cbc20f842107760f346a981d10a0e159c0fb880510a20f9cae986d10ded38fe0e0804305820d8414588230ffe332c73d8e39826657e217bd437008659ac17b8ccb1c72049473d8e4d1d220d9cb39828a9c7307041618e391c9a047c7054e398382010c665826d1c723a1473d8e671c7e3a441b3967311dd38fe20f842108460c9435e8e8b05f6397c1b582ef00460d2271cc1c1058639d41b381c10586010c6658e1b051a047cb398e309c37585c0e082c30846047c1928e391c361af417d8e3ea86f59ac17b8ccb03823f0c7358fb91d6200fcb3794371f9e59cc14582c32ce159ce36981331036208c410889b0ffe23a427481570a621bd2b38c11f1c41069e02e81a7010d59be1b38fceacdb108c35e8328acd7107c21083732afd59a62e185d10cf9592620f84232c91599e3648630accb1c8437a42f788e60bdab31c015003a344ab30c0150046049406d4e758242391a17bc41f08420bdc1a9957f1f9e0d9c75842f799963ee421a8e6b03821814162826d083e10842118e75069255fc1a5812b00463ac436685d1007e0bdc4678f571036226c40c84eb0c86191c29e8fc907ca3eca73ac1c1058a39d4467803f2cbf0dcc758565d9e463f2273ac1c1058a181440e87cf1cd65974315869d024a39d2b2ecfcf0e420dac7c8565b85fe4cf2b2cc64326a9591629f848aa7974f2c3364e7588460ca272cce6b05f23d5a713ce5f2c8a39d20e0c1c11cb2389ab2bc21101c1595609881331dc6332c77e5653813a027c7ab96451f6559461b1828aac9f)))) (q (q (ReplayFast.packedGroup 6 0x386c41088e90dea1bdc3d4826b0c7a10d440d88191136172427584e90b3a142c39f84631c8a10742869090883b1c0c135809d12121f2c20e8687030e03bc15484550fb21e22722d099218e027422a87ca9c374ef41468e1785f2426215fc011002a00bc02a80570096110c2a086590c9a172431e86d3086a413c83c906720d204cc2f382fd04de02746fe82e306121b6c27488a50fa6211400785bd06760aa41c082bf20c91b6e285850d0db537f62e4863d086a20c441788a30faa234c274850b08aa1b6a2a0c54111cf239c1ae835f209d239e82a836720d115061a986590c9a17442e486d3086a0d3c1a683e1083e1504827907920ce04cc1b2826f013a394c8358831071a228c3ea906509d2018c28586db88c641ba2a0c6590caa194432685c90c7a09ac1b385ef06c6383c830905320ae394c1c6882f20a2234c302902720bd0606221804b00ae0154017801500260044831907b1c96391c0c090d30a82438c17f86db10364ef470b835306b60d8487090a9216a1b5c47385c90ca2195481348e79c8e392c24b84990d1e4e4ca0a86370b9618341a786c727c51b6e025805520c604cc02b907b0a82438c0c090d3002a004c9b8889b0db60d4c1ad90a911ce126429e84eb0d9a4e12473c5d10cb20d3c84d83e11ca51b6e44d9371009600bc02a90630266015c83d854121c60604869826b1c8a392400984351efe0b7c0f781ed03e2068c47384990cb2426c04e8e5312121f2c077822b101e215c45c86db2aa213aa473c53d0a5e139a2a0c04b0302434c02b907b04d6015483181331c8a3924221802f002e00540098011086e10d426f864d093214f42a09371113613ac6fe84e70b761b3485485db1e4651c484d809d22aa0b8c3e583e101de239c0c3834f21c20d4c70b88230ffe05640f781ed0456215c36d45418026012c0c090d30c9a126475e805720f601548318133088600bc00a8011103615041ad90a928e2512a2a0c81b0ff619347238e4b02b2055c0f890dd0eea3b8c2a986751c2e1a3c0d590e1216a1ae4a0a860d28f90606025805520c604cc7238e4b00ae41ec221802f002a00442a090e321121f7c86e818121c2386c3fd8157035642d4a4fc7752b1d409ea0a86369c37027c1358133086a226c3e588e7204e16dc70d502782661f7c86e8ee31c8e392c14688230eea1ffc0ab81ab2b1e42d23efc09f026607c4252853f02b21fec9b9889b09161f762dd84ea830304cc2f2809f04d6391472484351dc63c0c70b909b1036208c32393710f961ffc8aa890302b2055c07781ef03da060411587df10ae1b6c40c90270c061f7236dc6db0dba0f9a844c04b0a82438c04f805720f609ac02a90630266391c7258443005e00540098011086a0d4c1ad8361215242d4a38949f094a43743ba8f032136191cac790e10bca385c40d937122aa0f841a783490d9a0e348139088ab1f1aec33a85c90c961924a0a947ca93f004400a802f0096110c02a906300ae41ec2a090e300260d6c854947106a6527ca254e1b89d2142c2868e1aa93f027c40d882326e21fac06981eb03e243743ba8f032136191c8aa83e10819512e1b090b506b642a41a98e471c96385c87086bd0dad1506025805520c6015c83d8443005e005400882ff0bd61504a4f944b2779527e40d881f26e6520e4708ea0a8970bfc04f84a70bd604cc1b090b506b642a41a9864104d6391c72584351c2e438436b869d0cda237c9b987cb1bfe12d44738461089a4322473c6110c1e422403190c88daf18d431d85cb0c160d3c1f794148a83129c32085eb05fe027c1358e451c9210d43f287ed0fd64dcc47388231bfe122c336866f1c2e14fc2a0869d0f561a0ca2590e10c6a242c30088d50dae20529c2c34f07c20fac9c2547185fe0be4871909b0c9e3c52a1dc60f08c14e16729909aa05b174417a50278c8e4dc43e588190552240a7c3c3eb28a53dfe9c493bc9efb226c3fd4f7b88be41ba732c5e706a60d7c834834f07c20fac833826f1cc93dde230906e9ed70f841f5906906be0cf27a8c46320b13cc6369863d0c8e414c17a83e107d641541ae8139067a37f445188429e47193c78195e105e93c561f582f49e071dd47814f0f8e921572781c64f0cf93bf620182f49def193c33c4ef18622566a771c2f91cf6193c84d4e178bca0a3499e835b06c20b1485490b521120e3470b85cb05793b3e36186789d7b193424b4eb785e617249fe4ea78cb21262750c641094e37fc9c28e91813e129c0684e8b86a61bd26ffc09f0c8237fa73ac36b069e0f841f58e5320a5399632194831ca5397e1f083eb20ce394e32182fd22a939361c682bc9c4f1814ac74e1b88c6432270bc35306c20d341c690b49c0758742734dff894e12226adc38d069934e645285259002055a16fd43b2779073e38b8524835b17042df84bf08c2006c24b41a180860a32051c03b006a40fa050c1ad05be06940508e651c9a3a441ad81310be2010c21781c1083e108c36a80a31d16394c146828b05f6397c71382ef093e190404c93b7054651c2051c6d506b604c40e084231dc60b14b1a8e84814306b416f81a51e46585c2f88043085e070413682410f42385c0508ea71d423b3c76a82fb0c861b54146881b1046206443786010c124edc75b849f1d7a02b425f84952b221172050ce172c2e17c4021842f0382) (q (ReplayFast.packedGroup 6 0x6042f780650da6012c02a802f00260304077905706c60a3441082e791d2332a077c01300aa012c03280c1026e06042f786d3088600bc00b8015002210dc077933d1036208440e9371113623a43e784e90a16143482c84630b9618043078e7520be418438f862b0dde1a74b1640ef9c1e382c17385db0dca3934077905085cf03042f786d3086a172c173849920b60dac30085cb1c1e382c135834f069a0f841c8838d2c9e414482982c507f2417c30594150f4a1b1c31d42e78da6137c29e84eb114a20cc73a90611cf6140a09bc1810bde09ac03286d30886012c02a802f002a004c008843509be04e40999055018204dc40d88df051a4cf41a9836320ae0b9c24b84992726140c73d90610896172c3008e75069e20bc1f588d30c86414a225ce0f1c16112c82f82c51c9a4142225c6350c6e1a3ca0a42e7818217bc146836320ae0d4c99e826b0da610d482d82e720c239ec82e86870a7e22143eb8f310fa6205427286010a16118c227905885cf383c7058641094e19b434e86d70c4e417a09bc01300aa012c0328133027241540c085ef04d61b4c00a8011086a4dc49b9889b026e0d8c82b82e720c239d42e584550932416c3208dff103212d4230844b20b11156369804b00aa004429e84e50a16118c286905885cf04cc02a804b0302019409b835326e6004c09c90551c1e382c00a84df05ce1dd43b8905d0d0e416c24c95e1069e115437046878a7e3cc420e44558982125a173c4430cf904de36985ef005e004c02a804b026604e482a80c1051a20844749371088600542f786f50e361bdc3ac80c10cfa418438f872320be415c73a836b0b9632dc31884a70a66416c65d84cb092d030617c8f1520a501960c086d30886012c02b8055005e005431e85c90ba2019409c813320aa413c2f780c1103620849b888e9026e1bd438d871f0c6e417a09bc353069e0f841f5905305f24552060c5ef1c1e382c2e885c901820d4c1b1834f069a415c1f583ef071a414c82882f9267a03be162905f0c6e18d435a941480cb060409b85d10c7a1b4c025805700aa00bc00a8011086a0194827905b04d617bc04f80ef103603041a988e706c60d3c1a6905707c20fac1c6905320a20be48aa933d2c9e20c415287d481df172431e8435113620643e584e90a1611547a840c1a77a0a3483082f90c9e414a032c181026e172436984430096015c017806506be030470a8e1120e20afc3ef88a5113641d440088f502ae06ac78d906b20ee03bc2f3949f20f103be2e486f50e3618da060c18100ca0d7c369802f0bde03049de80ef05bd03060c085ef00ca0d7c13886d301820aa6477890d01df206c410889b11d21a1a060c02f030217bc032835f04e204dc2e4863d0da6110c0258011086a0be406090d1013e0aa447a80ef10310aa61af86f51e361c6c31b90de81df09c447a88410f960cec1c082ab057a421a060c181026e012c017864f21261f7c9e2909480cb030415485ef06ce015c025806501de04dc2e4863d0da6110c0178435114a23ec40b84e90dea1c6c173860308aa1ae447782f90c6e437c32790968d73172440d87cb013e4344a3e90ce85cf00442e4850b08c6012c863864f21220be4298890c818300bc15485ef06ce015c025806501de18f43698435100220949c8815711de0a2c0f882f90182003c17385bd11d21f4c343c6f50a8314c427442e78b92110c0258011054a06ac17386870c9e150486d4687a116393483e45419e06421c226c31127f90b9e857908d1e0642ca154c0570096019407781370b9218f43698443005e0054008843520f241c4834864f013e419c15f88a5113a227c45188011066003c4558883083a41d436d844d102a0aa483583652bf10aa62e8863d06d60d3c1a683e1071a0b9c1549064889b1dd4324864b1c2238542e885c90bc241dc226853d0a8206ac835836b282a0d3431883910d7115060ab81530dda07ac29d85ab0b2d11362e4863d091a12d4230844d20dd107604f84a52c890afe025805700221b6c27440ef84d609bc83c864f20cd019609b85d10b92012c02b80150022137c03280ef04d641c48339069094e0fac1a8938d0db62982077c5e70c7a1b4c21a82bf01de206215fc065005e17440258057002a1fec40d818720ce41a41f5834f06a60dac0ab81ab20d5061e17f88ee81df00bc09b85c90da6012c02b8011086a4dcc44d84e90a16118c07787cb08aa41bc86082ff0bce23bc411881f0fd6520a077c09f089e4302032c02f0bce18f4369843504de0bf40778065103103be17e809d04de00bc2f385d10c7a1b4c0258057002a004440d88ef20d237f48aa83e1069e0d4c1b580ef20d5019604e826f26e2455403282e2826f174431e86d30886012c02b8055005e005400884350c9a19642a082bf065e04dc827907920ce04cc2f382fd04de02746fe915505c60f841a7836b20d603bc032881881df015c0258055209e00bc3fd95f880cb10d444d87cb09d613a40c380ef055211549f5885300c904de15f832f00220054017805500ae012c22185410cb2193431e86d3086a09ac2f7841d1c3604cc09b881b10423834704906120a64dc440c88e905fe24248aa86f70dea1a1c3a087a90dfa236c42983e6857f012c02a82bf083a04e40999054883b17bc0088015005e015402b804b08861504369864d0cb2) (ReplayFast.packedGroup 6 0x1386483902b1e623fec04f8e0b0cd61e443cf85a502e605c427f84fb1f8e402c39684a1007a17b49db88691a7a13846de85a30b4a14a46dc4d3d8b52169c335850d1fca522c7a1826d11361b4c7988ffb0866382c27587cb00b60174a0b8e3d0b7e18040de881926be3e9c2418f0d0e460d8c69e4907a056169c2d28ecd0072241c828843d281213e47918f851f8e04c42929394a0a340ac76689070072402c09987df1f8e4e54438880102ae0d4c1b394991e191f7e7058243046a1f7a483cf311ff6382c121823509423f1c3efc5f9138e070a38ec71d007200f476687df1f8d1c768158e0b0b4e169438e87df1f8e17b4725886d11d2241c805843d281205047c2817302da13dc36a85c32a763c341ae86f7204f1d6420949078ace137c28047df9e623fec252866b09fa402c29f87910b461e7c2d2872d1b7216942948dbc8e3b159c05d8f311ff6169c11a823d0b4a3b3410c81f1120e3f1c21b94311e1a17bc1b387df02b6402c3ff940911f23e1436a80650dee0f8438e490783e23cc47fd84a5120e4e547c288711ce62004805813302a53dee9db950f03413cc67988f6b20153dde17e96589ed7169c2d285a9092a124c0118f678ba213da292c52510e13d462d285a9016e196424d4f318cd614347328fe49e47169c2d2940909f63e141af8ecc9dc7169c2d4847508be01b471e4e078b4616945ca847f1c0d2e562d185a91729382e2d185a91dc6134c70584d49e371dec2d64b9791d21bba5cacb950a522e5a771c66b0f22168c3cf872d2c793af6a8e87609ceb08d411e86b92c420862739c5a70b4a1cda732c5a70b4a16a422e845f0b92006c24d4e5f87d6102272ec0432bd64eda725c4ab276d381e5d08529174934560ab94910ded2f7e2d28ba50ada101c5924a0d8ad615a45c7466b941a345412182352a9234545ef8e4b1f8e159c2d185a50b2e1d643ba8e071ff6168c2d385a9204a127c6d88da90cd63a24723c12509a919ae24f85e90c8210bc01e892110e221ac3f688e11c8e19aa703c5a50b52501c2499379092a18ec744863d0b923d9c00d9025282e0bf47f284310bd2381c9d689209c97090c11a84ff0389391e04f86831c953916079953c97bf090c11a8d1517be071269fc5a70b4a36bc2b58db697bf40647d3816d02e639747228bdf20561e643c88e5e97bf169c2d28d3f0ada2f7a722ce450b4e16947234e5d82e63e9c2d185a71cba350272fc77706c61ae47864e5d8f22168c2d3879f0e6a378c1e28c889c972e443db80cf14c3093c53085ac9c8f377c2b68c129c8b169c2d2856b0af2302a70dc377082534566fe8e091c160e9c36185a70b5236a42d18db1204a04941908cdd1d12360468a82fd0f764cec708c0f30d1254aa705ce0b1ff61b0c81284a7024a3a22705c5a50b52124c24a8e070b82004c4438fc69c13168c2d484d49c0f16942d494070c763a2425690249bfb168c2d484d29733332c2144b918f6e52a4530d4c70d5528362d38b470b52169c5c885a517322e145308a0d08fe3a248128ffb05fa4de47b34ccba9d22182506c5a90b4e2e442d28b990c762832530c5a90b4e2e442d28b99280e28365c2847f1ff5234e12d87bb0e7e15ac4878845aa3a1d8a421c52d0a663222417c011102f16fc44347d980d61f5e02381bd1a251f560a084f688ab11547444737887a5022381c38106751bf62fd86ed86ee0a4a372c04928b51b6e1b3828a8daf39cca458e5c8d7317eca9d46878bf60df4a9d463b8b4a16a42c9c64d09251506036845e88ab169c2d484691ce611dc22f806d1c0d114e3e08592889715ec063824b0f565444aab42bf8f5e1cfca9041a78c8217a40d3418180ee283209bc7c30e6903063df873680cb04c436a835f02ae506c19e40578182012c02b8055209e0604032813711ce0d4c09986d30886004c26f8503057e41c424c853d0b16162427588a51066103472f867d20f10afe025805700aa413c09b836520d6239c1a981330da6110c0178015002210d404f82bf114a227c3e98845110639ec83c85e70c8237fc225826d04de4194833838d1ed60d22225c4b5001e114c2de42bf80ae012c02a904f026e04cc3698443002a10d415f85cb0c02399473d9078826f015c0258055209e04cc3698013002204dc83c844b11461f5c27584e90a7a142c24c90711bfe143425a8f7a8897015c025813720f2179c02a904f02661b4c01788f90dea0aa483b844b09d20afc286860f20dd114e30084531eed112e45288010a72055a09bc0570096015482781330da6110c0178013026e41c424c853d09d62294400939103e241d42c4867c826f015c0258055209e00bc3ef813720e90aa62f08386826f110c73d40c1855200bc09b818101820d9c03286d30886012c009844b0bde208c47c86f70eb219f478a8e1a88971b4c3ff88a308a90aa60178137030217bc060836700ca1b4c221804b00aa004c15482ff05f2112c37a88f511f2226c3ff845589d214bc0ab444b8bde0d9c36984df0a060ab4411884311f21bdc3ac844b0cfa0cf470d844f87c20bd2225d0a71e06422a156c7ff114615040ab42a98bde0d9c13586d3055103be03182ac818304dc0c085ef00ca1b4c221804b00ae015401780110182239c077828d1036208444d88e909d21bd4285850d0e3e4164b0a905e81df0bfc76790608183))) (q (ReplayFast.packedGroup 6 0x4fc0be41a78906138c2d185a90e3a2e5c3eb908b1f4e38bc25384ff1f363bbc70f81a71c2a1a7409384d89f371f5c320908b000e177c27d826b1fe240947cd84731c493fc6219881b104621bc4838fbd1fa6359436988189f3701ec3eb84a72116001c2ef965b059e0b147958627034d3e569b98dfe9c3f3e9c70f8eee9e5738947ca87d91e5538be84587d71df6001c7cd84ff1c5d3e6e27d8ff1000e177c7cd87910f3e0de40de872d07bd3e6e80186d3000e3e6c167872106c657f499e4fa7a112138a70fc477000d36f67d3866c8faf3ffc3eb8dbd007a00ec7e682971e2536f60038dbd1c86387c4388825204a422478950258bca4f226decfff1b7a21a470f4f898bca4cf270fc00709fe3f342f1902a9b7b011c3eb809f086613ec80780070f22168c2d3879f212a387c00e806b1e9209b43e581391f1240940de84ff1f9a40c439684a11b794096121879f07460d3481285c326be3c4a84ac05b1c3f011c9d047d7813e10cc27d900f000e0d4c70f837b06de3c4c7c4826b007638f409c881b0f96016c84a87d71c8542562d385a900be0174829cfe929163d2270fcfab06a613ec807800720621784369872106fa3c4cafe8e3c972f1c7424184e3172e13ec845821509fe403c81886d3000e3f3482990891e260be47b4902b10e221b441288e9212a0de470f5095a062409482c84090eb20fac37b835d1f1140967d580070f221e7c818872f0e420d8c08d4b9789c6120c27f848309c60bfc00385df211613ec2d185a521123bbc78082150b2e1d648128f1910da1c7c3698b96a113014c844508b89fe00ec01e802f1dde42261be93608e3b138c24185a30b4a085438e505d837a023282cc3790825387e121879f06a6233c16782c505a23d547928e1f06e601ac18883a1056d414e2f185e11fa5414632782f4a057001c812c5a30b52241c717812709a9406630286031db73b6ca458ef49d3f1c7c6724e2f9f6e11dc71744e389063b0474f84e29e4709c440c86d51dad3a7e74f8eb508d2001a74fc0070f221e7c76b872d0e3e13e4791850d1d8936f638f934689c73b0424180071d7636f480c8eb509c63b4c707c5f90b4e16a4b20845e89c716a42d3948b1d3e34f4707805d059600c427c8ec504da027c2198ffb0bbe1904271881b2cb650c474c44e38f96138c40c5019800e3aec805c5a70b5211dc22f806d1c1d36f675d800704861e442d185a7046a1e7c2d28d3d03863b5c396871f1bda37742958ba4890702ec11a823d09063b2476082191b793fee2d385a90c0a180c74f948b1d7536f62528ed7000e1e442d1879f0e5a1c7c6de8c050ada370a7a1c47908da383c69e8eba89073d0c7fd8483094a1e443cf872d0b46169c6de93471b8605b42b68c049b7b16946de44839e86120c7fd84a509fa001c38f85a30b4a404c29f8db90b4e16942948dae9ff7001c23c846d1c5e34f47eb4fed8b4e16a430286031e66522c7eb4f4faade12ea6b2c5a70b52181430186cd9e56522c7d844839e86001c3c885a70f3e16a43968dd11f6e3f4c38f8f4f09061b3429f8fbd08da3f947d885cb08b91b3679582430b46169c3cf85a51bba37b454c85010a5650245d28f75074a06f46b283831f29120e7e9871f0bc210cc2d385a50b52522c7d886031fda14fc7de843d28123f947ba84830d9a170c138881911ea1bd41a9835d29ea3bba7f6c2430b46169c3cf85a51bba37b454c85010a5650247f28ba50b9606f41d094609e9f001c23c8e249ba311cc0034c0980d6024a5cac5a70b523d3ca458fec8907168c2d385a90906375c6e8856d0a5630240b68b949fcb169c2d287d49f8f04fc1a74fa782123e1634e84d89e87001c23c846d1e6338dc69e8fde9e47169c2d285a91bba374423f8db49e1b169c2d486050c063b8e79f948b1fbd3a2632786769c7b179401d828c834317c40d047df8b4a16a4a0347d1842205f2335c1210119001e3ef866b0b4616942d487d11d12501c7fd8007204a128c80c8ee31c7a3b3609084d4800f16a433585a50fa23a24a038ffb0bf2271c71e80071dc640623e8cecd1ff6129c2529025203217e44e387d09d9b16942d4863b092640942e084af138e40643e8cee31c7913863e987d0800f001c27081a90a7e3b3427e900a9dc7001c27f81a91d99382e6e28595180137ce17e961a8cd719ac00385a30b4e14c429b8db08cd7001c0cf87910b46169c3cf872d268d138600387910b46169c3cf85a50e5a1384a2b8ddc89c3168c2d385a50a6258ba228c06d282d001e3ef8007201640ac270865d1e623fec33587990f22168c3cf85a50e5a114427f90190eee14fc3af8df30a5237ba228c0072016382c3358243046a070c2868d3d1fc9001e270902b0bce10dc7988ffb0c8210cc705866b0486169c11a85a5281213f47c28ecd04e21b54098835f09f240640e184a3271e34f447a88f91fca4dcc40c87ff08a2001c0ab4d3d8b4e16a42a0471d8eea165a270c4e120321c743efcfc71dc6119c7f2471da04a13fc3ef44e189c23a24812871d1f8e34d62fc93828e3b159c2708e89204a3cc47fd8e0b0b46169421f849d0e3a05cc0b696211e1a34f469b8bdd0ada34d269ed02b06ba3e1473985008e3b3f1c81585a70b4a3b342838041272a10f4a0488711f0a2004098835f02ad1386812871d09c24062483c4a1276d) (q (ReplayFast.packedGroup 6 0x18743ec8387034e385436b8fe51ba23abc7eb843510321c0e323813d1eb50e1e2da8ef5172a178401f8367070e398c39082cf28150e1e797806b172a16d477a87d910820d9c5ce82b70bc211442e485bf0f221e7c30e83111eb61cb438f8387023623ec412870305f20bec36b8fe9023e19f420380de8fb3178447a87d906ce0e1a3ecc8f51e5e178422885cb0c3a385471787d92cca398a381c26b1e5e178422885cb0c3a23bc70a8703050e38be1ae83631c0e398c1c6934c8e0718740d386d71c2a3cbc1678e2e8b6b11442df829580920a52228c61d08a23cbc03585b51c0e39cc7628eaf1cc61c0c77a845500922e541b287211d1650c47d84e8b8da604cc2f180410dea23e404987ff27651c0e2da8e071d8a398c381836317291c0e2da8e071d8a398c3c8879f0c3a1c0c70a8b950e5e1c841b9811a8e0716d47038e731d5e3b14731803f059e179414588230ffe38e22dac4511e5e01ac121879f065e16d41d082bc889f21041388819067a18f422745b588a23cbca3085b5172a0d7c5ca85e11e5e1b545ce884111ea0e1a2dacf2f0c3a069c70a8e1d0dad0d5e30e86010c0a180c23c8e1908a23cbc2da81a71c2a1b5c3818e0706ae38be70e8e628e071804302860308f238647628e8a8b6b181430184791c3216d41a986011e5e1c0c71794f50b862e541b2835f1cc63a94703470386b60d847038ec11cc50d5e2da861d06aa0d5c3814e8b9cc63a2c5ca4ea59e5e0e341a6801d1c99381e2d385a91c0d3a2e2da861d06c60d943814bdf86ee0a5a5d2c2d105152e761c0838d1ef204c419d4a0dabf60a2a2dac5b51d751c0e22a8e2e8b6b1c0c3018605172a1c7c745879f0c3a1e4439685b51c2a05cc27f8a0c8b6b1c0c3018605172a1c7c745879f0c3a1e443968b9d0c02053c2da8ea509f228362d28ba50b462eac7868bdf14193a96121823503860f4469e94611e5d16d638186030c0a2e5438f85b50b721bd447c87ff1d5e04cc6b281571c5e00e42fe93ed0dad1c0e5ce86030c0a180475281a90e063864762cd3d1e5e3b060358e4c9d4b1814301861d172a3a2c5ce83791c291c0e3018605172a1c7c2da85b90dea23d442086010352386469e8f2f1ef2518409887029acb00fc0ab4b9d8c0a180c7608eaf1cc618745ce84551c5e0b3c70a81a70dae16d42dc84731aca1f7c7f68b951d4a23d447d889b104a0a2c00284eb0a7e13fc7864ec18c3a2e7470a84fd1d7711cc6b24b9d8c0a180c73187250f3e18743c887350486169c11a85a50b52053c0d581c512f62e7409981311d5e5024703cf7929163c825cec243046a053c0e286030c0a398c0d5879f0c3a1e4439a87250b46169c5ce85a50b6a16e42d4963d1c0e3fb4a0386d7172a00e475ad629070d3abe2d385a91e72522c7ed4ea58b6a16e4b324e198b4e16a4715948b1c313a2e3c8879f0c3a1cb4b0c4e659c2a069c36b87910f3e0d4c1b18e631cca3cbc1c693869ccb0134a0b801b2cad398e2d385a91f2e522c7924e518156595a721c2d12c851b5e2d385a90dad38f61f582f08fa301343e84e2f8b4e16a480c4e1d837a047ca3b4a738b4616a43618a729c2b3d0c0034dd18b4a16a4056849a9b7b02ac9e94a73824a136222ac007009e50c46de8eb4809f29cc02781a708aa3942687ce631ea239e222ac45509fe39ba027d089009d29ce1be829089c73ffc29f900e809f138c0d380070f321e442d385a50b5239447fd8ed31d92013c2ef8ed70eee1d7ca038ec1086619042518a7314ea36fc29f8ec528123aac36a85bd11d24cfc7578b9786ee4d82271c1a70d0e529472841a7834e18ec2718b971d3238540d380070f321e443cf8ed70e5a1c7c6878ec90eee12bc3af8dca9a1f3b5c38f8f511d4a190c1378ffb0bbe10ec68784f91d8a10d4369881911ea3a2c14b4d0f8b4e169475a8505085e2484a0488691e463aaa5cbce1509c6069c7a88007172e3b846e88f071c3a3bbc27e8f011e32177c38f86d31eee343c70f4e1d9c3a3c626e8c4ff08e63bba5cbc007034e16942d48b971ba21254249801b0b92505c2368fb09c3f1d7c3774e1d885e3ddc9d589209c2b001c70a81a6972f0df414b47d78da61bd2271c1a7000e138c3eb8b971da6387c70e8f6b201d387e2d385a90c0a180c8294e1d9c3e179413585a50b52387431e84929c3f02747a8871d007617942d285a90fca206c99e8e3d204a0b3c16283531c863eac7a48047037a51dc08480cd03d61254011817c9c3b10d440c86d320613856732846d1fd12e5e0d38007172e39942368eba9b7b402c2348eba972f1f5c32181a71ea2138c38e803b000e17942d285a91ed6125424980130036008c2e485c1282e38546de965b277a409416782c506a62e5c9cf4dbd8c86168c2d48823103e1fac4708dbd2c8d3856321803b0bca09ac25784ad1c2a13fc4e390211e1a401c71b86d3086a57248124e15807617941358fb11aca3ef42188e151036596c81282cf058a3caa70ac64310321b4c7e94b97813a237c47293710fd60b8cb0d830903d64ff40be8e19037a3c923ebc1a71ea2138c7528f511ed2001c38e85e504d616942d48f6b092a124c7af801b0c7a172421a94171eb6180c3eb881b10321b4c7b747d780761794b2d82cf1eaa00ec2f2965b204a0b1470e87d91e391c7617f82f91ed1138e31d81a68907) (ReplayFast.packedGroup 6 0x590eb2183a489df13bc29049058f621bac33189050e4d591611b9380ac8708dc1ff5641809a05f2b1ec27504f20e7ab17c8b111b558b63248678ac5313cc78656218a4214740cc8460ac3b10f421c851c92af09e421e86e70bb525564aa89570bb5276e4ec89db0bb527564e989d50bb5586644b94e0ac2b063c1ea9458abfb1d0c0ea854699e757f467f852719e557f6299852d19dd57ee906846b240d57e63118629186557d633f8522abd713bca2455c98f3a3ef422e944909f65792703c0cb1c0d566e0ee82189577093c55d54ab84b652aaac7c1912b21561e05782f2aafb14e46e148939ed2224c7b555799d7648f2aa0c7412a8155be2c68d4eaaaf0cfc9d1555183360e92aa4cec11d8a11c4473547b8f1e1e7439653b3a8f616b2760cec12766552491153858a563232473c8e7270955261af836723d5550620d87052af2572a852d07706ba4292a9ec22d0ac154ae29a8df58a7237d2a90c58f0a1152ae2bb94aa91ff23dc47f53b39d8245da762cec5276554762c28562aa2311dc2389200aa1b010c9db54f58a5e33caa74d341226e44ac24f912ea94b529485e54c7a1be433c2539048a94b4344250904aa93f182422b5499893e1102a48d0e308aa4182a45c19b0745520e021828aa8ef59d440d5471a2ce4514234914ea8af459c8258471229d512e86f930908d64c72077c60901dd47068e0933aa87b4cb48b384a126114d7e0a3935ea83f0934487541b91622172a0bc03b2c8e1f9c99e540b83a655acac35409a7d6431c23390bca7d711d423792f291cf09ec473906306b642a29ccd399091507ee1f5837e83f307e410d81faa7b300fc99e53d780e60af262ccb3918d60ecc62c53c9a5d242cc23b92c0a78f0d7c8b753b3a42245d41af91e4a66302a499853ada412441c2509214a7570ddca09539f8cca362a9c9c1e707fd4e3e03b93fca2ab01cc8aa53898cca199c63e5387a062535c06f538591ce41ea812c7970f1e409285fd0c921c211a485f535f87da0d3a796c0111e590ebe1d78cc90752335a9a3c3bf18554cfe5a58529168d470629b853119dd45b68b6835f23814cee5a78cff0a5633ca998c20101b10bde02682f6a2ab0e4c15e50dda1ba41b4233906ea1bb11bc23a9200a18302a410080e0a12b004ca1e508b87e20bd21d7c3af07823302829c13f069940c610b80de9fdb04ec0be49059fda2412815c47108ee4bca812c58f0eed0bde10882f702f940660a284f6a01f30c4594852b185d402e036943a9ff714d45944ff191963fb647686a29fd33fa490184a721f53fa6256849f21fd3f6e05580dc9faf4c3499884a122d53f4e6198c790cd232827dec06d08c13eae36a813106793e9e0ac800d01a53e8e0988b9c9f37006c1794e4d8b8616fc1c68e4d003a0d423f0c0350fc13dfe01d8f7e85bf00ec16f4e1f8bce387a7a0c03f1e813e5eafa93d89ef70d7c9eb4f7988464f1a772c60b1dc93abe0a38eae974b17945d24f6f8076596a483c03d120d030620f80c0830f09ac0c34e4b807a392a7b5c0f32a813da60ea950c9ebf095ca974f2f85fa3cba7adc0352049389e1658e268147010c0514f55849a53c27a4c26527fd24862178920920709bc48148ef84d623ba7a1c04926c9013e0a7804e9e73102c799c41303b60ffa721c5f11c853cbe04e864305c53cae2a684989e4b1c5cabe4f238c1618343d2444d8c22113278ec58b1e393c8638083889e3b13b4786c1dd0ac13bd603a845e9ddf08dc11782189dcb19242f985da9db7184c2304ed380e2091a762cec506ba0d6c8d64ec5a31e0d9c9504ec19d824acc1b391929d830d741ad91ba9d7711dc23592409d6b070416282c11f451f8616187e1010d3abe11e823b1d4b1b841a7496f8b5203ec123496d92da25bc2ed4e8b917a227a62dc7bb18b5399633287ab0d51398e07586830979394605a85550931390e0218f7a9c5f02ac17a4e198f1e1e5c3bb4e158f7a1cb2707c3d70389382612781f49c0f0934a734dd1849a03140758d4329cd34f643294a6973b1b5419d4b9586ce0d7c77247038b4e16943814b618b46169c2d28bfd181615a460647dd8ad62e3a390c89b09d11c0e2bb856d1b5d1b5e01f9389051519ae022806b0cd51b3618882ee8b6b14fc3ee841c86af11b41ab445584d623bca0f8902870f21e4411435786ae17845ca43578d9a10dc5ca85b50c3a0d5c36b84550e420e1c70c8033029e090c3c882350f3e06a438f81c30e5a1c0c1a98eb48e072d841b28bdf1cc51b5e2d385a91db50d5e30e8b9d1c2a0d5c75784fd0d9b11cc36643578c3a2e740d386d71c2a0e1c70c80350bca09ac1ab8435172a1b4c69e8f2f0e06206440d8ba51c8638bc70385cb1cc91c0e31e8dd10e063f5a69ec5a70b52522c69e83871c3211dc70786cc9a7b2e5436984350c3a2e740d386d7070e386401a85e504d60d5c7a48e091032206c69e90249c1318f43208dd11e6534f630e8b9d1c2a069c36b804d1e920bec7288f1c8d9b169c2d486cc8e4304cc09887211d5e1b9c7034b9d870e38640d482d10c3a053c11a824303861e442d185a70f3e2cdc59985290e5a2cea3ecc1271c111c862d385a5025604cc27b8eae88a30844a4e438788a217345ca85b51a7a0e1a2dac5a70b4a1b4c36a8eaf2812381a1c3c5b51dea09ac7978b950bc211442e585c906ae))))) (q (q (q (ReplayFast.packedGroup 6 0x9d418f5735a8a60c7aa96d52d07495cce12b934e9c131ec4704483f8d1254fc41f830e91ff23fc3b0564f8b9e593aa7cd4f902295cc6341815aae5f3bd40e1564d8b7e5932ad4c06d012121163d788452b51567e32a84928443217c42d884b10a208841c44e118c5e18b4071421b85b61ee4342821b061a0874111959e843720f441d885310b60fa410d9500907f225c41f4d479c2253da0adc7b91a8e109a0aac15b000a0552b84c60f0c695bb62f985c90c9650543194ed99db20a12530c7b714c1152623f86830f56198c2b7873f0d4623c442c88970a92088c25d56e3826604c494756d787920ec45b556c78f6e1eb46d2569f8d625bb2b15c5f12dc558a632e96c6abd71eccb4f44ef8e1e13baa8ec7492a392cb61328b2caa131a24a844ba5806a2e927b7c5eb1edd1d363a69628aadf1d24ab7555f8e1e57aaa45c71729154e3e30d938eaa970ea4b15533f8b3a557a7a7c5a11e9d2db61388b6c855b04cc156533b8846552a8eac6990d1e0c926b0d7091ac247546c44d6187620f2c6b051d58772355a76dc4c51db51abe35796d6a3834cec8e0933ea397472cb9791d51b115cbe1e583cf16e95cb617f91d2ae57170cb1651c985920b3c8e45729a46e0b148ff5727a4624b8c16291f8a3ab0f245c649d58c1617d431a49558bb625544ea852b139d445e88b82ff05fa475288bd11705f643eab92c2d51052217ab91c651092549fe910927f22cd5c860368edaae3f326c6448531166d1a6e305869aae3b08dc2b0571b8afa21ae45e886aae3307c40ac800d019d409635b9024ae2f0f2c5d55715a2164212b7cd6f92e270ec41e58d68adcf363c2968d9ea107420cb7382d10586492a30ac61505715b06b60969aae2314ac6c856ff96ea14ac6c054c99ab20edc5bd46a98f6e53243545385a70a2cec2948b32a70b14dc9c256f1ade25a6a462c7b904a623144794ff18f6e3fc42d656fd8c165b7e2fb8634a04b5bf481296dea21740e488596ff244d5c3e61986231869314e5988c610766314ab86c173038d5c2e6158c35076a309ab84cc7b18c20ed4629570798562ca41e68c34ae0b5c1c8fe970520f15c1eb8397050582421ab83d0b3058648d2b82c2cd058e4732931d1fd226e0be4931510b85fe442ab7fc2fd2dd140e6b7f9038a2170b0c88557039856316c618570198c2316c63b56ff85fa0bfc8335085a10a493491082c321bd42168429079058a421a842c2d121095bf63c7877529ba5b7ab60d4cf2d815beeb789500adf3367c1dc8d58adef31a462b83b519355b7eb6f84d2adeb41042349048ade711dc235931eade3533cb5d563f814a58fa841d08320ea0b1486c56efa20a0b0c88956ed8bf258b2a31c06328c55bae81b82c520915ba688282cb21e95b9e90e82cb23915b9648690d4a46731cc2958b30a3972cc463d83cd18c1471e90982cb238d42168e682cb244141fe1e583b9198141968e5907f20ee4194164906aa0ff41fc16782c1210941fe83f90b0a39748cc16982c7059a472a919d23323860b2c8fd523385a20b0c91956e38bd2178c91056e18bca17ac2f89308adbf1a6419256dd86f2142283fc2c520fd5b6e36a86f6a0fb425c162907cadb31b4c37b56d78c163fee2f986348fc301743f04c8d9ff630c2421c84319195b561ee836b2aa15b4eb6885330a6a2ceab68cb370a72326ab67c6290c4e371a913d22705960b448df5227a3ba0b0c9135039a0720bec81a510b85f6442a93fc2f924fd385e8258e1720f15b363c7879d0e6153ce17f94f2ad97015c86b56c98bd60a2ab63c5e903955ad692b82fb23e15a3eb5a968e99971ee46659504ad8b4ba417f91faad2b339429b8b44ad1f5a54b475451802e00940704e098c461aaa518c1d30ada3822510ca2114fa26645348a3115261c042b89450ad8711ac8a656c18f721a92b5fc535169d5af6a679500a82f0be4a0b56bb8f721aa2b5ccd6f05b6345ab5bc5332b7d5ad6b4a8253049a2c82b59c73f03a615cc2a356b1ab22165ab51c79d2d455abe11b823f01724d62b56c6510982124a110c22107cd56de2c4877696ab0774a6c492396aa56dc49184af09564bf2b55c6630ec9353e2c38d4ead3f1ed4b4f565bacb6362aa55c7bb29555aa61058268a93f018ca4f56a7808a023ab52c45b00f15a8e262957aad430504280569f8f523682b4ed2e9226a12b495f569b8f7210a2550c58916f125e6550853512f15a6625091a6aa83167caa051eda2f20d7c8f6519586ba465207bc0f700f15a5e2788520ad2b096c127825516315a4e79295b8ad23184c22e55c181ee065c03c557daafa2e22adcd5b92b8157d6b0e95f4ad1f2dec1248bf2ad1b55dc1988d6aad175a2cb468aa2ad1714ccb454c118a4e3042b46c52715195a2e2968a88ad1315ec2b98db8ad0f194424b56858152029c12356838022004c0835681828e0fb41a4407180e21182b3fc65305e559f61989576991b326c2938c8cacf302cc12355c98f1e1e74abd85b30c265722b3bc43d086e1402b3ac9570a0959ce00982f2acdb006c2304d318e7e15cc0e98d30accb194c178565b8ae6360ab2cc52d166558a62c59628926724cc1dd8926acaf0a74ae556558c1618d2b27c01f08c15926132868d0d1e1e3c3ce957b2b9216cab17c24d085151462d08f690e8658ba698c1f51a625142b23c3bf0235) (ReplayFast.packedGroup 6 0x3dc46558fb899671e4c61480a1189e3ac4775841f2cde32ca614cc3d0382107c2118cbf19520a746144cbf8382107c6278e6b034a08447b8840907060de47c84c3d8f26107c2108cbf189e06940508c3d1ee1313e3c98eeb01760bfc72c95251f9130f6210841f0f263bac0e08c3d06f23e441608c4e987b108420f87931dd6346c61cc35d1f9d1e4e21187932c223dc40e08c3d1f220e0c61c841f08421e847648c3b189e309c16d8f572a4a3f243978e371ac130f61bb842306460c9404b829328264d847e185bf1c420044267847108c23eb261ccef11872584c7b84c39884630e4b038e209873070420f842318723c1c61e4c3b8d920c9261ccc3b1de207042118331064a1b247e182cb06ee30e261dc1c10842108c61d8f0785960c943648fc29de3070421084231f2258447b8838318763b260e082c7059238847a18fc29d5f12fc8054e838bd64f2c7b74e37883e514cb0b8fb3094e39aa3efc4bf092d18ee0c784210e2e522c3d283a507a20fec75743bb8c8619ba173c05326c904f671b82e7027a3c1c027850886f709bc04e87ca85cf04f478380971c6e3f0409e8f071de20b9c7fa87df1d0618ec80e84ad07760df476442e79c6e3f047788353027a3c1c7988e8309420eec764837b20423e842f697c3120e0b9c43643bb86a604f478397c1204217b4be1939510d221c44368841100223a40ab86f506e20ddc7c18fa107762e72798c13d27de3c1a778c13d1e0e17dc71b8fc1007a4fb47414ee384da518a71bc13d28623c1a227c5a70b525eba09ec13d0b4616a4723413d827a1f6471b413d827a3fd422785a50b52124c24a8a738b820d5e0098886827b40842f78e83027a0d5c1618f3f0c2229cc227c44f1f8129ce2fa9362827b027c2198a73007604f4135933d089e206c7e087cb2f823b245a981a694e7169c2d4805d00be3b8a48ec127064d1b3605593a6889f169c2d4847708d6001cbd78fde827b04f47b182fb05f229ca09ed0212f8617bc7a88ff52cf65f0401f8367027a3a0c17f809f203a193c3668fc1120e21a4438886d10822094474844f05161bdc48e87591e7e5f1c16280068d9b193c1b3803f2f825f0c2f7826b0d9a206c47a828b1e623cfc778801b089a0aa40034f31858a0b0c003960f1c6d1b367a88ff5086621043e5844f123a3cfc031805d1e61113e1f083eb067a3e0a09ed0212cf60d9cbe08f511fea10ccbe185ef0156401c7c1813d1082113c19e86012f960f843668f3e827b02ac1b3803f0bde1fec40d828b27aa4ee409e8f3ea7ab17bc1b3803f10360a2c3fd80ab2f8217249dc8f3f062231349df8e36a77300fcbe082c31c6e4ee49ea500781560d9c01f8f511fea10ccbe185ef04d639cc1f5900705ea0bbc31e85c906223cfcbe588190ff6206c9c8828b03d60b0cbe457cb8b4e16a4304845d1fbd59eebe680072f9617cc327967a941b17bc50696d8af973b2480e82ff2f955f36764861d034e5f2e74180ab04220494a4e57c9a7aa38da539ce8314e64072be3c5f30d7a19dabe0c13302625f021abc007058a0d5abe2c3670e3e5812be1c6d50da65f067c18e73200d5efe36984ea83c307840a65477a8ee4cf2bdec26503895eee9c781050c355ee6385851c8d2f108c34b87a4a07740ec826835d20695ebe307845c83cb0794bd7578f808a5e3abdbc1912f6b09740e14915922a1d82ab5d56b0ec5245648a8865269d5ece30795feaf6313b428157af83c200b2bd6c68f2ca9547ea8f8428aaab555421457ab84721592a7ec1e729f95ea62768db8af4f17b472557a5904a3dbabd1c311271d5e86bc381f1110a22fc2bf579f8c9619342ae579d89da36aabcdc5a10b3a0294323848caf035e24bc0978caf331f0cba657978f8a5d32bcac0ad274d52dea5b881aaca30b3cb284451815a1142bc9c0ad01b92e961b38ba4af0f16842ce9786af2313ec73e4f7d9efa4e42272c6d30b3a167c2724e8b8b3a167c369978d1d161392bc6c59d0b365e32a5bc6d30b3a167ca5b578f815a00b2a5bc89b09c911062ce859f0da652dc220578d8ebe15f2a5bd4b709c95e2e27c901eaf1316842ce864109095e1e04f8486af0b07c42bf57838b3a167c09984e6af034dcc45d4141828200b2bbfc22f0a3d5df69f78e92aef70224a2c57798c82122abbbc4bf0c355dd63e29466907f03cc41f5773809201ac048576f88421c343d24ea7816e3a9a30dc0770c3557ee317862d0bb549ae00b802501b9499ebb7836706ba4632847d26724d611c48475511aee65444afd461b8c361182bb9d07720da11a48374aad810a020c55657718e26148aac6c3f32b195dbe8b9835f23c55db62e485c10c6d5dae370834aac0b17bcb0246df8dc61b7c3d2576986ce1b5abb3c5f9110d5d961bb8096aec7184415e576187e61d5abafc24b018a07dabaec74b07fd283e12b8a0e82ef05940bb9488a98303cca60575b900e217421257598e121c1c2ed57578c9e38baaeac2572ba95d5638683d52bb95d4e1eb8638aea31c340cd948b0a420e941e993f0ae9f0f54686574d8e161cb2ba5c25700fe5756aea811286670ccc1c457498f2a3852ba3c7bd0eed43de872835f21ed4f1e9e391d0ae8b10841ee89191d6a3b9a183c27d060d5d0e28b807508c55d063858522ae7f1174b48973d8c2e1e92b9dd44304315ce63e285b2ae6f)) (q (ReplayFast.packedGroup 6 0x24749298659016e3a9c795853d2dc64a3c2868e0308ad3d0605b865905e5247625680c325261b2425680c31e0e4a2c7ab84a7251a130414d82d9063e24747a04f57818612b4783928b1e4e135c0938f4188de4272793c0c3095a1b249494f07818612b494981351eea12bc94884a7251a12fca1d801b00ea12542aa82470b6258da762c0b1098612520f0c4ad0186078494948dd8aa6567a3efc6c90c71078625680c3026a3dd42579291094e4a340f0909d008e23749b185c10fbd237606184ad094e4a3409a8f75095e4a442e487df9ca2049c36484dd0b6253520f0c4ad018612bc94884fb094e4a340f0846f251612fc307845d2c421c2cb3341e1895a030c253928d035a11bc94540c3895e030c3ef88dd08de078246ec8dd2326583c82a48dd888a13fc2fa92ae8fbf11b40f0c0c3094e12bc0f0812b231e13fc94e41e1a54a13fc8c8412b835a12fc4438011002658ec23040c3894e030c00987df0256221c2fa929f035a4a9a095c4af094e030c00987df025600e40a79431110e07840d692a123ca3b1438f86d305fe58120f0c03903c2479a095c887025613e494d81ad25451f7e06180130fbe23747a047df9e0e1f7c27c80c3002600e417f836708da3c9c369890d0a7258127a0cf070bce1f7c27c84310186129c8f491e702661b4c286846f016e13a483491d10fa6583c13786430b7a180c8f54f27a6da4aaa783c0c308de42a4778c01b00264e823efc4af08de1f7c2fa846d255d030e25384af018617247838f2709f24a947a08ef09e4f030c2e484a71e4e4a8c7ab929b1e833d049bb4f5788de3c1a793cf07018617042e484a71e4e221c008846f2542118425f92a89e4f3c1c0d48133018600e425386d305be3d5ca1891e723ca19648e8826f013a3c9a7abc5c10b9250c444391e71e830044798c4bf08c13c9e21a805f0a1a003c45284e89e0f12bc06185c10fbe13e44e390a100ae221a3efc9c72145030e25780c30fbe271c78390a309f24282783c7df1e0e13e425392a3092e12fc237929a9e0f12bc25392a5092e12fc778c46f25391f7ea1880c3110e015c23784a71de23c1c95487df25413c1e17f81a912193bc68f387df23c9030e25385f501864aa495981ad1e7d030e2fa84a7095e030c77884f9255e11b40954ef18bea4a8c95581ad1e0d04ae95281ad2539030e21b84430b8e04ac016805b0bea17f425380c323ce06b479840c3826610d401c826b06ce061c7bf80c3103504ae2fa85fd0b7e00e425384af1de204ac95191e7254e078695486d305fe5f12095c01d0256053c24c853d03c206542318f311e4e4acc79fc46d25413cc68f5846d23c93c9e0c3881b11365efc9558f0788da4a6a778c4f909ea126495242df86ce0b7a775c5f5252d3b66386974e9d93095c06294f89d6353340874e6b8ae6502a5cec24f0ada508caac85468557210413686d5026220643e582ab1739084e02680ad042539662d395429c6f15d45744e218dc20d42700c5c30ce9346e0658edc875b0eb44874cc38a123cac2824cbf8da604ccb134141862e4ff208ac0470281043e087821d022932ce1198241038532b63d781d30ae63b72654c0eb2bd9329e075956d1cc50d0e38883a3074a0d0c1ef4ca58f565aaa627c2b9056e17247cd4c3d85fa499261cc82905ad30a617780af2cf128e6386873492d328ec51c802c92cf25a44b3802c98471ebc3da8dca9387193424c49c18baa171c33e49bd8cca36ea4ddc27b24ce4a5c1ad91a88bd317c42f292be8bc717a42f185ed26711f9e01d828d0fce03324d2d5b31a0619a46fd47938b9e171c31946318ba6171433a44158b7e118a1c1c5c90b8218c21b4c2772e6d0cee792938f29150cc621187c70d221e92185c3c10dd60da2153c70d07410a7e88b926d24120be48a241a5858a3d0209ac7931dd610844e181a5026a0a7cb29803b06623ac41538f711f9e0d9c6148cb0854f0704210835b06160a9c65843318f263bac14f803b2ca6069409a89c30382107c210957f1ee20c2c1538c3919610a9e136833706620a7415389bd1db10c2e2108423194a0cc4653429f834a04d43c9841f1cd6589405041a58f263bac6278e6b2c2e3d5c17d965c826b0d4c4e187931dd638040e084150842108c0d28f710706329c660829f1cd60284b0b814f1eae0f8c185837904223e447e78bc7058217bc36a824d050e07cc40d880510821f6c09a833a853f0d4c3c98eeb084600ec14f93bd051a3f24b1a8f26853f06947b8829f02623ac421083830f263bac0e083791f220b04613429f90361e4c775803b2ca610841c189c10846329c0e0826d0f960a7c6134383834a3dc44e187931dd60704211833707063e441bc8eb101423f3c01f965311de206c61189bb053a2692611c1c104da108c3e582a70542308a0d2d65f08420d4c6148c271852108420f8cab1f7204cc0d287931dd6070412087a108460b14191832509a214847e186bd198a30f46614c298842107c6558fb9026606943c98eeb038209043d0842318520b1414e8323064a13442908fc30d7a32bc6568c3d9f9214ac16f4c298842107c6558fb9086a1e4c77581c1034a00ecb29813304da108c142881b0f960a9c61149c38f263bac0e0826d083e10842118c3d18523ac4050803f2ca6313c65489c3053a0a9c6598353050a206c3e581310266) (q (ReplayFast.packedGroup 6 0x222c446855f2ab6296a446c4b30652222c446855f0b1e296a446ca030d864a92287c50f0a8d157e2af888b92ca293a2afc55f1316164451d855f13161d644468a530c62198c95280bb0abe262c9468a470ade12cc4f3843b265611fc51f84cb099a294c49b87ab2be2290c929455f8eb2157c36186308abf157c44589691222133c5294969949e093c3d68a3b0af612cc4f3843b087a28fc2d688c71192224440388f71ed654fc52394fd144e539c25387649117157c527824f0f5a28ec2bd81eb0eb2009c21b8019087610f449b80db124616b42cb88c929fa201c4458a269223157c527824f0f5a28ec2bd81eb0eb212cc4f38437087210ec21e86850cc6508c7f888c911ee1d9451394fd0b2e4c6c23493068abf28ec2af8a53099628fc51d81eb004e10dc00c843b09a224dc06d80c71246295c23f8583148d157e25989e72a6624dc2af84cd147d157e25989e70cc61a143d5857b087610f439d8a4729fa289c65289131222225c476950908da1a8a259d1e70abe26a451f898b14b612cc52986830f5625a45138a3b0af6198ca148ca492d326a42af8a5b0966294c21e843b29fa291c4c58021003200ac01391e7147e1cec4b444b3864212ca4d4c4b313520c8452949a9935217142e9964a9353157c4c591e7147e12cc4d48a3b1392291c23f85710b1e10dc21c843b254a4be4987812108d643324e4c58517c526a68f384b30642134a2afc4b3064212cc4e4924714b6294c8f38a3f0b8a174c33b825f087610f44d494870abe53f40ed8a471476480c33285cd087611fc2a48fff242a0b3c1888d43024a498a2afc9c914b6294c3d58683144e28ec732942b11d6291c47b855f0ace3bf2923c4b3087655bc52389c923ce28fc1908a531352521c955924714760c44333847f242a49e409282f922b14aae2e285d30cf1491e21d956f148e049c51d866708fe491c90a82c321a1480ea438a53139217142e98a5b0cee19940939203148e162c2af52039352294c0158021004e0064842861d24054a9621b843b124628ea951c7f5119616b294ec6650d061aa2949c395057944f621c843d0b3e16844b5922914ed3c6eb7482d12ddd3bf633287648f631ec455187b715491ec63d887b3153d350e211831722aa091a5f1c43b087a3c3a259d1e7147e24dc21d843d147612cc51394fd148e11fc5018efd14af10dc21c843b2292119c89e4a03804e006406e44b389662f8a446c7c729ad12ce2598a4f126e28ec2c78a5b111a092c2c8898a911b159c8f38a3f01d622344c580c71a86222a446c56723ce28fc9468a4708fe3da445a888d26a62722445c0c729cd12ce2598a4717c6222c3d6858914b5222e49b91e7147e2f8c2b382591116295c2d6488b926e3bf451d44b397c6159c49b825923ce28fc51d80eb08fe280c32e888b09663bf606489c89117222c446889111963c6c25d4a03a3ce28fc51d847f126e009c2e98437003210ec4e480dd1352521c064918d22b209f417d86691406446c77e8a5a97c728ec5f180270032037421b843b25231b0c4914a5791961fd4ae64a43886e10e498d846b260d259621e85330a6a149c52b89651ee2290a946c5870abd499e21c843d2453064428f4be397c626a2904c70b2c392f8e8f38a3f126e48245f1922914a6296c3d58437087618c451d8663217a4344ae384a124a723c43fb810ea453020c49b4be3a3ce10ec21e8be3148e1d242ae858509b12f8e49b808317c5482e3e08b2c97c7294c8f38a3f01d62f8a904c021003202425f1d209149e114c4c58a3b049611fc08994c517c5482612c81130fea232ca5485672ced480e2a48968a3cf1a6421c843b020a13222afc1dd0abd478e082936aa3a315ac62d519387aa55728c8c6630d51463e12e95a6a31b3fa49d6514584ba566a88bc3d32aad383e0c88e0ea1ff14d459850a3989614d459550698a6a2cfa3b4c76f0ed21e9282ac5390a662d72810c4cb1f79407630b87172bfd402e127856d2765401e2bc824f15d13fd67fa90ff007a480a7fac03b008644f27efc6170e1657fa7e7c68f2e412476933891c9f93192432587a4878f0f1c6224fc38e1a577a7e0d69519c13ee65be97111b393ece4dd814b27193eb638596969f435b84b1592090bbe481a7cdc42301fa02d41234f91a70a5c7a7c1c70d07493dd62cb854d0a09359604f80d0958b47ec38f91fe83472b1c1da8ac4825b068c0968d649ee306447b1c70b0a412e760e98b9c9eaf093c2b685ac9e5718447934d1d87723472793c18f27ad30f661e8ac3010a2aaa61ec08301022ca24ddc7172aa124764dd920a83c34bb461e9138818712b406184af2522129c94681e1123a3c9c236928a9e4f16c425f812909a9247606184ad03c2247423c909c923b030c25684a7251a247405a81351eea004c09394d49dd712fc77a491d818612b448e909d08f2078248ec0c3095a12bc94884a7251a049c48e84950b06135248ec0c3095a129c94684bf251611b40f0c4ad018612bc94884a7251a4a4c0f0918d123a48a430886c90c6a17042fb8eeb23c60bfc477881b26e2226c79384991e5614f4b7197bf251d3c9e25384ad01864a3400d80b727fa494c783c3091e5d380e3179758923b030c25684a7251a24742618f27023a135a48ec0c3095a07848c684af2522129c9468f07251618240318f57096a) (ReplayFast.packedGroup 6 0x48240e780930ace10b421b80f104e21ec41d684e103d609242cb848315462a645418f5708fe231c7fa88af01d9120e12481eb087610f42b2842d086e14dc5498a7d153e074c23f86831fea03b451088b908062034ac58a0a84e3157c93385cd0b1e157c07882712412120c2eb8544889754cc22584b313e5175e29c8aa90e762a92138c4392c3a1e7421d843d0a3e08fc26482370f2a1594933897112d625dc39d858f12f903c621c855f2c3a1e7421d843d0a3e08fc26482370f2a1594172841b02fe499c90481cf0126159c2eb80f109a21f344b8896b124e092c13847cd8abe10e421e851f01e2134404985d705ca106c0bf92672412073c2b38249090609c42a2c439087a147c11b843b2c3a1e542b292090a722a62138c437087611fc7fa8270890710e4b0e879d087610f428f823f0992482429c8a8284e3074c2ce842d01da22d445c889510ca203ca9f80eb1262253c499848281e3024c2af85d7087258743ce843b087a147c11f84c9046e1e542b282e5083605fc93392090ace10b421b84e1049203c45518a99150611fc7fa80ed116a22bc44a88c72a7e16b44fe87bb096503c60bf8437087614dc5498a7d08fe3fd40e9859d0492106c21680ed116a22e444a880f2a7e03ac4fb8321129103b60e9827111fa15143c081392c1a3d3c45280ed01e2003a270c271085a10dc21d897512f625c44b5913d0f66093c0e9847f1eae3fd446388af0fb6151407680f102721384b0645d78bae0eb621c961d0f3a10ec21e851f047e132411b87950aca0b9420d86fb24ce48242b383ad12ea254c4bd897112d644f43d9859508fe25f439f95e310c62364344895b0966096c1da8428875b10f421b83ad0a6e266410a8504875b10e4b0e879d087610f428f823f099208dc3ca856524ce48240e785671546267c54c8a8304aa1654424847f1552231c4688891115e2194a9f8f6913fa28dc25984010759175e93385cda412173429c859112a517362c8899e8abf28742af8a8d2d162a3c3d48567086e10ec21e85910b0626545318a870e7e074c2e689410496031c735956b0cba1c8c375850529d20de450345cd94c62a3c2688a8b0e76133453b455f943a2a3c2b3855f151216442c1899514c62a1c45881d314ee11fc39d9421151622e4268880d2bd225022afc093143a159c2eb85c50ba610dc2e6843d0abe1f345098505132a053c0b9898712da201c42e94d3135d1f362af825b151e0cbc2b38437087a281c4228a870f9a0d641af8505121e08544318995101628c23e6ca87151e1f3446994850752286a50ec567086e10f42ca858f0b1214144ca8a89150e053c12781d327661eec2af4a1382f251ba4f7c0eb29d5257e21c843b087a4c9428693129163479c26684cb13de2504a998a8a90234bdc28692ee8a1f1674115881111b222c4287484984aa1654ae78aa889070f94259430b88fe5082172c439087a499c90481cf12be14e4511409381260d4c172926709050b96a3782e5042a0c2c29689948617024c18582e4908f47fc93282f922710c2e1a98019042a00ac0be814f0ace157c1e087b5049a10a442f8863108e202c18581f5130e14a4527884515350b9604983530ace00ac00c843b087a0b941d3946f029e08540be855f10920f544cf8a1310c6202ca3f81f5146e53f454c4a13a94e507cb178aa315521e9c596484986a6006410a802b02fa157c0a783a70ace21244ca824d2eb6261e21d843d28fe07d451694fd150d21262af8567087610f44249577130e09342128863101651fc0fa8a1329fa2872424c55f0ace2134424880b10b6529c5278a3b03ea268452bc7af084d293e2b38773165a16244cc8a9303eb09340e981f49477157c4228a8715362874abb884910b6529ca0f8a93120f16444cb47638e7e1ebc3b14845887610f4a7e858b08191f362eb85c50ba617344b68a87151e1cfc42242e581260d4c2eb802b14b628ec1a682e5151a3f0c20942e58bae0d4c015834f07d60f8421b843b087a1f34483850d264e458490d927b05ca4c0a483c437087210ec98a915125ea484493a82e5813e128401d85f105f2191c17293b68f9b0d4c21b84390876293c3e685ef06c64b148969259256e027c48382f90c8e0b9617288688f9b10dc21c920123ae43f43e6920f0eea104a527c5c50ba610dc21e850d149e0d8c902910123b21f3473d9218949f10dc21e8467257528ee0498439087a28ec5278be306c6295a5f1c439087a4ab428692a09477024c54685d30b9a28ec2e285d712da521450d84370872157c1d4928108ce4a0a52dc21528dd295e941850d2509293e21c843d23d214348f24a3b81260d4c0cf8483a8de00ac00c8a3a812751bc10a8483149e0dcc0b98021086e0064049846708de344c84e4093887205cc010843700324a2c23a8093213d293e015801902fa499c50344838bae00ac00c8a4f06e6120c1a6852d0a4e046cbaa8a0a94a71c34aee4a4f949e10e421d843d0a5a119c94c91e52536449495085f10da6525c4834a4f886e10e421e928f0a1a4a2a523d59d2ba5290e1908090947f08f43d24a3b842a05f2513c12714071b0c19649e78be2520a4e4c70d073d26a69b98869120d262e2f88e5c92d3190424f866c92cb084406c49378d0a1a0c4f591e714bd24463ca878b0e61223629f8f349117009c00c93d28abf)))) (q (q (ReplayFast.packedGroup 6 0x4462ea8025092e095c21e89a30192551408889b70fde1fd4a8e889110c226c423f97330ef612ea21ed26b087a204c00f85c70b9e005c0488637126203244ec80831129204e93585d5004a125c00f85c7002e593c443809104e609d413b86c30d9242144989741221612b425389cf08924bba21ec279003e09d400b83a707620f241ce895d012207221c2c27904ea09dc49e89cd147a095c064843d082e55143f787f5150a2144430951d2eba29e4514859d03aa1d0cb99881307ce1ed4212838515020e9c4e48a18926309cc13a892f9e365bac81a4925a21a43e4161903c920f143c2ea88c7004a125c2e3926b0cf2241c492892708a624c44998981019224ba499c8c7018e092c49789cd13a21a0c075847f2a6124c64968929019624be33388c722b224bc23f893d147a095c49995ec925f231c53c894319522912493c7c10b0a1d243bb49258f821754012849704f209dc4a58a7f13ae4f94a9a899b045a5474bae8a51152a28cc2b88dd0920f231c49388c7120e24bc49280c922b224c45428ca914b124c606488c70f5624d451e868301d624c4ab88988926b551412b893381ca5bec340836892631a0c075847f1952511452282511a9e161c4988962924b24f449a89510d06352ca1596fb1252250c1298d4f0b0e2494498c78b28cd24be48388c7125a27344ee87ab2b8e23cc43297331389249e4a58a7f14a2275c55380eb2a89143e2ea88c7004a125c19080f906d2049428749078cce198c4ee450f8baa171c33c801f04e6173c13b8017024e3b6c44386350a1e268c4da829f0cce11d470b450f84e6463413a8277210a442c4eb8627298e0b0c28748fd916209cc2e385d504ea173c13b88fd064219e44e589ab024a049c31a971491fb22c49358939003e09cc13b801711fa290c4d589cb010640e43618e1691fb231c26b48d787925d2a463c1050d320da2458c8b111ae30fa458c9b911ae0ca445889f513d227e433385d50b8e19e41398277002e1334093964f110e4fac70b48b193ca27a413a88a929ee260c42f94ad109615d42b489ff13e2101c202935713be278c4f688c70a5614a4b3e88b091af27a44f288fd11ae27d4a5685670aee15d42b4898313fe27c49ab81dd13da5364295895891af1b0c4dc89e911ae24bc06488fd04e6171c01285d504ee005c36484cb110e593c24b829f231a51c424f82fb2235235e46b84d113e9235e4f489e5004a1754a5685770aea15a446b898291fb279493584d113ea52b4a28926b09a227d44f480250baa15d42b488d793fe27c426784972add234e341825b2df5231e4f28275077e0f041d488b192b227ec76c89e0915315dca5648998f563bf234ac695063d22563da95d491171f143964849808e56a2422c26129a120e600c8e11287120461888324901f2d7c3328b62900b02b4a4e47cd83021ec680e8d0c8f13012c04847638f7657523a9c0db293a0114af2473b8122012c02292908e0b15e462d468580321d3c3a995fa8c63182477145d7849e09341258af48ba7041407d83228b9b1ee45cc45c58be619d22b2c471256d157e89a854588d244b2287d5791d7611c491c44e1a15a11a485844b388d611dc965421d843a5862241c7bd2941112e41c88d0887b0324088443baa1253144334439a072385a21bc47724e110b63e18328875b4d2489942e583a615c468d42719fae456c97f84a7228d05fe129969a81e323d4b6c40eda2de46141ae918881270f0c1e7811a80570eacb2b4019acee222c00c4027846e071200cd487003100863d795d48033006407680270b8a174c33c80ed00321b0c0134019803203b42938a68803303b400c80930042163c197852d0b3e159c2c88583132229c45328a75290a074c39f8a170836062438280f1127613442668a6d14be24dc3d5844911aa235c3c4880510b6242c45388950a265384a8481390dba087401589ea81e3062420d873f03a6092c0788a5f23ce132c4f58a6d0d0a03a43d5850e81e3092c382818908361cfc0e9859f01d6112499f880f0fb6218c48988a9113220142899509097a04e436e89eb0ef600ae259941f0ec607d49f381f70072552a010c0ed004200ac2c78631004f10dc21c80f102fe09c425380270a1a44ea138c437087210ec21e881082ff12b424f817e81e310e44af80f10942119c8a740f1886e10e421e93010a1a4bca015c5d3086e10e421d84cb09a224fc224858f0b06251423f817f25de12b4239895f2f8e4c42010c0210b0600ac13884cb0b1e03c2138c591132503c6483810909ae479c2c889a1133a2614342942a805703b42e984370872031c0bf858f004e143489d849f08e6453cbe3914c804f10dc21c843d2296119c89f40218b0604240768021120e11fc0bf84b5086e10e421d844925de135c256847312be1aec9884021886e10e40f580c702fe11fc2c7844901e244ec24f8473229e1aec8a64019887210ec01084cb09a216442c180190a5e254c4b8896b124e112423f80c7229100862c8858f0b0618c400c852f12ee254c4be89710cc6257c23f896b23ce13344ad9533124d00660158021004e0064297896682ff10e421d843d229214348a940f1932e2a6c2258a9681db157c076926700560084013801912ce482429c8a7081db10e42af961d0f3a10ec21e851f047e132411b87950aca0b9420d817f24ce) (q (ReplayFast.packedGroup 6 0x27de9c78f2493eb03fc081897a8017002c0ca851e861b0c343c0951693e719a412c8e3693e30314acc49ed8aea52b24f5d0f922720d7489049e986ce462a4f2c2fd2449278eba6878b1e39278612e94d902da009a4efc6632de126d62b989b493bb13b428f49db900e5d7a4d1c01f13452766233914c93af258c0e149d380ea3b4a4e8c7b72a0d273e2ba9422939b03146a849cb932e08624e2d4ef2849270634186672df526fe1e8955c9373035406b8962936f13b4ac885892c8926c64d895de936b074ca5a941b283d26c670a9415130a38624d7c06d0f11002e28e8f250e1e0d32000c0010016055a4d5c13309d518ee11e863a934f0fd420649a18b0616cc1179590933f15d48c847f984a202043fc8e08933b184431a46138c265cf200cc0191c05045600c811493370064bc741e5803207920bbc01902ed266600c954e932f0064aa64995803238424c9c0192eb1264600c950a93130064afd498780325aba4c2c0191dc9260e00c95d692fb0064aec40f5803203d21a0c0190681057600c815c92f70064aca4977803255924bac019291d25c600c947892db0064a0c496b8032500a071c01901c5259e00c935a92c700649ac467f803219fa016c0190059176e00c85da92b343dc88446e38dc6153c27b4937807e24da3bcc4a7095a48ea00fc02506120c8c3bc8959003e0ec44e244bb8e161cc200fc95912c600941848325138a007c4c0824d084a216c41d84ba92cb4684162917092c7009414e877992b226fc4ac802506120c9419184d10ef1258687a82fd237d25664ac895f804a0c2461d495d82621b545b6495ba44e41f48334959804a0c241918125004a0c24192827304ea09dc4ac910b0d8642124acc0250612581a4aac9bb07b9254e0e08f0905923b9a4a8d10d058a44d24a7c23b147d253613c82751f05252e38d96b6861f170c187430b8ade0c2a4a4c7492b6d25162f2965086670614199494381d6283a079c26501e525060c6977a8663168c198493f8e0e3852498c7bb2d8d246e055958c907b0064184802529110da601c9718861f172cb3a40f3ad46572200fc12501e6007c139827504ee270436481272e2903ce4e5801f01e627742ba94ad138903ce26889d2803f009413c8275003e24b426884cf06d20b6c4e289d3139a1a24079830f053a26fc4dd8527139d1de600c827904ea26ec4e789d30bb2171c2ea85cf12aa14a44984369925a133c2688279080a009413a8a25145e28a434480f3061e0a7450889bb145614ac29489611db228d200fc02506120c8c2028407004a1344267893f06d2007c4e28d471399007e20284d1099e101c49f8369004a09cc13a827704fa46fc14e801e86d300945178a4b14f60ef4722883d1076214c42d8369084a1de448d401f899e09e400f827304ea173c13b8941142a28f44dd8465148211248eb4941804a53dca7d885b1076391452e493f804a28245008d47140924f694a80c3224524ee3858e14861f53dca00830e92731c3470a493786ba1b54b0249358f8e4f92498ced913b524b60128309064522c60ee858b29b112eea6084cf13990da613c8275269e109ca7b8253074e26cc496897282230c24192408d86124ea2012c111004a292c4588369064249ac25d8111004a09d44588369064226cc364808d003e09cc13b80170122442a25dc111004a09d44588369064226cc36486c3003e09cc00b809121090da604681111162231c0128a7b04f209d454e8683065a049c09289b306d2094c4b984bb02b60e9c496c3b118a2287a25dc02502222a743338a6686d31ee408888b1118e009453d8683011a09cc13a82772a025bec430910b11da24b2046c11113a6009649a88b1011a03e41b48681024a049c190802513ae27143db825b29ee52b4b7d886111da1aac30e8931095e272a012c08d116203e41b48321004a171c2e786350a6651ec52a40259162023407c8369024a049c19085c7004a58b425d402591620234a7b886111da52b43dd893501f20da43408125024e0c8446389370d5600942ea849714d615a42bb8575152a266cab78aa6926f09cc2e3827504ee187416582d1221658b48e649359162023407c83690d020c844da89a3134e096cb7d8667135524ae0c89740811b0cb449589a7003e09cc13a8277002e1b2436189c5126a0234842926b221524d613a827711621a4418f823f0462271436186c9134e09cc0128017126a42140e18965221524d600f8017012124ae495832c925b1874355492ba9ee218c3fb94ad0f76096c458827504ee1a4436186c9063e0394935892b022624d449b492b803e005c495892d126a024425d49379346546c4d5493580f609cc13a82771e364214257910b139524cebae840892531ebcb99490781d6575247ec1790431204e91a92e9058a47f239dc6270b9918de34096ba8a1f447c17d9104897709cc13b8438887b095cb4d438584f209d413b8237047254b2088c8b1118e00942ea827504ee125c47e850f120e1a4418f80e5047208c411f8385022224b44958813087a032c49484bb129a24ac2ea8025092e007c13985c70b9e09dc00b964f110e024431b95110c520be493b44bb9256007c1398275094a11fc4a185870d921cec841443d925649ac00f8017087904462ea8025092e0e14935801f002e04444e289a7019210f636480911261) (ReplayFast.packedGroup 6 0x90a54cd3f1197a1cda54bc79f0a052a560938788952743e48fc81f122e12a3e87e920f05fa475a546d1db22060bf490f4a8bae265b9a544c1e303be00b2543ccbb0a4e32e2542c51b2ac129de02681b3037228f453b80db03fa2862541c0b509312a06210818f048d29fe12f8a24907b057c0b7883c94fb098c07c8246891f123c3a897ab099129ee35d85f32e1129e61f593f094ef24b451e804d02ba036a53ac5832b221e342d94a718f8216142d94a6d84ca29ae0c881c494d317c4a864a67907a0c7a532c3111e8101ce039806f048d052e0a586e71ab5298e36493b094bf0fdc1234a5d86be3e8a446c49d1119296e059824694ab091c4cb8a5494b329640d781a922e1296683581ab209d274e9a58c4302360ed46224007800e274a4fdc00713f5184e00386129363001c4d84839800e20e252bc0072ed529560038fec94a3001c7cd4a4f800e3f22525c007231d1da60038768948b001c6144a41800e388234bc0070d2d28fe0038ea4947b001cb4246df800e1b7a51dc0072e7d28de00394d4946b001cb764a33800e5dba518c007272d28be0038f22945b001ca1c40c1800e0302370c0070dc128ae00395a0944b001cad34145800e05124bbc00712ed2876003933a9433001ca36431d800e0c7248fc007123d2856003945e9427001c7cb4a0f800e50524b6c00712d9282e00393e89413001c9be49e7800e4dea09dc00702751e9600387a4848f001c12348a7849a5554a3f483f84ba3bbc0e247d9a19a42e425590428f3f001c36f90188f23011c82e46dd800e07f47f645a7800e274c23045a39832284a292c03b007245c2097c12f03da056225cc1270971113e14e883e84874ef401d9632800f1f64003423598b634aa09ec3d72985013e2e585c30c69001e003804f027a090c3c885a30b4e08d43cf844f1c4a13fc0e195b90a4a1cb2227c43f08ce113a19ec6dd06791e8e0e9900a8f33170c3194743835232fa2d4c109065914962d185a92c6d001e2d185a908f258dc003444f8a4a001c2278e2b08ea3ec2292c4730a491c7601182f48e070044ab946ff8eea3c7a2dad373113616d22d2c035059a28322ccc2fb077505f6023817c8a4b11b42d385a91f6211e42a08e248a2715ac5dd44e38076581225cc1bd012912de2f7835d2db50d5e311862717810a669ca80410a4908f64f385f12a1e54320d3c5ed292e5432027c3570ace1e6412187910b4608d43cf85a51bfa1c0c6708db9009e34dc11e84df1ce612dc2018407141e35bc6008d850eee069c1d382990742370c6af95f707662e220d3c5a30f221e7c25c8dc3144a168c1eb81a6897309342d185a51b721d0c20c85a91b5a169c6d885990dfe1ed41f2886310b6216442888d50a96568c25c8d17139a28b225bc7030b460d5c0278d37047a39cc26f85a51b7216a46d685a71b62090c11a8599142a37140bc84010e7e36146b787af03aa28ac5c495f71b861bfc14c8a1907a2357c52b818910be218c42d88a710b257bc28984b70a950a6612185a30f3e0e9c1da83a11abd08f638185a306ae013c69b823d02e6069a11ec5670a0503860bc8502809f16942d3823d0e6e03841a985a306ae1c0c6dc8ce10ace1e643c885a90eee3714027871d280e138c3af90030a7e404a11ec0e106a6159c3cc87910eee285411e8a09009f0a5c283953b0bee013a11ec0e10f221e642b38777142a0d4c11a823d14120a6410c953b0b863f9214cc5a70b4a0a642e187a309ed1c7650e8a0b1ea21c7478982fd1dc1282e27182ff141528767478e571cfe0bec29f8d0e94173bec29f8f009413168c1ab8703141103861ab87030b4616942d4859301c2285463b83530b4616941ab87031b7233842b3827d143a3bec29f8f011ce62826505816d034f28ac5c440e18b460d5c38185a5145e2e246fe86730b52164c5048a31034e31dc1a985a30b4a0d5c3818db919c237f43cc823d04fa0a4c74c8efb1cae05c429f80df01c23c040558e7306423b841ff96b89463168c1ab87030ace28245178b8906a6338473a8c7704fa05b474c4a0f83a6075460084051add282638185a306ae37f433985a50b52164c1a98db919c2169c63b829304fa282477d87370a7e283a517c3570e0628aa516c32115f928ae2d385a3145314bc6d841a78d7a069a381c7031bfa0d5c2b385a30b4e1694ada8a291a7e14ac3ee4a298f321e443cf8e150d761dda512c6bd0e5d287611a823d012e0a4402782188e0728743814a23823e28860228f3b012128762b3823d29b205b450e4a1f9b0615ac6c54a1d8486168c11a85a91d9a070a50dcc7d0ad631d250cc243046a071250bc01b01211c0e381852716c11c0e29387028fbb1f745c34a1586ae168c2d28a131b8a36e42b98c0094272844603856b17fd28462b685791b7d283e80983671e01282e5048ed71d320d747554a09972a3e341ad8f18909b17442e1867886af37f42d485a506ae124c2d186c31c8e2132503cc9d0dd6326a1abc6c306ad28160088f3a86af0d5c4268a05140e3ffc24e8fcc940f12a42518fb6940b17049c1484d909a3a3c2528ffe909b12bc2518e7886af17042d285a9280e12541ab884d1f9a12bc737484d895212ac747402b8056542444b884c94030b3c16694c692a73ad44a949ffa3da0d9c8ca49fda1e20d9c88349fb808a558a4fcc57518b5))) (q (ReplayFast.packedGroup 6 0x11bc1eb8a8f1e8a297a449c2f1099e0c84093811d0d921adc09487c31125297e3e1872d2f32297a449cefb20564064539841f07e2091c3d2870b0e660f5c1fecdad05e617044438011002a06721b6c41f07d6283c1bf42f189a2133c0928321024e1b2435b86cb05e250c4449836d05264d849ce85bf0022118477e436d82520474093812528623b840cd871707fa3bf430d83a306da26ea1fec3fd2c713b861be93752b71224e17888931dc20ddc1ed4f758802165a770c1271dc13bf673c843705fa353a770c1c712a7014c0b9936091273bf417886c90642049426884cf07ba2464a18895311263b841be84010a12100c7ba4953a8620a4c9b085c10026014c2848cc30ace53a47f84893923250c41be89532d3a56e40f085090a0a1c7c2b384ed112614d47f64efd85e2049c190939d1dfa0ddcb86939c9dfb0c84178939d099e4de4a18812509a224641ee8ee1a9d20df44a9d4351fe10bc60938125099e1344190811d0d921adc365812912a60bc47708a8108723bf430d8f5188de2a3a77ed7150c76210a770d6932da6186cb8a4a5f8f2a28ea178ca5f05e2108477d83f11e010ff6210819b0e2e091c1fe87a49a3b26ec30d8f249a3356e4b49861b13750bc621082f1148a195c77e4a5f94be50fc5404b2b96562cbc1e08b3a94bf108468c95b90336297c9d14d199a325a4a4a9c1290d92049c190812509a2133c4a98d1d07ba0f6c7a88173105e5c54770482f857220bc15b4f5187ba0f6c7a897150c3640627a8c3791dc357944214d1d824e0494684934b1dc2274e4e9811b07963472770cd092e1a2462684d2631a120bf4b964d09a1f20bec88a495382521b2c36481270642134477083db12a65b4c68488429dc304a436586b70d9204740938321024a13442678f509a1304a409393fe92a741944a9900b1a120ff47704f51a056404c1ee9019209e3edc7a8841f14e70bc453982ee9ea33bec7a887a49f6f16fc2e48fb69ea33d4481c504f8ba2170c7db503985e229142e881910e31404e8159013203240e402a81c6a073221c0b985c11c7a0dfa805d06512a6402a815cefb1a32107c3098d1907e2169a80cd5111a9e0bfc73c50139df65b4c83297452017285415c5003966231dc29b8c7a87430dc41bb83a09fff066c38b833f07493fd637185049baf0ac40164d1985e20bbc2e4966c912737b46eb8d7b112634627f8d57d18b614d45ba4feda95a14cc5bf491d923a11d44734fe5847e08c40e24101846208fc08081c9038a011c0484fd78166422a7e6cb370a4e2cca7e4c08115a10bde1bc82f68a37146c3d24fb7ace6221a7d8c65b0bb53e9e9e6840e9e37104c78d840e9f4728bc31a4f9b81660bd27cbc5f30cf13e3662e874119393e0e2f685f12c5248927b4c0ad09913d5e36f85049ea30fc49b787189e9f0cfc2074a0b8c1e5dc23a7c41f0f4a282c3a74f3b8f420904291416782ce00b279ad2c1216611ac9664f2393261cb2387c7bf0e1e1e9278dc36b07fd3c662978de0933303544cc4efb8cae3bea789c143154d3c263aa939293f7011499889fa9b5b006c6d64f01848e3bf61cb87a492eb004406e470f8c26118c38789749df70fcc1784ee787fe103a772c94909313b8e00384629dc301cc15b4ed984be086276bc79507de0e9272bc76d1cad284e3df8ed70ed6284a76bc6910612009421186710f7e19cc3b587110f493b4e812840e9d9b47fc8f0835f22e13aee4bd81c29cf339e4b7a84772d853ad61d183a506d60f7a755c20512453a963de8a329d335984b204e8f87a252ba73fca15057939ee127824b159d39e689d914308e240fa73ac3950f49002e9ef800a9cdf39bc6d0474f8e9e176a72cce590e26176a4ecc9d9227611b48a149d988e62762739ce73240211b49034e7388e6119c9064e6f970214ac6ca4e6b8d220c2401284230ce625b2732c2f51c2f172470b4e5d835e06ac8304e578ee61e92723c71f22693916b4c91b09c7343a4878849f21d938de33495ae9c57184c23047118e2a1c442ed4e258612009421182e907e2258c1234e218caa1e9270bc5d10e31384623c846d2081380e32785da9b5b008c0ce4cbf8612009421182f50cfe36b2515ca2b041207fc65f4dfd87e210226e8c3f1016641426d6c3f1048d35963b587710f49354681e912b08d644b2542c0751509353ea25902b217a11a48634437a11e353c21b90909a9f11a423590969a8f437c23690c68e5f264c3974769949e1da433e4d438c324a4a69fc96d0ced343e38b819b147a0d02101c20d0406091a67ac0511fb532fe0ce8246997b04ccbb44cb984ba4dba654c5f9138d25b64c9896c994b17e433c4c43837e06dc51e4c3f837e30ee0db8246985328f406e4c198246045c1234bff84be076c10c4be381c61dda5ccc963275d0ebe1d78cb1196a0ed408d4b95883e100c1f987c9145d2db682a811a83cb07942b04b6180721ffc3f58fa68e4304cc71c850d0e421fea36dc5ef007e1b6a472c8c111c92d7e33f851e965b00ec6b24aa98c824e62058c0b5016228c24fec9fd22d52a9e370834c91fb102c47e840e8937156c24d4a8f951e2a9c8a782f924e52a9e17d82ff22312a962978de495471ad4b2a449b8caa126a54fc13105bd2a761fe82f4953733d42938d008d0b107c34287a48b6b04cc0f880390b6a1fec0ac4243813e) (q (ReplayFast.packedGroup 6 0xac49689709fdb0dfc65585049f631414284858b09ed285e0098a1696cf4f6c5b34fa1877a0f0c5c043cf879e3e82624c01b27f90f3e62483c9079e367a7d0cc6919360f3459b4991ac7a26424bcc54d0e6d25ce4bc85390a6625ca4b6d60312d93af62998d889d57051c1234bf78f8600643984b6796ea0ec45b346318daa18c25f2cbf707722f9274ad0ab095a42ca6aecd5d17011f6625287d89cb31ebca8f4e1ba7d65292487c7af1d7a243a6d6c7a90dd61c9a6b1cb7b0a5e363a696cb210a5e303268ccd271a660c2c6964cef8cfe14824b8c9711f612dbe5c08b6f0f5a1d92121c4a70485332612a8b74998b3314821849f2095331625684a121a130ee7fa8508983315d42bb8bf89683149c29a8b84951339643d24a87932a283a53fcf2704c601cc53e93fc948b1a4430a435186fe100c1a843c5878a1fa466b4a15816a12524fbc07327f926e606a80d70059260e1f7836b147d252e2098a7f081524ce792823489a341a465d4235846a13445a5483987920ec45a047e9877a0f2c08d44d1846a14bc677416382c605d401642358a4e14d45a3416f8f6a109a0afc16f02be00b2015c7e90d9204a409384d1005608d439993ff19e51fa636484d1005608d439983208cb724cc20944cfa0fe335c1d88cc8889f113c66b83c9169d113e1e583cf16850ff689c84af25cd0c864a596bf2b7d07066158b290766309a0d0c29b057202860e08a1480570ff405087bf046a268c19084d1089e098c26786c3024e047435b81a10812107c3a580c10056063c5408717072a070c0f18a3b2b8225ea015c3a707b61c2c3bb8567150e29146578c31198a33ac6778449005506861bc83d70341113e26880a1064208d426786c30d92113c1ef836b1a320f72227c7bf074e268c08c8e152f3251942b38a451292113a1fec0a1080e0ff41ef83db046a268c21089b9031e097c0e1811d03fe2a021fec0a1080e1344267823513460c8408c83d9024e0494a1283a7036a064477785670b1a358a08cc4210e1a20e470a40a1846a268c1fe80a1081e107c08c841307ae416413184d103435794679411984c604640458a891875028626880a0826b080460c40a187fa098c32d89f703220284af2811d02d6289420540a1832207ac131819f046a268c08493ab023e0464044808b037a26e47f689cb0f420d4c29084f909e204d40508983007a026406687e90fd61ff4411815503423a524fbc23519e526e6131811912fa30ea32dc3fd074e08d44d1832107aa0f5c205841f03b6196c4fb942502da26e477785670b16133c6b1ca45089f33846578c31198a33ac2278cf693ef047465c46898c263b8a32dc263023206dc51243fd87fa0f7c1b583dd064213444fb95b887fb196c34481290d6e047411a89a3081e43dc20f841307a641643e183210e5a5e643ca83fd03ce433454b43fd881e107c78d83fd048d2ffe5a1808518552a6e5ff840a8d131b2409284d1099e1f0c190823514be5e641d383d915360de42008689148a159c2b585751db2077466f4a4598b6291232dc2351346196c20790f708260f4c1a98e1b20b21b0c3e181270642042426897990e5a133c09287950e12224c15c8d631e8234ec78d81e30929358e8198fa121ba353c73c828d201e208c3f5886f1d2224846b14cd1a80a3aaa522c52719a1196e12f86c3064208d42678125023a1adc36497990f861cb44d187950f421c341ec837906ee10042ff8a451e46196ca028247043236b42c58494a1ef1f0c35a87290d091a266578ceb0d1243da4fbc9f7137543de6808cd3195e30c46778cc5199a1ebc14e9540a1db2d1466e852b19c143962b485771775358e91d82c321711cbe2ba8d628d8319cc33886c10d7a1cba866c4d10b2d357663783b71ab9427697182d123f1424659b8c690766315a847c5090a0a08142a885969d1f104c207833f1d1d422e64885711779358e2bd8bbc846b1b0c11a4a8b951614cc2938d630762364a83ed261226a0be48fd504f80824392049c093209e0ef41e28b7ea09f413c08d5067a45a47c416292bea0bb0b2416791c4a0ab0b3c828c2c1249d413e1e783cb16ad40e64a890f8a057495c89582f923e140664c98684a027107c12349d3a696274a5d9cbc117660ed45da414582760514282500b85f60bfc88f4ee786e23b9a7f8d1c720e12a26044897d1512103a7f6c40b08260f7c0db8a4a9f6f5b541ef4d3b8826103c1b58f089a3f258c016813b03892586960912b05fa495a163cd0908720b3416389612e0918c6218863098935c5c5bd42f185fe4b0211ac6c905e208d4539c7c314bf1c343964235824a08d2227c47f089d08d652f823505264d84190939d0b8600541a680530d92049c17887c30e661cb43ca83d928860ffc20584090b2a519252fc23506ee1b2439982f0846b0bc42678235024e1b2421c846f151e224e3e1872d0f42297a11ac893024e1b2419084cf05e21f0c39687092f32117480c8a7305721e8426881290e660f6408e83f107d6091c0da95491892421426784d1064231241788709057211741d38d1f08262ffc2b382351a9a19a469b4d1f880a51942b382351a16350469d8be11a6e347c14e84490196444211ac52704693126624852718953bee16982cd24fe3b8688282fd23b929161778dad1489224e17884cf1126049c36484390e66) (ReplayFast.packedGroup 6 0x5e469ed117081d3496399861d1a4a149c29a8b3916661c2caef8b3d155a23cc69e8b2e9a4b187459b8c990a5e322438595df193a34946344e479c8e44e277dc3831f2d396617583229a9b0c54b3f4d2584a628b4b4d4b918cc630b25b6c68117212d968be82c320ad2d7677d8438967f19945c74aafa6a24f5cba04a2d90c223b45564195824a342200cc195064206546468195046a1c2c00c81378d9204da00cc195046a1c2caef80190ace1ccc1e3910d0b8a28b45a58c5b168528b629a8085281a42ca0cac1952da606545b6827d032a024c6a68097101d0f0e196832301f2563418f41958786428c1e18a2d0032159c0ca8b37295a2cba1e1ca2d0032159c1e191c516ba52b45ab43c3ac065b344888a2d0032159c1e183bd167e1f0c5bd85270f7a3e841e183bd16fa2d946928aae967f1e945198b3e96cb0f0c1d583bd16ca2ddc752948b1e4a066cbdd894a9a83183c9b14b498c320602516c0190ace28b485189112d9a1cccb01861d012e203c5a485350a5e322438587a52bbe1f0c64e91851932094c72c4b49966e316c5974a2d8032159c48887332c06025c516880f04fa2d7462d8b56945b025c29a80850a5e41ac13e8d410e16577c516907f1691396633296c10f0239626a6d6d316da09f450e4619a71a4d4428e851f0c324f5a5b4c30906452cfe3858b3e96c721942154aad8cca1a9a0cac3bf0a6a31a200cc019032a5b4c1908b6d04fa471c407d06b101e287650e847908ea47eca1892be943b41ac8589431073311cc8554355aa56021431390b0832b024c00cc7332c065b341aa80190e66025c4889747032a35341cc8a1d155a42d485790b30ebe2da45b14d4d987a42d485790b30ebe30dc8f08b50943b1ccc1cc827d20d6203e3648a1c87332444ba38399166e149c599870b09a3388439843998a6a2b3c64e808123b9065648897470032065426890a30056580c39989111692203c1cc4b498a6a02146a4949b1a9906564889747003206548ed823508263c748f08b4316962d448e88b48a3c314d40428d0123bb42d4857875f2165476e00c819500561ccc04b827d20d6287623a846f23e247cc306c5f52e11065664687330056013c01589112e8e065459e8b371672199429392e5166615ac2bc8b351e3a2c520cac02b0e66025cb66852f0a6a32646448c9d032a19948fe92ed06ba104c2058323250e097c0ed80f9069a0fac50e4019ad9a580c399801906ab1af4306401986aa00625b4c5351a992cfe1e183ab16d2149c5b5401992225d1c49687332c06102c1968a2d06461f0c00c8b3f05d63ce21aac3c712225b34399960300561834ba383550056428c1cc880f238b14d41e48d2e8733102c20981db04be00ac04b97050c2201cc15e94ff01f2252c1cc88111e71183688685f30cee18d43068d6486ab2444ba387330816025c1aa8b2b04fa0f0c1de8fa116f619a42ba921e86ab00ac1aa91d720f2487c0d78b31167a15d459b435586aa0d8c09291c5035e2cc459e8b3713da2cba8e2d0a907d610e2710c7c306592cfeb0196cd122228cc8e2434f82860d3a1e3cb3f1c420f1a8ecc6c90659475e9c48fd2a38f50c49f09360a38b2a9c9ef813f0a0546fe3648732a363124c282854d0a1146962ac85029c8b316cb7f432588460c8e192832281db03b4722835b06ce49528cad3051c8648728add15b08c50a1e1628286a32317bc99c518f8b92518434a518b87e6102a8c2ccd322df09f4634432580560c928b5c38f07da091a8b0d0e90519456ea178612860b032c182420f841e0814123508f8a12165418b908f041e091a8acc5590a0144b613c89969d57082c10082468287050c755511f84ea0e4c52a4a398f8a28e2809c3df07b21f1452f4b4f83ba2d3a722d3c723bd0eb69a483ad225a12748974da39b46447a5a7c58b1db12d1e5a394f5169d2d1e2968539168d38e671c8e45094e12b48d24b2b9656404a8a9c69709252cfe65a8b3f07923092809cb590792349a7b3c5050a12330c2a68f66828f051c0a1901306954546b678c790c4631ea8a7c697093138861e183bd168519463288655141e0e0a595c3c3077a2dd234bc6511c410f1e9a38b28863b1a5c8aa831c8127024c59583c7079a591a1e3c3c718d9452e75283d8a29328cc73f5147a46631da89fca3307b144f670a867aa25b4d248955125a24a4afc23392caa24b11b423992b6a1d3010c8745123a47e443e3bc910ea0ff44342e24da38c5241fc6d1511fa0fe31aa88dc7812a4544664c995de989b12fcb1d8fbc907328d47cb41c19072070238ac7151899444663d8539166144362e485c10c6928a65a08a29171143fe5b390ff212120e641c8cc1076e2d0a7a7cf4f06fd413e01e904ea1d300ec01f90e8a2071e5c880d0251e3543365a2853519c1314e3ca878b0e591e662e5879898432d9c629435786ae30843148bbea0ff189c3118c6c9c03174470050698a1214142c184f6a01f40946b24fad8f5e241a342c7c30d0916961b185a49cd70f5c25d46718ce239aa789c2411e2504be01c812e8b3317ac2cc4a118aee2842349c7b929950c3e2e8830e891f1a4c2474a7d884629f20cac1951f5919ce3398671005624b42ed40a185360282741c2ff1d053fd612e973a946b192451a4341ac7a0d0260ccb27183215dc2ba83c91785113e227970692e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4762176d18d05820b343bc903683f705cc4e941f985da0c7a0bdd13505a243e2029c69923c60414b9a401980321ccc02983208033006435e85f300a6268c0fc41678d7a0cb200cc0530032268c0bd94310bea08d41908aa30e16577c39887c3221a18d4308860f2ee20f3cbdc8237045e06640b384fd09f207ec47e417b80a6268c00c86c902f64d9417385f7002618e488696fd046a18d44c991190a12184430795ad079e3dd417a417b8d920c9402980190fbe08d438595df065a0c8c092817b0c222abc30c893303365ddc86689232d6213ec847417b8e160cb419180f92d9a268ca45831f12620db40bd95f5016e56aa1b6d6cd12220db47f64931865a24c4092860f0c6a06b4a7490cc9263522c0e049138aaa45620b3c0ab1c5e059c0fd48eb8c9e32921d1d48b08ba3bd430b83a2914f032c0648ab48b6f1a6419d426988c6006c134444b8e16118a1d0c02b01bd0dfe2a9942e8677041418f4269805625d4231405380a60e8400c95b904d224641b893a284d3112c1aa8053874256e422583a100a609a42db837f06220cec0ca437fada61b0c163cb5d1a1109a60298269058e186427e805304d20b1c30c8051064a00ac496801906fe0cec15896a91a1d0dfe00c805300560dfc655840101bd0b1e01580192916037c0bc837f080240c41634837863e0c8a134c5b7064a014c015892d003220dc02688a706760ac4687820704d1229e2db844b07424d4448c9124906f014c01586f3a06214222dbc44b07424194b6945ad86220c8a225c6c900a50e868df805286073f3429a852f19110b1e6558502832b0c44627405380a61ccc0ca82c71232522cadc42c780a61ccc0ca801906060dc4163432f803607a403942c7858e2462181c32d024a0654029873312320cbc191831900320c94408830306fe0e6c5ae8d650cf50c0e48c8373058f4e8cadc40538c721be400c82c706e20cbc1d0881113920b649b280130bee09ec139819500a616dc17a9119080224c45b3968f29f630646ae86690b5a112c18145b780320b1c1b8832f0de60e8440889c905b20df4a18827b032a014c32c85b716ce53ec3338e3903562df22dbc019058e1bcc1d082d906fa09ec30e80530b6e0c0c41b883510c223aca7b86a716f90e861d08899ad9a0f3a1d0c019058e5b34488837106fa1bcc30e805329021c3475283a1274608dc77383ff1dde159ca5696ff1f7239bc3338aad0b6e509c5b742c780320cbc0ca86f3058e203c40897050c4a22641f594531fd243fca458a2891330cbc0ca97050c4a272486e961f1fd243fa407c29f0c6711d421c462585820b3417f90368b8b44244f291de858f17d48868635088a221c308837f00263c5416341f98c72443488c85c4832b07e41aa86f903f20cbc1929065102206543128d0883f3014c00c83530de607e4a18936527de17dc1b88013101e229c1c188990c65229e00c81f926ca004c1a980530de650c49f78371101e5634453801906a61bcc0fc943127de0dc49b280531226065440780130bee09cc886863505ea264c3078401221a14242cb8cc30a4e56b4a748b84964b2cfc5c5480f92c20784407853316492d8e8d1918705fa439a592c5ed2c1623e423a886f2166248481e480fa50e494417e912083f31be4379880e832b06540fc832f20ca204459289251a112c964928019065e07e4832881116c6244c029907d108e1c7c59284070cf52c965928b8d11522dfa5b1c73303f318e40fc892584223a6a0fcc2e703f2203e1978d0910225c1449282ff101d2ccea1a8c5a96434e7c6c348a78032100cba395df28a6159c38588a6943b07a40034123822e048c09d49138a6a014a453d4e91c891bce0fc8efa879f0cb4453832283f319ec2f995df0e1218d2029c1f9079e1bcc029835584f628720cac37d0031014e379832f20ca014c40881950659014e0fc83cf00a61bcc197835520ca0c94312c0190cf60dfc3ba84030a060cb4655839b201d0d56379832f20ca0d545d481f9175618948588019122611d495f49138bf213fc971817909fa2c8430c95b50cf215c4bcf8ba080a7516c029943127861422453c11d063d0d5619781f90de60d5244ccb9505e92026092903082cf01340b346f9824a0cb2379c63903f307e439946a5a5d242cc16891fc8b6f3974ae241f9914e1bcc2db8bad1752199430e832f00321be40fc88090a12159c35388eb11ee22645b986a50bee18d430794088d4b10043524809a86217d44ce97048d4b2dec7a796d683f32ea430e8019029e05e45908b890f561994065857b03f2202440588ed1226559c35248a78de616dc5d68ba90cca1be4859847508de4b0430692cc8df319ec379c32f0032577c3ca87090e1a16dc5d48b6b0c6a17cc2fb85f52e8e101c201856716422dcc5bd8fed07621ee40a788a68b6f0cbc00c86f3221a1714a0685b7035e39740bd93652e0a184431a85f5217a119c26e90c7024a5e8c21c46f3abbe1c2438586350be628a478c86670b6e0f246b145b7810a42ca215c6f90b6e1bca197d6d30e6600646928fa1065e1874293842b16661c2caef8b3d155a23cc5b18b2e885714d47d0432f967214ac645870b2bbe328462c8c6b222e55a49d1842b18be35d4649832f10b60754a074fa18e66349459b81ab035e326400c910d0a5e322438595df193a171433290612122) (ReplayFast.packedGroup 6 0x3c9c2df844482f704040e0943120ca00641cc8267005605a42278b470d4a1864a9a84f9024a13340bd82e7134a12bc31492e2873307040b48019065a1f1c2658411043a00640e0841128620404832861b073110460e383af84ca13fc2d94399820205a42278c3d216211b4856432f803a0cba10ecb290a7230d20e0c1010e66070431a943f003209945408169043a0b1e267970a843b0704163832d003209940e48f49020213341cc41c1864a0b1c080816900320cb410e87c51472513439a84cd03821c2c51d9124843b0404163832d02d2006422784cd024a0b9c10e84792d390e8e3138d02873f13b428a9152858f0404399801902d20b1c0e382650c6a50fc540839f02e60eba1cfc01902020b1c13281c909963d241cccef522490b1e00c8101005605a461e82c71472070410e42edabb6037a163c1690056040461e844f043b0e64858410182d200644d187df020217d436482ec820300643ef87c502d2187419186c9221a0cb4b668267099a0474a6e8125073e08741d1943f15022504bb18101038e0064aed82c68747294c0e0421da9d230b46678ce319b60b9c34986831e9223c42e6821d19b90e7e3e2832526f2125c24983cf0036154c8a442e7985a333c6718b4519b6231434941af98662e4461b416982d206bc399428f8d861be20d7c1af046717cc35e910d0cf106be0b4873302d2006414781c72eea13fc147801924160a3c0e38019102e1b2431a943f04ca2a040e4818d2ec608cc7a487e905ce06bca04428f803205a414785f50d92257c176d10d13265772147c01902d20c8c18480250d92205c886816b2bba264c2fb8325003205a43e295dd0e16244451d870d051e3084398881126f2386c33382ed18b10a3e192801902d21f14aee870b122228ec19682671a12204479a9535035f18948eb416980320a3c00c8899035e09940e4818d038e42247a4816908721cc423a84631dd60a7c2e78055130d05a600c81af0c6a071c1918169058d05ae26684cb065905a6132845302d205ac1aace2508150b1e132920b082106be00c81af051f1b0c0fdd3c3065a53743e0867a835f07ec0d7908928621f7c44c80190a1254842c8841306e20d5448c93a31dfa0db40c084cb23aa0f3a0fdc1af211250c4192801906460c5418985090b5e09cc28495210a0a4f942c185b1081e1e7c20982eb05d20fcc544828f197d06be3ef8899003207ec16384391a1206bc59d872524fe2cc4333866916722cf40158453114e143a0fdc7df113200644988323065a20440fd8267099a54d49bc91d7074625ec049891912ea53743c68eb5073e08dc1f588fc92eb16444ba497ba5d211e485943a392f624641d18d4e930b02844fb497ba9d24544b62913492631f7c44c801900561f1c26593e5064607ec1889111114e24c44b88093123225d42d9822f073a3ad41f587951f4d25d62c784ff1e9d25c689a8479207924c644c87df064607ec888831126f253a448c83a30fbe22648928931035e25c48c694c7140211cc453903e92e316b4832853918f524c6498918d1402229c73c493195622c6c0628e789133006440bc125065a1f1c9c3436d8c360e8a120d5350cf507ee8328311058d0066120873300320db40fd94590322210a0fdc32d0d860064a8982410e6607ea1d0c479216d07ee1d0836d00320cb4a2c8191102e00641d0832d28b2063c0e39089113204940fd4899864600641d0832d04c6071c31a89308d6b3894204441182e605c47128410874300640e3816d04821ccc35a84d50d1e006431a836d06460c7c44c8019038e422426a868f07421cc40c093510c324e8c38b8e8f02e603049f846b584821ccc1b68843003218d426a832306220644b5281c7005624b435a496d950a132244ccc310a6630d226ac02b09a90e8600c81c702da0e82398cf51087109068ec80190e6258544a0976304821b2444c4953824a4762120c019287e08cc8ec826304821fa439896cd0c6a25040e382772c6e132405b897a84831b2400c819128b20cb2119c233048207223ccc2b106451e4e3ca870712e11cc600c81c705ce18d41b686c90f321e4c191832d128251640c781912ec61cc418f8985024a07ec40bcc31186a14a4617473180321b24196894106461e4c0e386b582e605b44bd82e9081118d611894b08347068c568436d86da1ccc398436d80320c94a1f836d0032071c398810102da18d2080c1010056226231ac01906460c4c31a8263038e5c3440b410186460cb408086b4926305cc40bc40902e2389231ac323062a00640e38731003e0cb4317862d02e618d235ac6b5063d1fa63078ee28c4b437431282ff1aa11cc600c81c712a60064a1f83250e621fa440b802b1fc229fa40bca030fd31f7c1918731062200640e387e91262205c163493199e613f430c48178032071c3f480550e620c94a1f881702da037a40bc81714fd1fa61918731063200640e38931031e4d14a2c832d0fd233cc9d187172abe05cc7e380c108251fa600c893106461cc43ef8311031e51649a287e892631f7c39893511262133c89249318032071c3ef83230e6205b41888931024a0b1a498c3230e620c443ef87e981be0b1a398c0190fbe1cc40e3477986e6397a0bdc17b20791cc64a9906486db18441b643c58fd20f1465a46358812104c175896c83f707ec684436d94fe)) (q (ReplayFast.packedGroup 6 0x45dc7bd83e1066e514c0ab92131f2a1fea032c92f2066098c0cf81092a6a1334207937907c2017c12192a71aba0194997496da2a212bc84187e32a6a100c72b84d328a625b23f1c6291349000601589932ea60dac1bb83d706a6098c09381c328861f8c000910300561c669c185bf1e4e0f3a000c12713260d4c1eb837706d600acba987e31a42098ca218a812bca32cc00085f90e3219ea000c263038640cc0c694432bca067c08488432a6a133462f840f1e6a117c0004c5f80564544a9a8f1b18be1ce46d1835715460934a9186631fa51f8e13182770fc63c5602880ab13ad1f8e01588eb010f098caf28f15108640cc13181c3031a57940cf81092a6a1334207845f26f200061f0805f1dd6208c0008f4e80bf488c8bb806523d500063ff87e3010e017c00091aa9e9f531c7374f1585b23c527a4c47908da41ba78ac02b22a2098c42195351b460d5c5518f5510ba20d4b87866906093bee805927e9dcf40cc16885e508720a3477388211df623a478a4f359e3634ecacf4f158e3e10aa77dd04d1212426a773d061214e438c77389368c6304c43184eeb85165b248c84ee78e3e438a76dc71f0ddd264e1318127038606346909443150232cc01583db082610243de874b1cfe264c2fa8fa293270c8c184802528f638541e78e2505d6110c4c9490d9d76243423790e120be5b9483b4ebb88da11e4861805720813a5666e852d19c9243698f9317235624349064e6f98f614b46394e5fa43a0b049254e5d831e070a722ca8107b5385e0ec93431c2e453a718cc9918ee198c64e4e2f8ae615e46484e039d8a28549b74cef8d6e0d224dacc45295a312a249cce71796333c4da8cde83f310848a9849509260e540fc4c298b863ec260ac55909292a9e841892f095e421250fd0bd2172129c81f44f1804613c4677400b9e4a002a106c0df041a30a238ccfe1109a58b438c8d648dbb287c2ba8c1481b324b401686dd01b10d261a48aa6899f01647778219099e272a6cdcf0907224f8a086c2510219307e6cb856f1b09305650f85691b3528463978e031785168e50885a31802307c2b78c149c37349c62d8d369c0715dc64e4d5da2fe0b0c82d483d846208fc41e81c498335b5ca6446dd932e0532317c62f1ab908ee11d86dc93373cb44cd4a1194223062143c5e5050d260e3c5898284870bfc12144f58b1613d20fcc0fd03f10c6e329831a893702d424d4d758ace248a6b1c2771c050aae1af82aa9abb1f0c80c4cd18402334236ec22d0db925761af895c93071e5c4c14d51adf25bda194c5b7065135366a687a4996f032c0648abe86773a9c19d4ab9818e30b21fcc3f90f49270e0628cb685cb1ee4172459381922ae226cc4d906510c6e18d95868677164c4e186990676006c15e4ba78ad22e9a55dc25915752bae973871f25c50ee61e583b915d53166025805721aa41cc162908098335a2460c4bf9acb62fb25f8cc5917e22fe2122c231048934b60ec80b89a4b004c24c4d0f80d61e2215bd35123c60ada65fd35f0431322e26f89b498bf0d5c2bd8aa298b315c42bd8d9a97e315bc5f84149829200b21a4c41f0691313e0368eda987b55f429985351719269e206841f134d266e4968e311335269e12389a70f4930762808be509ed30666e285711bdd2fa6ae78de897cb5a842844bb39d4e13225d5c7810d512e561328eba889f1f147914123ac82048c2274b91846e0fb41d24b1d8a5e36d21fdc38f07220fec4a782468c2b34b429a852716390ade9c782b70c2a01bc2644b7f88b23c925bbd0e52115261e4c381c296df135ca6e84d29133394444c4b6b836a091a5b3d2a9094244a25aed0cb0586491259fc60528ed0fee12383fb069d2a0e5419194954756f46504a0194025a6a54ecf71271a0f6a53fc78d14fd2a0e982916309424ca226cc5b709b129fe3ca879d1511296e9a6834d0316070a529d07b24460b2c8e74a1d818e043a500d4cf0d4d27de3268a82828f051c1a649f1894212b499643c5961e031c60e43c1878a0f02169c2cd05a648724d1d0bf2de64bd4238930a8e3b02cc54e43f98cae0fe438e8a408d13268c5d942458472091434449e5999e316c67049c9976a031c56349a397ca0f2c1d88be892f7456c00d801d143925d656e80c717a5257e57e80c518012506391872522d124c612c89f092330c8c35b831e922b370c2968db091fb19a437b43c1985630d41e08c248b4f001c12385a701fe00b2462c0af14b5229e51e949c8acb04fc51f44e189c24124239903e89c311d423c914285db00ac17644b38aca12cc270444b8e12112a44cc4c3048d1e4e58b83b3178d1cd63d789148e631c243c94199914e2edc0628ac8820706640814721814e3da2081c1032d491a9674a903c8acb4afc2b290aa82ef08c40bb8218843b087435284ab095a4b92352d137095244ca312c74b0811173e5e480c715ad13d627a8f0c8aa75ad496045138af2144a287cd630a6a149c5bb44cf847201e2227ce312c8110460638bb8873331dc6308bb718ea0b9e2b68c5a848328f406d421da5824af4257912a83f717ac9e5828c83834a048f8835d258505a664d8c690782312a080c6d30e41006600c810102d207ea0bdc267048105a6361810182021ccc0b4801902f630d410e8f490a5a30ba0bdc0190732099c0e09431020241940bd81c70392) (q (ReplayFast.packedGroup 6 0xfc44dd82471dea2694529435780020f7408e832306d60ddc1ab88e7046e54b21abc4cd081e00041ee8129023a0494191802b07260e5430d8319048e07341fa894f0f4e34741c28a53121a0d5c8a88da31a8e346a529c001168d0e160158e6f01160e145294da58bc60b448c64d959b2a1294257932c9b2b455c25191669b234c7c23790e09a8f0d5c2bd86290c4e37ea091c211024534e627685a285e7195c1794cc588de11e49884cc184220de474c4cb39e322ea25f0d15f2602128499242e59a6e32ec6a48d2f17c20b946a24415882a221a62fc6671b4930eeb65904a9853421c926847124852dae48684790871007e1c7801f048d26960158a53164a14e44d28dcb0cca371a529ca531a8d2c96000802b1c6e00040158b2494fb425c83b90cf20be11548704a5ba0f24344a48909894a711e4528c46f2639287e237920c93e344ec97784a725e516d6a2b9179242a16d490c49b3869e0e920f1d40d18b6078a4d6c5e3035238e20aec15d0389261e0ff8b6a86ab0d54191497da95a349a38ac39d0e2a52ba49fc5eb29e63dba473c02b22060f3a165c8e71d820b44165916d14a51dce3e094dc8c27184c23146b58b46420a2f1ccc5143d17662f5871884c7130405a8263129d156e04f977883973e0c0e543f79a724e2a1ded25f23f20bec97243aba1b64c6c238933484c7156c24c40b3877a0eac6604087863239d200fc0b307ee40b41a74001824e0494131801f02da57940008087284a071c0c58c290dd9021e00f816d04c65794000802b010e50940c5804f1f61021e000801f02da01645a782632bca00ac7fa94251a42071c65985950b22062c04383d70f920c8c2828fb10f3e176418a96ad130d021e1318001003e05b40e38087284a063c02c8ff50b2a348462f832288b7116c79244378bc610dc98585e7261110de2ef85e12619007e0928127003e006213bc2772e1d0e8e160923c870b30dc3318c3284ef57e41d141dfaa2210dc17c8e78803f049c00f40658aaa285200fc06526d2007a0b8c9f1094e4bea00fc01f04c60194a9a9058803f019400f81b5005609dc0b88a0b1ff505c60328173036a05c400f8277064603e453e8309004a104c0ef87712e9a0f6a13bc06502e605c400f826306462a7407c84fb04ed0c3e8418398803f00ac00f910d04c60c3c03281b500020c8c53e832309a6478c52889130931007e015800100ca05cc0da8171061e007c08e832314fa0c24209840903be5a046fe8f0907b624fc60e93c309c20e1486e9409121210da1f6c29f121a11dc21c430f80ca05cc0da832314fa04746fe8181063e16dcb484065861e019413181c303165794000802b06460ddc14993610b86004c7b3906923c6134a187c06504c6510c65995e51dc616fc37641e39642333a044c0892286459c25491628113022498484ab2669022625784ad2609021e0e1818f061e296a032c08904c6070caf28cb31a42510c00085090a0a062c61d81e30b5a00ac9e1836b07ae0d4cba9808700ca42120f1cf1b22061dcc2c4879e8113098c0e1818f2886348400080590a0a4f7c044401f803e26cc29389ac83bf10241f881df03c60fb46eb952c81ef0ac4ae880f68b974b8c8d081f12269053672f97268003049c00040f58a823ef438994488003000400c408b921a10e42388a8e81130c8c35a865a8003172c08f85cb011602240db800101ea44b453e832281eb172c0458263000205b404481b7138e171c4be89cb09f2053407a8d25864a091a4f3ca4b06d60804540834a8b970494000816d04c62d3c4f38cb31a425794a218a81108a0dac52d85cb0ba2170c131802b09a63b8c4438013093247542644c5f88160f6c7128c531e65279e000816d1fea1654a218845169e50c41318d210056134c7fa856728862a040e195e519660e9c02f89e718be3494842940d0a4e316c6c88d950cc63602692cf27056e16fc2e48d25110d317e1318ff50ace57945d98c5f10852ece47384791d81279e2fa97ad0fd22ecc4f34c5f87ae26d24fec2f905f627f207bc45d01ed1fee2f08eda80f30e3403c47198e3248842f392228e3317942f085df24490e161c287fb08de1c624f3c5f5133a59541e74993941e18e2121c24322c525b6af0945305ea1d442ae4001823a00040b8976702e613fc13182768ff742948704719a41a4c7c1ae929e870b11b423c8f49213e0d748644243a43a4cd4121932884ef0c9419190590812279c3a581e304ee5d1c1ed4277870a104c2048e191c4a077c6eb831e80bf17e433c962d1fc25d9c32680112b2d00064c9836b06ee0f5c13181270386510c0159753000209dc88187190056049c13181c313260f5c1bb836b2ea6000413b944322060f3c79385c9194a57943fd805f19e6243693f8efb1dc1017e3fd8263024e070c4c983d706ee0dac0159753000209dca219103079e3c9c2df88870b9232942e595e5030240cc0c5819f2a6a34ec20784f707c2017c77d890c8ff7098c09381c313260f5c1bb836b00565d4c00082772886440c1e78f270b7e221c2e48ca50b9657940c0832306120d4c0c587fb0eb23b9c7a447fb9a7613dc75d427784c609dc78a8d2104c6510c540819500560194475908480cb348413194431502070c0ca892f06460c5481983532bca32cc0cf802b12da01942698cf3096a0bfc91191eb00be) (ReplayFast.packedGroup 6 0x13e49564ac9a7864ac2372c6e50031229e9d590a906ee0a5c23a92968e07310c84a423b8e06019c008823b040e286217bc2f7042206ec0da88a695132a243094ac589324b4a55bceb108792a5e0408ac894fb167c2ce8dae90d721ac9db4a57a89a1dda523c03b2c621e9a4efd407142a08624c0c98918a505ee0bd8a0292275c9c8e4814c8e4b0be493045fb958a1c94391922282f7049c0bd801886771c5c1ee417b8d8619ec09480010be6291c70a870b02f654d4181417b8d8619ec4ef85f3148e385438583d306460c940948125024e26042fc85fb0b7e05ec23f8a5703c60adc489833a94af0004497823514a728a4065861482f71b0c0bd4a478d8619ec1928129023a277c00085c107ba291c1ca900e948f0c948128001079e54d4adc8fff03363e6c1234a3599a636140658bf293df00041ef8a5f07b1277e093801900021b0c2f983df07b21c3489e49818d86260433d49b386f208624c0ca03000217cc20387711302267c52f83de933f00041ec4981940623c6093801887f71e7480e84c882eb05d402c414787f6051a44bc1270f270124ad4473ba7be5784ac2468b805624b43948a870d0a102a338d58d2e8d18b651289b28a931aec7cb44d5a812178c237847525de129c89d44d38b661f1c26b40f581ea48a2260c47f126a135a23fc4d509a50cc6000832c864f0cc458b8001065a2ec43458bc909820cc458b8001156e15245e9876301d22f1423f8bd71796108c5e4854917a6316c2b383270c5a2f444fc8bd90f7e1d243d287090ce24f32345cbc906622c5c1d383b1178e1a2c1e58bd68d171c347e18e8e8c5b2f242a48f4b17a515265e484c106622c5c0008ab72416132c5ec8fad179913061988b170002152455b447f8a662f4a198c33114a510ee1e4842886630cc42978bce866314e45eb843b156e2f2c1988bd5099a2f34133819f1792094c23f8bc509820e9c3c9854386da3c92260c7b908521a2c4318bd9112e29c4260447f979213345e6868304ce0c9c21180f908fe1e4c39d447f8f8a3c9468e861b06da1b841fd8fff2ea110ee2d483318a722f5c38587c500562adc128808109962f34075833108fe16cc5e4822f2e82111ca0e87ef112212f43bd88d717610cc60158ab7064e1e941988f3b178a2f24223843a88ff132c385847f2c4218b4445447f8e72159c0158ab709962f345e584df0a9e2f4423f854313de22d2345c68313bd13067b58bd0864f0c9c5eb84c10a722c5a260c32717ae14cc2968bd3179e1304b248bd489830c9c5eb86810f3a3824478889709822adc3458b17148e14b452b8e628d17130455b832717ae1a0470488f10fee020412887f9283a03a451a44c1864e2f5c311868100022c5c5e48253079a1732193c6b70982000426b84c10d32000435b83268a93020c5d844c1a8f6187435b8bd50d162f4c3c784c104ce1334a6e95350a922f32260d47b162e1adc55b80950102135c06f89d50d5e13042f18bca8d1726042d58a53162e267c5ea868b0a4e51ec5e7955f1311267e3ce8a7d2bbe267a53ec5ab14a62c5c0008ab704b21a041d3873b97921cec5d8499f8b56294c58b868100022adc12c899e94af2f3c223957a8a93160c5e58bd90a922f42529c53517a5291e5e68b172d4614b45e7499f97b2267c5e54a35978a1a645e647b380f600623d6c7b30f5a341a179c2f30f49287e51a8d3e85e347c4178912a934b56346a643bf9656318459883bf188d2686874904e929f291c7aa48e791ce36141298b8891cf096c66445138a262ef464e8c8909da38ba289c5130af215b464784ed192d144e5dc8bc309da144a3f3c0950031183e3078f308d8b1cac36286388fc7160c27689a10b661e54a9e47c98f4a0e4452b47a780764cf23c8c35f1f55024600a801d012116d67ab9068899f01b43c8435788ea0d5a232c45309b90eae5f88bf886af119c8624343872a0ae2121cb210cd2317a0f1c0731a85075e6c8846d08f243220d7cf49143e41da07bd1d7035d02661ab81eb06a60e9c000802b02120ddc203840107ba0494191811d01ee1f240eb8567041e066c1cb839303c6090c4979085094e0d0c18a94530f4a3fc4ac685eb05fe02643f343438002442c8e0424380023e420f1c0010056400c0f1908483af0d5c203802b01ee1f2408e832304be0ddc00083dd024a0dac1a98ed903ba075c12185ad062a26ec54b42439db207740ec8eef00561f2400083dd021254b41ca914f048600ac5b5827683af00047e081d70b5a26ecada41d78056454448640f786ae0474191837700020f74092836b099a16441c0840706a6000401581091dde3b640eb81dd280a133c668824304ee1e9c2d68fd713760d0cae885c101ee119427b88870fc6475c2da83aa8fc71f8c84245b5a06600ac8eb8c291876389c413881b119e16d23d3d52d0c36022a267ced9280a07740eb8eef0612009412f8001005645443d385ad13760d0cae880f708ca3a5473784f7125e421459280851396316426747a7921a29f41c2cc2d010a2d121abc36b00020f741ab83850b5a26ec00095b8870b0d5c092837716d600041904357aab60d5a121cd9504850d5e000802b0646047409483dd081e0d5c3e48385062a0fc41f98f00870b00ac3e4840f0252134c2db8393010e0fd44b74357881e00041ee8129023a0dac26683570b5a)))) (q (q (ReplayFast.packedGroup 6 0x25ec4b182028c233b5425584a1236e46cc0d6864d097e237454442758c2209d435e4a4b80d64e82513d06314c646ea50fca0f0031286e9d88049005656a48d68a63237650c423491a88bfb17f44e349ef808a43ca4f6c0452f2525f60958ea1236525eeb538e3f00ce01a41014919a66e45a40f891ba8fbb037c0bc82908d0b065c1ce462f8fba15d45d3442d80020caa20fc91906590ffe7d68ce685d701040ac9433276d070e4be8d36820f0974000841f03b605b417583ff0386292c0e28a190e520cc449686850d1e1a4450b810687ff0bac0b68001125a0ffc0e390f706610ffe20082eb02da08fc12e919303b600040db94bf12225b3431783ff063e10b4789462f836e5b341758001125a0cb472c862e85d71ccc0a3c1db028e06dc52582eb18a60ffc4b4c31306450bae000892d05d617442e18f230f860cc2175c147000209740b6919307ae02441a6414782da34841eb825d083e0004a3d82eb1c42051a1aac3551922319c64b89ed18e90d561aa8c9d0ade31da1aac56914350bae202816d2f6a062cbdb8d2107ae076c12e8001125a0cc43e18c530e5a0ffc38487071f620c8c1aa82eb0886176a4a9d05d20cd1dd64868a8f08d20a7a34dc3150d351b86093801909ef00041ef433b91e205ec00086e11e8a00ac42687710eea19e4b168ef70c9a293ca71895306f2140c27b870b067513de27b801d1a860f3a4a9c77113dd1b861928127005620e400c41478dc2051a475c64d1949229e124824d168521be1b894128df31e5cb21466b80024f943e3832c86871e543c680a106850d263c683910691146e04282530f72189cb92843a89b333cc9058b46898b29fc28e437b8046004c1748a6686c317dc4ce42cd824e424c01582cd24ee11d423792690c1a49ba166c47921250a1e1d38018850b17bc01a8363059a0a2a123c06d011d036609395a8819b036491588a723de033416182c52152298c95940cd850e4a5c45391ef019a4ad42f5828510461fac1b08109024e0494854912908d60bfc06192a1048e505cb0f925486c30a1c94b836108ce4a821b0c28510364dcc1b09129114e47bc14392970086208c3f5881f11c2033495a82ff0bd63a8495480c32c3e12fc92a84d70d3a4ed21b0c8a723de0a1c94b8043019a4ad4142882310de0d84008804521520deca4c92a886f70a1c94b847708d64acc30792a086c30a1c94b88a723de033495a85eb050a207c470881b26e63f6c92a82fb2f264aa424f89692c7e1a74144c4b509ad0a1e45391ef019a4ad42f58285103e238437c82872252049414492a102564aa432083610d3a19b4251903125610d8614492a102564aa4142881b26e21be41439129024a01447ed925528820f8405280cd256a19049c193731f16137426b84b5098a58fc251848d256214f42c8858f0b6216bca1682410a3625ea144c2872252528c23692b2850f1be445391ef019a4ad42f58285103e238441187eb10364dcc01d82872152583c75092b3255204ac79f4287914e47bc37c828510364dcc01d88230fd6207c47080cd256a17ac75092a9025611bc95040cd850a208c3f5881b114e47bc36182870df217e46548ef72152495401a828902120494894809d2c1203348cb81f115910a2606c922b195242a402e88a723de00d436185f91dee49549b98d352252135cb0484b5232e11bc950812b255210ccb1f837b094a2c5a143c6c301b20a1c89481251d36136433d4287a52e0a14411886f114e47bc2f886c32786392c9584285914e47bc14392b30d9219ac8948f6f256a17cc47589532512229c8f7866b22523dbc95a803b05120be494b82852c120d848cb4953914e47bc33591291ede4ad414392b30d923e2c41c48eb9dee4952335c28712a64aca26cc66b08a61362381c703274d0a1e1438b2b0df3229c8f786f922520be417f9255256a20c636188ea8df3229c8f7812519ea037c92a82fb256a082c361867b2a6a1372143c8a723de179406c922b1f163d6c1438f890f4e4f648548353005e44a48cb812114ee08ec689466baeae037c202867a848f44a445391ef25522d9c59640d981b24acc1238a632151091e1918f8b04ea0c6406c92b30c2219ac35e92b5048e44a437c80d90d924aca35ec6bd0be6287ca3e47e580d622da335d28906460c4492a83090f6642a4035866b10624ad2335c0d92566059e0938166848f036495980c30fc905260f58e9a81b30c8c1889255114e47bc123912901b20bec14792b481b3229c8f780d921520c8c1889255061205247ad4247914e47bc06c90a905a21794191831124aa0c2417c87a70293206c9b88903255211dc238929702564a8206cc8a723de1794191831124aa0c5c1848f8b144e0bec59080d922523cbc06193711036237c7b786272cd503660358275008a19ac08f8e1d036e06fc38180d90292091a590ca2700d60c8c188925506124a24418c8312741289e51392b49063229c8f78045008e44a48cb836112110a9e1e982a68fcb1f9445391ef17624ad417f803506222c8492a883126e202743f5881b01a2020c7b747e5ac02229c8f78bb1256a00d408488a723de0bfc5e280d10fca4dc45908322978b027c04e8bc525512ec630886bd1ff5229e5d888a700312f16532925497632ec47a192b2976350c4595c473252d2c862d683091e5e495258bc1332562) (q (ReplayFast.packedGroup 6 0x26c31f82aa813300ac31c809887ef153475343b78002026421083dc85a704cc1fb42a58c9a3b3a145c5e70dee52544904279823e1c0a076c0ed13fa17144ac82fd13fd0906093828683cb0c84385823482c323c45f583a71ad6079469183d31da6103c1bc87bd00022dcc6aa8c5d049200ac6bc969b10c223b442f8829010a189c29786930a3605846b98d710536344438585b7084638544d28e5700264db428441e598ba00045b98beb04920e9c0158d791ad65a6c42e883504fa536c6b74161876e0a7416a415788421c5c48f41498096292a078d4651c2902d62f382ad030d015602a816080f317ac452889b104a23d40ab828c80ab3a14054812b229a03c4877805522d20524120835306ba0d8c893913504f204fc005879b09fe13f414585d10b86271c05a93f50e76079411b823900f102d609f82791d8a126400d80b5141227bc1048a2b071e2952145c13f0f36414c9af8fc70ac23b14504820922d50906095914d048245a42f584ff09fa458c8ae875f0da65b6447a88fb1136209427480050519090628684fd22b9052621885eb04f609ac054865d0cd2197c486814926f2514c88984b507d61824031912706ba1b542de881511d221e414586f08293299448640f1815204ac8a680f122d20d9c477882111d205248ae84f922c61d7c2158723048244d2145c52d08ad0906095914d1d0a11bc82489c7024e2a5450b80950b82019c24c8559187d05262f582ac81e310c42f5827b0152197432f890d28a63d041f083eb0622449c889860912ba45a2054c65d015210cc320849f094e1694135827b0bd605240a69143048219a448684ff09f243bc8ae9169007e23f409986d3055a03c41b384810dee1b6c8a688f52f461f2c40c82a522250906054849f094e05348a181490b4a17ac12084ff21dd09068b488ef055a13e48ae423b81564f3a078c50d01e105660d4815482af19a4b6c40f186ce17ac09986d3055a13a4477889b0cd203c20a6c8090291052e09083490475052605484a30292129c4929162829302a425193370152128c8da84a722c6140c0a4819f035243640908094829302a425191b5029216941b3803f093e4c14253916300a240542f5827b0fae4abc373814b02420534145882310421ffc4748155085607ac3918aeb1c7e06dc0df8240829b048454a80951a1e01a40338f2d029a09744f3414b8152128c2d285eb094e458c1b390d9007e05243eb92af04f6055c169908306d6052a0abc5eb06ce049401f828b10461ffc7338154829316941b3803f0152129c2519163093e4c1433488ef10461ffc0ab8131255e05640a4815482b3067c0d481ab21b24b8c090836b028229da0abc157277e05640cf90d903d6048471f45a58152127c25185a5260a50c490e4a7780162a623ebc1310daa34522d2c5a50152127c253880922851d4e1be944e8b4b02a4253880902c10836090903082e304844bd84f900a248a407a8415041a13720b0d431220902a60549157095e4ca432e817109fe02a48ab865d02e250c48d780a922ae12bc994865d02e2484c2f582ff0fae4cbc15688ee8247064451e87528153049406f80a925f612a410b932881533fdc0288a77235e13fc27e932f26524c8c3af94312426048c000816d02e605841a4949d219e02a405385a514124b52091c4fd264613fc994932f0246433c090823ba8ea38fc0bc823a82471d7c7fb85a525aa0de40914a7794ee50c49094a779d36085c99481eb00a229dc997875f06ce23bc41188210ffe23a40aa8539085529de17d8dbd24ed23f61b385e70da64e2c452889b104a23d447e88ee8faf13e499142ad904223a4411803f06ce1b4c15687d6927f2c94000802b2b611e862f5893e8d37194c34d423b864a08ea17bc32505ed10ee129843a83c71e840f144f1802a13c21a4c32514ed091e3ce83488283012c123406f80de05024d0c43f1341260e05a8c148f371e6c4c14a1b8056286a554c25b0b565a3c0008aba9513108488f47d98ace1f624ccc25f13311d4e000875285a70b4c84e4a7f84ce160cb9c4a4f84ca160c2d94a2783320c9c55c8ac2943705ec77b4839864a20e2392c72523f51486290851f0c2e11824f7ca0904ba261a1d1c3a3240d057e0af947492fb18448d4847508e6289a308c97d0bea18444f79709235927be4be8a6308de418a4bec6111daa46ec4f7906312fa43cc09084dd09ae2a2420ac121125a012c0368415048e131c0c8826526de265c120497d93de418c50d917b007646ec2f28ca9237a0bfc5278f6f1036208c40f93730fd623844be8a88949f27bc8318127149d24fe253809f1ede24fc5544a4f93de418c50d917b23760b146879182927f190425382ff148e15cc49f4a058bca22249b9882511be3e2431393ba8c23184483186c913df11e48dd461193de01b48d68a4f1952184450d917b14c646ec4f7806b23060b1403691ad0c06016c2f2869d237a2814879803b1d060bfca3b86430c820c2453f4a0593de00ac50249ef93de46b454a8a4e94ff46247a091b293df298c8dd802b135e11cc8d44611805629fc8d48a4f235a01b47e795a90c2227ba53fca63237632a48de8a7f21e6129c8d9812b151311b48d64a7f805628140158788841b0644015820c8c2300ac49684ad237a1afc3084a4fa352298c23491ba8d7b02b449680451336) (ReplayFast.packedGroup 6 0x16742cd97a709565c6a304c5a10b3a166c67484cb19ed015e02b8e32894312844d497868b0317b401e93b710d24dccbc384671fa9139e2f782ac890b23042c0446b904a230a1a1c7c509750036006902f06860a3c749445788fe23742d7896486870d0c8008457001a40bc23585f30bf206b44d1446b8686400400682a5205d0d0e006902f08d63f44b0485f912fa1214252901f09f24044bc1889f11063c0c1a1448588d63f44a188f17001a40bcb04897d0bf2115c72480312f0e222444286c31dee1fb43e98f6d2f060be4b0d901103e25e2a235c45708ea392222bc00d205e115c53d90291952184222bc00d205e115c0b3902888af3fac006902f195211a47e84343af363db20f6ca1b140500361a1800d1e2e07b4814845708f2392222bc343001a225c78b4343801a3c5c7f58343205211a42388fd10bfa39221a1c00d1e2e5df47f5800d1e2e0d0c724846b28623f421a1cfeb001a3c5c2d0859f0092583c09393a11fa25dcc02d8f4d0c12115c4398342801b00347e884750909127e24f9788801b121401a85eb0c1a3a4ca51805120520b44006881b267a0494355400da94640a42d0859d0b3e4dcc44d84711fd604ac80086412f121234251800d203e139c27c90108c1b1214306846f1fd518363fc90290d9218323fcc2ff090a16847ad881b26e611c46ff8feb02564002242ce49024e39242428fd10ff240a436494c30fbe137426b87c50cd65dd41328881189e131cbd98fdf032225dc73589a69103119c7f547f99c921214308c4731fa112162428e9300760bfc2f5960f20521844800812b1fd61fe46878f4c8ff3180c2d0859f058a018c99e8387870e115a308d60f2052121474985a11bfe22244128d0f1ede0b147a64485808a048435584851fa2528c0a590290c2200fcbca9001041a407c2518a052f11121624297952001121602281210b4216742cf8641093e121444088752b5222dc7f5805b00d6115c3048f4c8d570bec7ed8f6c8a8f224445784bd0f02151a31fc7850d5618fc6c346ab8b3636142cf8d810b3a360c3e387e28c7f166c6c2859f1b0216746c18229145a2bcc31f8b750ff21aac6c44a2d8b4235fc2cd84cd1b091aae3e287e28c7f16746c1859f1b02166c6c28265032229d2166c09d013e0b321d0c68b2ed9057673289a481ff0974000892d047e019c07f815c86af05b47fa4335866a11cc1ab4335866a11bc23690ba866b0e849784325864a0e8a199ca2d12510a0e26f96b281cf2184476885f109620a404186270f721a9caea86ab05ae0b542f5822701ce1e0c31f828307120ccc19a82a29497013c3838136948315943a489ee947f01cc4ae46a98cca1aa251ec479237128ee4678eea93d311e488240cd9d9a27a44be835b019927a61ae89e8946317ac51846258c4a1dda51bc84706ce461c17c90e69463179c8ff4953945640e21d1d06712a60e8a517ca3105820b3c9264a2b945e0b041679112864b28ac1928a2f095a28c691082c9239928be88282c921e928ae40984ad20710c9616082cf222612b49264123864a048a0b8c32502e102661928098943f0c9461f4275864a09d220ac32508291af619286bc92f70c944bd40b1864a02c2462c325118918b6192862c898b0c9426249a5864a26923e4c3250f91184e192861294330c948b545b5864a16d2043c325010d283e1928e0294130c9470b4993864a264a44cc3251131080e19282028b4f0c942d34985864a26124ffc32522b50e7e192839e869f0c941a747e9864a1fa2197c325065d27f6192914e828b0c940a24143864a050a107c325041d266619289988ca30c9432849fb864a3aaa34bc3250d2d27be192915293cf0c9454349b1864a35924c3c3251a3d04d6192813492ef0c9472b496f864a3d5a4b5c3251dc525a619289fa8e1f0c943874965864a38aa4aec3251cfd25661928cb880e70c940394769864a1da23cfc3250f3d001e1928006924b0c944d84921864a290248fc325147d21e61928a3c8dbf0c9436f47a5864a28ea3c8c325146d1d6e192896e8e8b0c949b7473b864a28c2381c325145d1bde19289768de30c9450c46c7864a247a345c325141d194e192896a82770c9409d4565864a1e92268c3132d050fe6ac884ed2e390946128951486df041c205431b8e1a0f5400084d085e70c9450f407f96ea01fc630401f864a0de44b4801f0de20f6c1ef89871bfa2a0200fc32506f216b400f87290e56283c34589a507e60cb400980b70812102c4cf956f042a1d144dd936d1839007e192813f06de091c00f872b06360bcc1fc8a0f0aca0e3c76b431b8ca60c5471e401f86de04fc12386f1003e0dbc1ed401f864a0e3c00f88c529260c4c18d86c707051bc60dd83de8cbf179459f45c5879a0f922d2c24b049a2dd40008af28ac316c428445598e165642240c7c7149d1136192804b138e285c51b85c1093239448d24347809603620a3c347028e0f6a1a1c86912410bce192844d0622006c1a182f2884705ec1524279864a09e218dc32506360bca210c31f0b6e5c821c5c96522f90d661ac960a85d7436c23c93348557020c0428ab0853300ac0008b388517587c13841ed8bee350204dc041085e1b5409884ad0516248414c82eb0eba1d6c434886d049207b442088e914ba1e44b0581832a4e1c0442a885710a6212c11588db0716))) (q (ReplayFast.packedGroup 6 0x4fe119800d06a2179c2ce859f0b363ed40be8fbb086a1b4c27288a5113a1f4c419887506c211fc25f8faf099e3ca409f8ea7152237647ac81cf0c863cbc2de83090c020ae209fc2331f6a0d84006835102fa3eec23f84bf0986139444f88bd08463efc09f8555092216247dd84e5113e22f42118fbf0b3e166c2c582731b620e7e6f28c0d0cc6031c6f0802b160109ce7d78fbb09ca227443a81cf2efe133c794827300e63494bb1867f1f8a01242388e2286c300341a8817d1f76139444f88bd08463efc2c18351001a05f47dd84e504663ed4762813f113e22f42118fbf06c216c42d0859d0b3e14142c8858f028a0e7c6ef8dcd1816198c26584cd0a750e7e3a99229097e283a1b0c5b10b42167428285910b0636ac7628a7d097e0514914875282fb08cc7da8351002e00342cf817d1f7e1d7c257978d117e238c7bb8f59042b0d64753892709da36da0bec2331f6a0d442ce859b0a9a0fdc7ac82fd19ee08cc7da83f71eb202741a886430a9a5ab4762813f001a179c2d785b10f3e13ec759803902fa12fc2658faf08da3f1410a83611ee618c4794421586e2002a0bec98313de1464692413f84663ed41a8800d1dda0eec2578fbf027e3eec1fb854d1eb205f440d93711ca60f8410a8f7319561cdc79284bf08fe16bc1cf4215801a3bb41a882331f6a0eec09f8fbb095e3efc0be882111d2153417f85a10b3a166c25b8663042a37ac6ea85af27ca133460b853b818e2c2a10ac54d0c1105f60c384fb1d6504fe2578fbf0076167427288fd114a227403c8eb3104a22ac1a9835d06c63dbc7b98f93027e08543cd824702fa1c6c38f8fc50d8a18e4359856482fb167c2cd853b033e02140be8e2287770bfc01d85e70a923eec2728e8b114a227c7df88330fda20944708187277a3acc1ae8f73042a18fc3bc8f590776394c4a7961a8a9315247df875f2f1a230c45f88c1104a238c47c93bd1eee12dc1a98f5914f23dca2a4c7850b3a087c114877d0b3615340d58db9099a132c57d8dbb297a31d2119c00d06a2129c2d08dff110a22fcbc682331f7e1f4c2728fbb0356129c2ce83590b1e160c2658dbf137a337a1acc59d0b3e166cbd48db0846716846ff88850fa613949b988df111220943f684a70c82179c3c2821f04521df41ac823305fe2cb47b794bd0cd908cea18823286b3129c2d08dff110a22fcbc687d309ca23a42f390050a923c1414b837106ee3e047cf872306b115262d08dff111220940c384fd1d8d133e2d0859f293d12367be84e486a3005c2468fcb06a23f9c2a48e4108da408c2fa84ce8a93005c1a8846f1fcd0d4600b848d1f9604ac7fe8351068e3902267c017091a271c7e54351813e005c2468fcb001a16842ce84cf090e22143e988bf09ca403427e83511da1133e00b8479204617d4018800d0b3a1294a18844520363c4476884f903520d9c169900c86a30d4427c901a891b005c00685ed08e612848118ffd08ce3f9c75784751c81108e257978c87073c14119c4f91dfd06ae2d0859d0b3e5e746d441598192370a02bc1271c09005e0d58159002e0a3c006817b0706015c2f684a11d0212742398e870d7608cc23a8a691c0a3d0c72a42338b3a166c434886d26e622fcbcd82330af9015e0bd859d0b3639b47598fbf094a5e1c4448885104a22fc2be87590d0e3bb401d84231f8a11e423689451c46015c7c98127099d108e35d910d0ced0e0e006828f002e06ac1c18057084611b437f8fc48847119c02bcfaf00ae39c21c1c17b0356056400b828f001a160427d83831f76139444f88832f3615247ac4383891a05ec211800d051e005c0ac81ab0b0213ec3b4861700ae39f42728383113e1d6444196692f36358c73045819d66015c727448d8d7e1dbc33d44238d6258b21c1c00d051e1b4c272889b11ea1fec53d8e868357005c211828f001a39dc7da81ab1fe611cc37f8ff8835712ac2c0817b08e63fe435d970882b3005c211828f001a05640d584731f6906ae006828f0846005c0ac85e10356128424688852f0e12941c1448d835612340ac45498d863bda246c5e1094222fc1a88383a78a3efa1a8c59d0b361294bc241ab82b211cc73641598b3e166c0ac8e771d0e17cc35d85491dee58b432583831cc21a2c38d979b1cd222140d588ad0a7508ce73087591d1105660ac8fb51ff21aec78f87590c1a4f0c7f9415980ae027c7e286bb0be616842ce8f1f0a9258b43ac863d0c960e0c246871b0d1622147c988e906ca10aa02bc5ed0941005e006828f002e108c02b8159029e17e42cf969f138e5d9ca18801504663c2c35d85491e3e0e0c426864b0d161ef47e184bb038e2964774835106ca2d6a119c3670c2223bc17c823310623d92308c6c3104223a440d93730bf2329433d8ef70eb210ac38d83831ff25e6c7b2415984663a1a02bc5f9088a08cc76540178bf2271cb04801708f2383200bc00d051e108cbb3801700260044a1885f9138e5a7c2ce859b00ae184433e81591df2193c782467d8b3a166c7168e350c9f1294bd0415986ce2e9441187ff0c9e3fcc0f881588c9f167440d882111d24dcc2d0809f091a16ec15446119cee39547028ba510364dcc238979b1ce239843278ef705ea19f43a5870e80af003414794312ece17e44e385e109f2015c72a8e7d0c22381202bc47900ad18461568ba48c1b) (q (ReplayFast.packedGroup 6 0x23e20bec0412946005c0069023202e05947fc812b1fc611bcbca8e3a81b701e402094a3001a167406d84791d96402401981a905a60d4c1b396231e15036e03c85030082528c06d90091c6611b44e38fd90b7e05c4aff40db801a139444d88f51446003436980790082528c71d8e0d05520d4c1b396231c2501e609280410296053ca518051001a01e40be81ab043e13944528825050a3e941088cc101b606d40dd887883570104a51814b00f211e40bec00d0da6010400b8e3b1c821c7c272889b11ea13fc70f8e3480f301040a594a300ae38cc23c900880af13f4020c04100ae01e400b800d042e17b401b8213042a1f74114817d035611447fe849d276e08cc4388825050905f603c8217008200dc1098057042a013400b901b02fa5e4c7f94233801a005c0d582f71f5108a600b800d1e0a06ac7884217801a005c7e580791f7e05947da813f1cda015c228821580f21422020c05700f204fc00b800d008239b47e58fbf1c4605944f68fb482cb128cbc04041842e015c4968079002e085480d8e3500823b1c3ee8f05008605f47f980ad100a07f410381650ded010600b80792036015c020817d13da3fca10ac217002e00341148041035639040228467042908a610b8057002e00341148ed11c821f74788847320461f9425c84671e8e3ea47f382c106c63abc11e849d1ff908a60068229035611cc45d804326e6127c233821f046638343ee8e12846708cc77c8eaf1de508ce3ee88971d71087e76587dd1e15085e006805700f204fc00b8e8d1d023814254978d042622ec021887326e6395424f8e772ee6396c2678e7108e63abc7434057842e049409f8056842f01e409f8217043d06ae2f681aa842f00dc10b422989525e3210fc1251cd9085e0928213801a17b409f80171d1a3a040d5c4a910d65e3203cc59d0b3e166c03c81ab0426087c75982170002048471181a904522e842768b9a845300042d0859d099a160c5c94217842e037c03c421f89f6084e03c81ab043e3acc026800d1f76139444f888304763d64bcd82131f69087e00681ab1f761394452880100f204cc10f93bf041a388a10fc1ab00f200341a9836705223bb210bc21700f106ae0d58079043e11d471684731c76119c71484bf0c1e019423f85b1000d087e23a80171c8205f423980431c764fbc70941ab80f20114090897b0356119c10f80d91fa9087e0908349002e087c7688eb902fa225c0218e96843f011400b804102fa085606c8fe6835704844bd899b0d7a19ac261847e80f304fc00b8e8d1cda01e4727804102fa39dc2398e8708ea381475784671ce105f624f887f293101e609f817d1caa04fcbc88043027e005c746800d0882139403c83631cd211d425c8e0482fb04fc0be84751c0905f609f837d28e611cc743413f801a0d442f3813f007a12b422093b7094221b445f842302fa3fbc802847320121b240d5858309ba11d40938e32835716842ce8dab08ce12fc7ec417d827e00341a885e7095a12840be8215035613ec75f41ab835612fc27d84671d71085601e85e7095a4edc43688bf084621c4412886910e64dc410a93bd06a60d747c093f114f20f847298f6082fb00341a8813f007a179c25693b710da22fc2118871104a21a44398187042a00341a8813f02fa12b40d5821f0b060d6210fc59d0b3636e466f84cb137905f601e85e7095a4edc4388825030e21b445f842310d221cc2ce859b02fa08542a68dbf0b1e36e210acf05042a11d471a4215912e049cbb98fdd099e3cf20e7c1272ee505f601e85e7095a4edc4388825030e128477c886d11d211cc7fc817d08561c8cbb28f9882fb17dc1b286ed1f3104fe0be813f06a20034a1884f909fa073c74b8ec70ebe108c46188bf1182209447188f9277a3ddc25b83531d4629e475441cf801a0d44119813f286205f427c84fd039e08540958fdd08da405cb07846f1c6908561a88017001a167c3af84af0846230c45f882511c6061c7bb82151dbd073e77c8ff31d7e108c235818682fb04fc1198351001a05f47f784e5114a227c41288bd08463fcc27f94311d7e061c77c417d827e0d44006859f0b3604ac139817d039e11fc24882291b6212bc15c8fdd0a062d4c10f42b98b3e166c2c58589073d08a623f848f2f7248a44b984c508862d7a0e7c12b039e56b43c687e2839f005c493812b06a200342d0859f039e36a46e984af0cc6160c6e78fdd0d92087e2369016839f50c42cf84cb099a073c10f8af9160e198c581421f8f0a087c114877d0b3e0ae46db8db30ebe160ca5e90051e0a52dc7b742b9818e304c3318c0e839f161c1308f0d0f1616ca0bec5a10b3a167c2cd817d14fa37646e684cb1bb6199c676417d9d4e04ac2d0859d02fa073c15c922917250ae62ce812b02fa0ae4a1880bb099613341b084ff0a3e48a411b8b87156621140638b1e86c31e142ce821f04521df480295e71e0a13945d18ab3114a52f4bd242b98ace12bcaf38b86839f0ae47ae81cf1eee239421142b9a8621b4c272851f0a3a08bc3c687130b6613fc15c8e971d7200ec45084cf1d5a455474e42b989ca229441281871de611bc2368e132c1e3c2a0e7c1cf200a3f6427f84cf1d86147479b81a90e2651847194273a86221ec43b88250fa622fc2728423070640140c384ff1d8505f62ce859b2f7237b491485391741) (ReplayFast.packedGroup 6 0x1294b1f80d1051111060b39057025611c48cd43f9a2e20bfc1fc91a2811b4ed40468f2e887b059c00c443b88ee11a482b8897233510b609284238f66288482b40ad815a01449e94171938e16fcaff81710a05059e0b391a1195211cc8cc43f985f207b48c343c7a3460eee8d085fd077605241c543bb8bfa45c417f85250bbe3e241dac81b1046207c9b987eb11c23a841da919c827f17ac09f43b5825611b48cd436f9012439a021c36f082500de01e8037008640d21cfc1dd1a490bb660c909083270e9c176839f005624b43608192873f0e9c186c8f10659064e2ca87bd0eee295c4968995065904d609a819313710bb6203809285a7004400d8799132107460e882db061904de34e832d168a199407385a516ea04dc116d5230f02352a09bcf5510c223b42bc857317122e1c53f8b8d0c462ab2073c13717fa14b4073413781ce04dc5f680e705da14e458d40e7845a039c29a8b1a81cf0cc45f682d3045a301429a85271636039c5fe42d3873e2fec3478bed045a30141d385350a4e2c6c1698bfc873f00ac55e822d17da2edc07587bb11ae2c6c04187630a4e0e7c5fe422d980a30041dd86c900562af42658bfb045a2c6c04080eb078e301c5f6822d16361ebcaea83a707690f1e11686c9163614bc49d8bfc877730146008c03176e0cb45f687b9045a2c6c21d886111da1a4c1dd43c1824e12ca1ddc4cd17f50ed61d98a3917cd08b61988bb700022af42658bfb01062fb44a187ef0fea2244430822d07625d545f3422d80022af412b80eb085208b43bd94df17f90e7e1d380e7180a0bb409bc5331801039e385813701cd0bb60008abd0662132c5fd82ed045a020c5db42ed874e0ed42a18be681cf300c07382ed0859039e0008abd131e0e7c1d383d707aa10f45db8bdd01ce2f9a1cfc39f11a221940008abd0f725cca1cfc001157a300438594a92b1e577c2d142ed8002135cbba87c504ca3dc438581910d32041427d8e0f2416269a169c70b131a132c3e18c010aca316cac785a3132a5d22116c25701d6241ca0e88950ef61fbc60288912a8e24aa013c22d004d0b067a180188203040482a82cc8203419402580d905a6254c01d84ff09f204041c58ca910260bb405a922e82030b04167836324824604080924885db0b14169895309f213fc96e80b507150b4e1069064859b5ca497542c98592473a050c0a122a909a600083df07b21c341c989b112950916000892d03224ffca2481c500da285c08a40d182120b3406840dda3aa11fc3ef95db005627543ef860b1ff611fc0928681024e1874000824504d20c9c45396cd074e17346678bff01b909a601589d50c163fec34d81252dbe0a7c09281270c65091601589d50fbe182c7fd869b024a5b7c093880f08fe0494000802b19c62d34619808501bb178c53f96ac80eb3cb403482d2809b1b2412282ed00ea11fc015872101ba0134028967101be1f0c4b797991f610916359947a82cb11fc04a8a170cd6564a03ac6c90f8600ac0b2872d125a1c241d480751e5905963648165270616fcbcc826882cb1b243e1802b0e5a1e5438583a9150a09140b2850887071adc2b2436586ca11d423990de86cb4c2423c90bc80df01bc1b28383073d0ea63ca870b0c250e0e364802b02821f0c3998a5f2f322f7c9a88382873f00ac04a839b8d920df21c1c92f06050df6708914d08de41221b2c6c9005602542704361a25611cc89a43598ce61dda14bc4ed0a2e083c2cb406f8fbe01ba148c36b12a901be14b802b012a0a4400c832106b20d842d6801900561b0c5b593830b7e037c037915513f50d86015836109c10d66015809500320a5cb698291125e0d641b0c3790de50d66028802b0d6e11fc67a80dd0e42131c20f4297805602541ef8018852300ac04a8359052e0a4404b84e086b30ddc01587e686a3019c2644349869214e458e4349971a14b45c2431b8a72339217bc9150a4e14cc6da408f8026006c058808e85df00fc36d88230ffe206c44d8367141a4e2c2b9939085a7019c4fd423d8bda4eda0a1c23d123e008c130814285731dd405942859b1e14cc6c942738736107a130c31305dd080e1e78203064508f618a966484770f6415983ce813706d40d98018801b003404d4233801a511a115c00d045508a600687da844b003448b421f801a236a10bc00d11b1085600688d4840f01a4a3a40b3878e0f04103831b016630ac1d48c26842701cc15e4207984a32d41e383c107620c6c6584203810e0f720fec6dd183d06ae56e8001169505f6168905682cb080c796407580ea007402681fd040e169a09fc03505864cf206dc97519c101e63f1878d0f160fe202bc4bf00da115a020c0c9064d005e2c381dd04c20862006c13f00f2005c7468041001a015c73e84f91d02059473b812b1ce211b42378e872c1e381202bc13f00f2015c727800d002e3a342ce82250efa05f472a803f06ce23f406d848d1dba18fa0bed4310081015e09f801700f23a34020800d00ae39f436984ff09ca3a0444d875f11ea1fec5a98e8681b7167447e8e8a80f3010406d84f902fa11e4006804101b613e40be846d0e3e01e410981ab1d71084e02080db09f2005c006812b042638d471681651c81084e020805101b106ae0208017001a16742cd8e291fba3f9c2fe81210ebe05947798fd506ce266c21581eb090a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bac1b789050d461dfc1b3436f8dd61e0c3c088ff1b590d9ea13876086a306fc000844c869f4e84197c06d06a10bce679817314d50bbe0c882450a450abe4fa8fe4855b17542e38678855720841464041818e0102144c0e70b260c9a136caa90bae2fca119cf2b26fe530c00c420983fe0824692422584ca579203cc58300f108361558a97166107be12e816d2bc9068e0c89536830f1ef44a44177973e149c5d641718fbe1b242fa899d110e004c4e389d507860bca0b1c1630431054e06a896713f5053650c834e828315941f7891e827f0e4c1e74133a6324ccc23890d6825f132423f412d938e16fcaff412186e6414a080d14b07bd0346654801880c3068c1dc8060817b106c20b84191aa5029e19782bc80eb08e40bb406195a22bdc1d88aee80bb018405e805d286243e202ec0bd2c1e32a402585fd23fa017427c91f90e66049c03a8d13274e4304bc980df014e25648fa866b09460bda02ecca9017a17f48fe812700963f6c8e986432c1e47ec68791c30c0a09b402e8719007a47dc0b8843502661b4c8f988151146143427440bd80c2049cb07803d017a040427c89c700ba1b6c2ee82ad206244c205ec03d00c20174654960f024e343c01f85ef06ce02f4090873301a104861b3803f147628844a840d186ce17bc13d81271a1e583c654804b103e238406892e3226a1d7c7ed92610b325e4c0a640d1903a1f3c41088e90e3e0aa421585b90eb21d7c89989131fb618acad983bd19c902f613d8ca9226e4ba491a881327061814467881d0f9e570c236862b259a1a749e0841509b9018601e80bd00ba03441b385ef04f613e405d81271a1e583c654812105fe061c40d88231042207441387ff11d21f3c097813f03e207bc2e58f9d2462244c5758605055224dc215862b025a1b44367875d0d3e08cc1128061109e0e24157413f8ffe2d840aa84af033e4b8c0a0846d259104861b3827b00724ba440992e5119e07c4411846d0ffe4b340aa819f0281034605e84f9195204fc05e80d100ba02ecb07943123f22a4c3af80e70e6617ec6e589e108a630f2068cca9286247f427c84af23f102f605d81271a1e583c654803d041a50c402e80bd23f60484095846d23e502f665489c702a61774a18836705de04ac14492df102604cc05e86d701960342144c9c70b8212bc17f80d105124b6a177cca925ae02d496841538bba50c405d847d094e04840a992de85bf17ac17f8a4685131b4c09985e700720bfc1b3818705be3dfc40d8823103e067c0f8937311361fac470909513563a8429e8ac4841b50c4106805d024e343cb07803d0e660a248fb92dd05fe3a7a144c733138e50c42f384350da602d48fd85fb238629bc302846d23e604ac9e091f5096a1904a9c8dfe841b049c687960f195200f496f92e900ba1784a1891fd02a7204c15686da827f50c48fe4121a3fa47d425390f881a3271c27c85dd2c1e50c406891f308da47ea068c03f06ce0a3415692c708da4b7205ed2e505de47f202ec7b3216a012c02e803d286247fc093812101a23f6c05e4121a5ce50c48ff803f19524bb4518804b2c1e049c6879237059a4f6440d8823104e1fac09092d902565e4c967913907fa03bc0f883092c363d04932412199524bb4a188a3123fe583c0938d0f059a4f6440f88e1094604849dd943701be1a7433584dc824344e406881f1094a291a068d13904f6211c17f81ed25d902f6932827b108e0bec69a92ec80bb00f4a1891ff00ba4f1497680bd216a0404068820d22710346a1891ff25d6179401f82ff1ede206c411881f26e61fac47081211d420342080d43102920402090c46d25d502f602e847925d5017601e84f925c2017437f92ec80bb04cc21a960f216a06a4a5191390bea50c48ff803f04d628c417f86c9133a48dc02e813f0fc2206c41187cb0ffe02f40a940d1a5b204ac967403d81a200f49e291a2807b00f48cc8121286245c2090c12101a20dbc8d085df007a46641dd803b05fe415c1da8f5a8243034401e9199294650c4b0786c921ce45c429283f920ae25f414485ef0f4e206c411881f26e61fac47093c323463a848ce812b08de466a01ec03d087a468a01ec019007a439c0908422807b1ecc0b391a1007a10ec1fc403da0ae059c8d080d1007a467402b8469233500f682b812702ce4684256864108d2466c44b809522e200f46ff84b50c3615041c58a6d1f0a3a0a01ec4ad007a28120b3c6c9061903460b3919901a20f1c21d91a0878f0b040684167a862034622880d10f66415c1e387de81a303448cc91a102ce11dc82b41678882466c8cf842d21ce03448cc84ab07f245c422b81672346049c8d08451233e10b487380d1233212ac8b8919d0f42137426b838b056e0254baa915088af5ddc1c5898a88a303448cc86c908e64682220c0d108ce46621e3c127298605f6bba84dc81a303448d19171085a439c8cf817d0f424674095919b088246841e3847120ad110606891a322e210b4873919f02fa1e848ce812b2336583c237905682fb05f4364828882fb46841e3817c851317d44ce960f16c9034621690e707f214948b8919f02ce1b0c0f685f920ae461c14491a1133a45f416193f3233a03443d385ef12f9034641187eb10364dcc23e80d08513461c0b39057085a439c2929171233e3d6c40d882326e61fac220919d01a3) (q (ReplayFast.packedGroup 6 0x1a9c3c0861d0ec21c7c5c689e3145105f60be809716ea2e241208c5a82fb06241964137849e15e433286a90f02401a04bc07d171e06245c5809715622dd45a283330c462e34aed8136812f2dd40c48b8b099a2e0c341809701ce576c5c68e0911e621948e5816e812f105c0c48b8b099a2e0c341807d171e1eac7aa8ccb10b618743118b8d0f8a29fc5c3873f042a1bec396407d968a2dd40c48b8b012e114c073950510c223b4431880b0b4a163c3e087b90eb254d43b98ab101be03144e68ec9044601f423c81f30d4e053c32e86610ac218940be817106a60dac48c87d7224d025e5ba8b89012e039ca56856d187a28a45c380ed8e1626da04bc40701da025ca09801907be08ae49c83d881db0624196812503122e2c5ba87b9077e109c43088ed04560f7c1ec870d01da197431b89b081db2d645a28b31077e08ac118832303122e2c5ba87b9084e218447680ed0d321a4c5c140ed87be0f6438687bd06460cb407c83cf047625dc8aa838d03a203b412f81ff1a4908c61ef83d90e1a1ef40c48b8b16ea1ee41df842710b6214419182d910220c544d2810106f61d245b88767170d08ae0c4830c840f1d5451940a5814a1fba0d9d3e3081506260c48b89036614cc5c641b383121b243e18b892e9a2d020c4c02b15622dd412b81b3171a2cc48e583e510c61fdc0c441b38056132c5c181b316ea2ac41068257283a1fd4430842483671b241d38a39184106264a184cb170505f60b888f10216472c0559151012a0834858417b8cca2d12034c7c7005601a2055c0ab0f8e00ac00c8069952a025403483af2f7902ae00c86b7015600ac08589c7152a11fc50b85c100d20cbc17b89dd093104ae4e38a9508fe285c2e08ee5065d02ae01580aa821705c4399410987be0f6c1328e5c81a30ea439640ab935e0062051c2471e7100d601180ab14cd00c62d49577080e348cae5829b02da1654084892d0f7e00c414e8d0b006a32ec12b842510c6216c42e8851106a028c03a9145083e351416c876681470a6c08481890a16106c1c080bb0146039420f97570156165448d974702b9028e3fb822b02160f8c16183008063114c0184035ad1a34ba018cc5d2cfa312a003c4bf08fe019446e85b10b5e001c4b2402fa2ca0be493e4005a5fa4c3422a926c8007000c01780a3000a00d44f44005805e03440518003209200dc0188e11096a12fc821960909fe412c82384a3000900c627e8036800700bc06884b5014600dc018803b20f613fc83a960920f212bc27e9073000641c409581ae814705c401b4005a09a410c0029046811f06d40dd8d24800b4114001c6d3000a000c29f84eb26ce121a01bc037014641b401890fa805f0344017817b024e24b4047817d09965b3439983432f66576caba9775055e1cec264910d1ca105f60bd8733024e292c0be86c9221905f6496898909b9023e093892d01a206cc047817d00d6057a0d9c17b2d9a00bc1a7417d82f61ccc093892d01a2023c0af8069036619645fb94c3037222640be41b382f6130cb668836834f06cc103417b897203461189033034e2684068960f09ba222c7ef817a8463049c81941d18c4a104a0d3d03313420344015960f135e05ee0bd81a708da45dc01c9104834f43f401c917482f700fc01d90ef08da43aa090cae70a4e2b92068d0e921f600e48b940cf8d221a343478c492d0d029641d885103a101de63b8b8907923612006c26f108e09bc00680cd01a240ac05281e1019e0be492f807708e61c9203bc5f3054a496c04f97a710da23a4434937309561b0c03b925d083a18f47cb40778be60a9492d937302f618f42e8848b0912048429e84b50daa1f5403b925082f717ccbe387590ed61dc425b870312ae4942090c5f3054a496c9b985f104d610bc361848b0912206429e84b50c02048438d9454824317c40d386ef06ba1d649288e010e6e01de1b981210016522c03b943a819f078413791f9014a0034068902b0956474c04e88472f4e21a49b9817b0d8619ec3b882a50cf247d431e8489096a2dba066c26f001a1b0c0f080a5007a033c65488eb2d3e19ec42689b1047a47e4549906b23ea129407384071dde1014a2e82c1019a32fc1a58231025209ca160c1a916b108f613780a5001a05c43928ca905f211e484640cf807a09bc00686c303c2029481580cf0be20be492f84ab1c9621c440087ed146e16a41b440cf84de40ac05281e123f212ac8e9809d152614940068847047a21c43f680cf0212280a137c6e5001907869e2800c814b003436193c3001a44540f0912b227217b4137913302f60a9489783ad014a191c28482c110d221b447493730916122417e888d0a7a12d489886e70e6e0dcc090800b0c36522a17ed12b227217b421791210daa206430082fd06a61ae44f542fda25644e42f6960b0e3651f472342c1a2564edc534802f21f24d941b041e182e232a44b8400d801a07841c5912a83c3003468481e1058240f444b8544858311dc0f0c00d1a120b0489a400d83c200341c58960801b0eec684800d06e2025c1da82fd211a11dc930400d9a120eec1dc82fd24a217b41af800c87770ed468482c1087e4f221dcd08916c50ed66848f432826225c4379431086e42241a98961007a00341d8d2cd08d24ba2006c2fd1ea60034928438ba86234221b7ccd500562b5a1b3c6630f56) (ReplayFast.packedGroup 6 0x7340f381f318ba053c16d8c41204a16dc14d81c5012e0614787850708fa10fc25841c58e921ef40768a3319120bb4ae58c568347000459b9381030a025c19d8186830b13b42988c88821b159c3b9810c82f7188c092817a82df0de404c410d8ace038c2b8832d021a1d2450193cc821b2b340638acd021a132c6498c6724162cd40408539156e025c1d383b31f863152086cacd24162cd4040892d18fe135c075852f021a321c3fa886118ce0bf404b83432f321acc4f340e381d22ef40718097241614e458a40e381d22ef42b39739045e2ed42418ab524162c544bf8081012a14bc5dc83432f2e1c2cba084ef074e282c0b8892501c626540d68bbf053a2ada074c57701d214d458a40e98aee159c87280e9014a025a074c7492e8e03a428096090a0503a63a480010f7a25fc27989250e120d6419640a583de00042b3871b0a66210c567816f16ee1cbc5de84ed2b1e068c64e8e7b018e5234af086190f3a08e462e8c3112da0c7c62080e9014a54ba0b7c1ef0e36210c0c885330ace509410f80010a662b3c03d810f0fea218438d8843032209740b681c5074e30c40078a23189605bc0c2421f80022b3c0648c3083df159cbba920b0cd6025c29681ef043e15c42b78bc2843f19ac63e857301cd07be0d581d50af631d403c8c7283ab2ee403c8bba8357325c03c8c8e830b00043358af502da3fd441f807b18d20e9c087827d0fe618a461c4163aab600ac31c800100320f7c33d815986f20eda072c409062a104a05ec6c30e6100c690b82d121a5003e1e883d7074e00040d5832900f606dc2008031001e14cc18e80bd1ada316ca53856710c6101c05f88cd1afa573c6bb40bd80020f5c05e8af7080e369c3a089f31d7902f60b683d104ba4f7400083d7074e316c2b380bd080e2c4c2b58b0d017f07740d140bd874e529c42d885110c61fdc62d856707ae00040b6807b0ec6043c05d9145080e0c8c072832d083e1a4416c82850ece5692007c07b000219ac0078b0f1b3e095c21288630fee0564087400f80f61004018850b017a19ac0b18c691ad6356431484072bd6368400781cd03aa365c2c581a2801f19ac5248a4d00022bd40f5800f05ae20ac3fb810f01923612007c741017e20a400782d4817f1fcc42a9141021d003e150827f05021d04380884b12021c9c374818505ba0fa442b885110a61fdc42c890b043e043c06480bf05fe003c1518765114a230c322857f09d2152a0c2c337030a3c820b1c16d04ba01ec200803127ba1ed4000825d080201ec335840702c632745678f8d18ba05bc010890710b6088c0748c8110a20fa462082d90b6d058e2038a17080201ec496862903de251c5768af116221c040b7874110be216c110882910a20cdc19c82d705aa0a0413f8a2305ba0fa43b381cd16121bc42c58162850b039411193f9063d07be12b889507ca0394111885f10c6216c69288290fee21440ee82d7021e0be40648d6f07d21d9c3a08dee80630d4c335825d0002210c14281ef006218a429682fb1b1e35cc42f886310b6225441487f710a2039416b810f1a4a0be40ee87671bb100c633580011bc6367c6b48d7b04ae109442f886310b6212c3fb88510062572c0898df905360394111874127f2107a142c5270a660a1418e8b05294e1d8c43180e5119a34940ee8ddd080e2fa2194c16d0cd6097400095e510860bdc19485270a660a144fc84071bd10ca60f780830192043c3fa886105f6367c12b842485f714b46c7825707c907be587852d160106ae0b6866b04ba33cc9ee8401080e19ac67981ef00f6064412e8001033e0bec0d58d0119a6333401089290e82088c07580e910b633ac657885127f216da17dc7ad0a66335c56f8d07295a57542b580e5073e33ea017ca8d005e0bec17f911c81471e54051431d84b6096457b4315a8ca0302186c69114cd0b4e1698340859307b409386c306524f420f1c1e305910b7e25382de81ff03fc31a42618792146a01ac013006902be0578260860309242d242fd84a61712014c02909e101460288eba806700cc3a141f9ae4607e2166c1dd14110b2618e8984858328bc409415f925a057a157c2c50cbd098e34b8262854b063c38a429d81761f6208fc11f12d109ce19f839c849f0b3412782cf059109be00083dc849f4144911424d93862b8a11ec23d0511091e0208adf01962b0211ec04101962b520bdd16700aa022204bc17b012d08c688d96fa82f731ec6368231193e05ec64d84531782541443187f724162cec11e8ad11f92287211ec17b2ab6326a04bcc6d0462327c0bd8c9b1946025c3358b3b04a631ec33196fb0d0616a464284cd15a108c60bd8c9b04622f042298ca30cd62cec63d8c6d00562b4412b8c35019253c443187f71f92043a118cc3518da00ac0f580df18f608c46518ad1018a05ec64d858f24162cec04a8fc91d92043c823877b0fde1b0c26588912096321425194ec846300ac5688c7b04ae53c443180c50af64fea116c9312b12088c4ed88c882f731b40bd8ca3295a15d463d4189862a0bd43a3856482f731b4a568c7b0b5615dc2b48bc1192a4d5c4214097993e328c6368bc1049a31ec2bd8663045901f603e809717122dd40bd817d964e52b20bdc17d00fa2e3c0c48b8b02f62dd404b8b8900fa2e3ca7b886111da217447b862f11ce06245c587ab2df6))) (q (ReplayFast.packedGroup 6 0x616129823082f72fcc0a88d2e82ef000449f807c82d3087450183ad043a05a4015864d097e06b45b7847f0f8219d20b4c02b075a08749f983c082b7049c10e93d102d208741d682c909ba01ac04a832b02b60994a3580272c9a03820b4c6c30439056e0dc8047037a000449680b10986261a0a9c0910f22285c0f441358cb21a52098c7c728cd048e9a882bb1465047e132812282331b5c65e81312141045e0bb85351549017e02f8a0281af01b4309405f823a035c0158a1b079e09a41bc82752786000433d87710ed6080c49d850900be2dba06bc64901ae0c8c18c8309022e3b4c1f0802b0d5e1a0437e80012986286c1d3865d194a4f0c08c807302b630ac5ff862712b6420c49790bb21c20b8441697a6823300ac3248ca501ae0c8c18c91d50f1e1e7435787970dfa0004a618a1b03be1e94a3d8fb6822f00ac33d91d508a611fa06bc02b0232035c33d82ad022e054c203899e82331e743578ed302320c8c18c8b9128f609ba08cc79714364402086c4650d921b0c2ca8c53279903b62cb86b481c7316c5de40e1862e2a0410940d58af208b205fc32d18d6035405f809681ab14e414c40bf91e20e9c06a84cd190631e405f88b90f8a576ca508a7f177e32841858c9281ab0a6429a8c98817f0a6412988650852529c3d78c990906328205dc6570e39029615295f2812714cc60840818102583c99c846d068e4c82040ca63261a11cc99c405580aa459a039c331169a01cc2978cf080eb4a8c50e407380e60cc45a6407380e614d467e407380ea576c0394075864e092403a8d0519aa020466383b30e0a33f40498f5510c621646568573057e1ab42538ce2810301d4682832719aa3d5443188590336029468185590101029603a8d05064e335429b83cd19fa01e49c68c8b19f1024e03c8cf881034e341418cf880eb0c9c0398cd50f7a01d467e80ed097633e41d382e680eb556c19640738a72340a012c289047a093200fc56701c60204039807511e2101c202832301f2097c000802b061200942b383d907be1c343de801f0312029404981352b05007e203800107be0f64386832301f2097c18480250ace004c00d80d513962a2400f8a1b13625ab4696401f8f7a159c70c831f003e1cb2052c00107be1ef4386832301f2097c0158309004a159c4fe8189012626e401680a51c3235d411d844317c5029601588392279024e191819705620f3c316972b1c3101d60718567010201d40528a0306460cb404981930d221efc229821d02560062052c0e30102101c03a8323065a0c2401283d902320f7a049c32d080e024c02683de8127082c08f801880eb038c040840701c609740b68081065a1efc191856700e6024c03a8ea713be04142db80a529b24d0c4fb85c10e8e0a4cba382cd010e0ac4a3487cd0f121b2415c821c814b4fdc4fd85c91e4d01d6071807514460cb40b6804d138901d607180810ace05b47fa856706460c240128075065a02ec052841e8177159ca6c8fd71ba217044e38d748127159c12e816d06460cb434887bf06120094af28a6b04f2536403a81d90126029431d841f07b6374433840a59426343c6ba4093a6863a9c0ab918e80e755bc2038073000205b4458828f13da061c4e24073aade1014a29840703ba024c039833b1c3101ce12f81dd064603e4692802b0e9213d49ab8453079e01cc0ce8ea51f21024e1918749065a1a4408087e68103024c071856701c20d54196808102f2029405d97b1060502ee02688b0814b02fc2ba80e1012e0294b68408181c602fc2ba80e106aa020439c8f8d1e3a210c08383028103038405f85750ace038c0498355065a31a43d78417159e0774496810d02d25ccc431885b0fee085437d817b18823d7c43380bb29b2020459b417b8f861d3434885650ea226020b4c0bf01c2024c2ba8c4b18d22b3c12b8168821b038405f85751896024c1aa832d18d22b3c12b810d02d3281c0b4817b121d04362ba8c4b159e04340bdc669186104363e186810f0631a43d782572e661cd442f885b1096214461880c929ca546c1b1835d0446089c1c483e718ae081c62e40e181260cb449a80e2817f038c05f95db012e19ac0bd40bf8126038c2b383552966328405f8b3d0a6a327205fcc9d017e323c4588529009a025a049c10d0126327400085351679024e086835501c6159c2ba802b00022cdc64c8e310126025c634825329e2218447686a70c3a278c1814093805632643d58001166e38c40ee871b0c46024c04b82fd10ba23dc0c295e11f1a1d8450380e11895043600080e32bb6025c086817b8a722cf2086c0e30ade576c04b8001021a14e459a410dabb6025c000807901d314e4b2c4093805618e404b825f000231ac0498179043219ec05d817a8127025c04983671889038e0718a1101d20004086856f0af607542978b14821b038c50880e900022f0c59e8571192e06ac53f8531012d03a60718a110ace03a45e1856f021a2eea074c0e31422159c2bd85710356325c0d1977501d1068e04b8ad318de1ed42989733167a218424088ed194203dc55186a6821b043458a853d0a5e0752086c53d03aa5dd4296809681d314bc59e40e381c603a4086856716ee068c19686c30e924f320d1c001166e09240158c9918d230c4a8280cb0cce270442f886310ba3204425880b111e20d418282d90346) (q (ReplayFast.packedGroup 6 0xde0158077006e013c6fb8033183600045d482491b3a1ebc9a7886310b2217c40180bf0792000c042852f1bc203dc07c8d3d1acd03e612481830362053c28284df09da5acc6f540f7809e00040158df5175101de01b8033009e0004b478127005619eca06807701ee31a45bd8a35010a049482540f78f724d3c43088ed0c3e3274397823080ef5a3c03b8c771b0a189c500403781f600cc07c80f7026e14d401b40f78002013cb47802b01ee2ed45fa866501ce273c39e88ca81ef03dca5640fb8066000429a817d170103e6019832701f230dc66c800116a20f2462d857719cd03e601983272b1223444328f55199e0c9c015941100e503de2ba80e6806f013c000802b16462ea4a818b7c806700ac01b8033080e03da019c40708020c8c07c8037009e000418188f106ee049c001812502ea017c0e588c70d3203ec1d3803704be0d4c02780010056045c02983cf020612fc22c8653132e23144d9819b2e86159c1ee97010e36178c5f0828b06f200cc71c41178622045c15882b5155e0f7208bc37702ea017c32989971a5a26cc692800726fe353a07cc8f1074e00dc027802b017e03e46349731190103e601580bf009e000407c802b017e316c469801f18e100de0938019009e05e4000803711ce01f4001802b080e14242b38535281a37146c282311b8100de0bc837700be07ac1a98003024e045c0e58125006e100408e83230232178c71c918d135a11d4161912302aa16b43fe829f05550466001825f0056514c32893431a4a08cc2db91b0822f04941bb805f0006049c06e805f024e1004a2983b707a600ac08b935128f60f3a08bc003024e0cd207ccc6f18c22cbc6348c631856007c12a929c81db00040158baf1bce14ac6fb40a784f60bfc21c85ad2dd5000e0538133000223c4093800307b21c340b88c5328f604041d39431009e03b407c8f2503364e34b588d3921060e34bd18f3881f3013c0008a2901f2045a076c125014e23c400081710266314ca3d8127000604041ec805f074e013ca18802b023228a4287811713f203b41c9838f210a24bc25786632106352427f82ca81db013c000847f01f623c400181710266314ca3d8101024a04a43ad80ed03fe083c2814119a71a03b627e84f91535029e478800102e204cc093800307b2017c027847f01f650c401583030336116c9c6894d02b2097c4cc8a2527e226ec4088b6b1919022e1c9894a8007049409988f107a605c4093805f2862013c00081290006022c70a893b046a1c24201840714a624bc0c380a68117000c092813311e20f4c1d3804f000200ac0768a290a1e045c4fc940d11e2017ca188171009e049c000802b210a4d44408808b046903e6000804f0a1e27e4015968f0c2a05142bd8231196503b6001813311e20f4c093943102e2013c38580f901da5d047b196b126a234e484140ed81f2000c09988f102e2314c093804f08fe50c4015823701da13e469c908310223c6a076d7b90c3212fca5c80ec81f3000c094812511e2049c02f9431009e05c40158119046e26cc27c861901f1046647881710266000c1e9812700be50c4027802b2e824d4407cd085281a14d40bb40038252013c23f81332862049400188f102e2049c02f83a701f6000401583031276056408c875b03ba0d54b8080f9041e0baa08cc40103d60e9c05f835300be50c411b89b30ace13fcb8080f906d60c8cb818b6b0b5a014c28b81192666488499c91b909ce28ea08cc4790c42438c83c811920c1056647883a7009e049c099817100020c0c49d870b0a1600ac05f8c5300be058c0c4851d09f205620c4c23708fe12fc28b94b90312165c1cc85a30cc60baa0b1c70b0a163d8cb5881598a260bac07c9700828b013c000802b0cc61c14659413391e2017c0b8812702b213da07cc0bf0cc638c462d8c6e81d303a404b40dd9b4a0226054943c809f0c8c093816301ba049c044826701f20064015955b14fe04cc4c9910d009e1d5c1f983cf26fe0fd469241338f8a4f9482c81452f2e16d2044c12704ce049400c805f2e721f1438d8089099a00040158171286213fc8098c532f2e40cc1a987a52ab613e404588110266075c1be86d3035e17bc17f86f5210a23ec4128a3a826706bc09982ff125e03da044c001011223c41bb976520250226093801904ce0224b9c81a2811303740158089079e556c2c181ab1326443402797608357133409385af03560cd40d18c532f2e1e920d5c125024e099caad83a7099a03740158089079e4de450d8073000205c4809835303461c6c3e297390e5a5e5caed8a7f09f21c2422e81d70356189c594852f185d06ae1be81af09c61b4c9918493094e4cca0d1c12702c50226133812700320224b9c81938326068a044c12704ce0064000808902e2404c1a9805f005601cc14d81ab0622133430d83090b5e13fc0d1871b14be314c51f895d00ca004444385dd2ab613e40e280a90c4e03da0e2c1d714b628f401981328113049c13381250032017c000802b00e60a6c0d584cd0c36037404481c51326237426a41c5824e133430d83348113017cb9c863904ee02220d6c05f003106ae03e8ccf04c230b20d1c1270002017c0d140dd824e03740008019202651ec02f816e834702641ef419d801a065e1f8945283270de427b413982720cf20c4cc9d0a6a149c59e8f71191d) (ReplayFast.packedGroup 6 0x9a07bc74505ed03b6065802b0f25032e04a804f08fe1a3c06540cd9a4a067426440cb82da03fc26480cd11623a9a04ac02b01290266486846d151d00ce015803300c101a691f9309252a06948d34065853e11cc486404fa37e1f7c01584cb02ca02548df80990cd6099450b8069009e019489289d901960b1c34480c500c1032e015892d0d8626fc023815f05a601ac342871106ea17fa032c02b012a099426590210a82185c122404f899601a42e48fbd224a132c015809504ca04c42e086c3064605948df8099107a019414a85c91f7a19ac0348e7313b2289c1678089009e3582032c5c900ca038409a409980560254335920b0825022e1b78cd9021e09649ae9528810f33942998ce0810b091c042853312e9021602080cb0a662afa03bcad9010630b2039c0c72aa5013e0c7803782e65ef2019cd610d12031c4ec4001866200dc00e818b152a509401b80150f86007454a818b004600044968b9502e2314c019810b07ae51ec3e48a9509fe34841ea93df1ee2017c23f8613110e13242e08499030e0fac69d40378f8600cc08583d507ae33ba019c4ff0216017c01983310f8605c401b807717be2ecc085805f006600041eb83310f8605c401b8077009a2f7c2b3804f00e604344499799099626d40e18121008224ba03bc001241604aa039c92b0002042c1eb833102e2013401b8567241604340e1812100820df2027c001006e043408583d5105e0c441eb94430cb500de08583d7008500ce0b8947a805f09744ac87e88007022c1208085006e03dc01980030f7a00bc62d856728ca1894aef81870a02097c4cf811d00ed00be01b87bd00020904039807d010a03dc0198003009e00ac69b8dc119c205fc42d8851005e159c70c97470c4a101439c874904be35bc10d8db9024a047468b95810ece357c16c8077001a0c7c2838393041100be1208085000201cc03e802b009e37040bf885b10a2218c42c8ce1006e03dc0018087080a04946b785952e8e1d246dc87672bfa0b6426f800d005e4da4283408784820214000807300fa00ac0278dc102fe218c40580331a6e00dc07b80e702a207d40c38db880e700dc019800301da01cc28485050132267c27b87bd0e1a0474094832308121db408b8a19010e590a04cc09901ee000c0278127000200f409294e90d4a0fdc0d481e1169501ce0768033006e049c204874b0032000401980ed1d32013cb478099010a00dc07b80030056267c27b810126d21ef452f81870d02187417296ad0b9a4634039827d017d03b601b80f70066000c0158595024a047470c8509080a0874491820928a604fc4cf4099810a00dc07b80330006000462d85670a022f9428487d1043a0474094899f09ee1ef40c380770c490216027800101da2dec019808502f600ac6ce8cd301ee361451a866701f2013c0768cd3005636746c28667010a28d400080331a5e03dc74c811d025204eca27916f220d0216015804f01da36740198d2f19a600dc07b8003048216540928d850cce026410e8923010a4da4753802f053e12ac883827d003d03e609290f081db000429a807d01da000429a8b4300562df433387b7006e03dc019800301f209042ca8125043a248c042936916f23a9c2b4802e81f3053c5a18b191d3215dc06591650f462a82076c0010a6a2d0c0158b7d0cce00cc5ab8099163215dc06589d1119220d41838b2e813300dc07b8003024e00ac1208595024a087449184051db22d3ca2993432d5a17043a386ed13260fb2042c0f70066061c27b40779c321ef43cf819b0412142201bc085006e00cc00083be806f021402780010056239c01b80770ace026462d82431b16361c5d58ae88133361404c8dc480ef00cc042804f000203b403b840b2bc213b451440ed8002021403e804f0a6a371203bc0370002013c04288e7005601dc04c82431b0656ec6c2409998b63704a06823080ef00dc000804f010a239c07b8003024e00ac6e481fd0cca03b403b408b80661b8201bc085009e00046738ce113ca43b42b3856b006e337a042c8f1010a03dc0198003009e000409283d901f2026404580888133013c23f91d5000200cc1ec802b0132264a07cc001010a013c01580730c4e3232045c47f097e24ca042c033133e064c04580fb0056013c042940d01ee00cc093870d064603e40818393210a1cac20581170df20f3a08bc2e91349040e08e8033129503ee08e803300020f641c7894a811704a408e803300020f6414985c3029a00cc14985bf000600ac0278085281a03dcbb2819300020f643868129024e022c1d289bb046e25ac6a7408b806600041ec811d011503e60278001005631a459b8c9d003e061405f4099823a00cc015894b231604fa042c085009e00042878033000204744a5819b07b102161d38c5b13f2159c2b48099074e316c2b480f70ace27e412d8003024e021450080ed8c3a0d9201bc033006d0216019804f0056021204cc033009e00ac333808581da37c401bc4ed2bc2102a019c0f7013200dc20190250066000c09380fb00320e9c1bc808501f20004027968f0e16079430a850f295a10940b088631016381a07dc127003203dc093816e81ef049c0d64099806e4094001812711e20de404c80f70e5203e64bb850881ef23c40938379013200dc49d804f000228a2042c56700065b7203bd6bd0d4d)))) (q (q (ReplayFast.packedGroup 6 0x1e4905866b075609946308d57074e017c1ed835306ee05cc112862901aa04c40bb95e701da5d4c25f834704862a0a06acc6100da047c0398d89044a01ec314920b1b161ea4380866b01ce0c0403c83ab1b06142c08080d502d603d206ac73f03a6106c26f84f92d66072c45988b51172216443e88290fea203410b82d705aa5074baf86071c864584150838708f501cebba8f710e1613ec4458a63044901b6036810101be01bc6c58d8500e6039c06a8cce80e7037c039816d020e043206fcebd1b0901ce03e85351b09014e04a805301be014c5ab86c90a5e34acbcb805316ae14e408d405380a601cc2658d2880e704ec029866b17b605fc69380730fde22bc2408d1880a705fc699813b1a5e014c5ed80d5196905fe9058d2f027602bc299811a82e316345aa405380a605b4036810d805e071a06fcd2f0a6a2d5a05fc69d012901be06f87331c2a017ca32858f015e1ccc1eb817f021a01f401a804100de01b2057c0af02e2060c0bf80bf00fa062401a80bf021a530c02084e082e302fc0c48171045502be086818900be1ef405740bfa41603c405f810d17e6060c49d852717dd060e364806c817f062402f818701e2060c0c58c670ada149c632893b1ee2187436484df017e29843c08b9c8317060c078810d0312063c0c585670eda064c49d85271b19064e30e86c90d162db46cc418f81e2060c0e9810d009a020c2b694bb018e06360628cce830703c4086804d0312017c1d38d9718d2074c04181830c3a3854a3285672976031466941839a5e1ef40e88cd30ace031413e93fb10560b5a078c06d021a01340c483a7084a218c3fb805f0d923854a3280f10ace06340c193fa831b04343ac8e0b177a020c020810e8317017c3de862483131ccc36487bd02de24443bb858f00d905fe04a802b8a6a00ac0cf810d02fe01bc0c1c04102c2036a0bfc6c90d8638542c7946481e305bca56856701e101ce125807282bb017c49341478cba176208fc66b023d020604090e282870d140a3410582da2712028c04b00a101fe03f810080a70254007c66b04ba003c102847f0d1e050c1e8840708020c8c082820f12b20634365815d0992014c109837f12b905762c589fe828719ac23f85d3020e003c102825d1c89041e08383d7021a102a095c6cb0705003e007816d0cd6050c01587bf08fe1a3c1ab816f025614220a1c16d04ba102c0ed80350431040e23c85e281db18e499a404d82862aa4026817e801b07b400640ad9282391a050c18301ce33940628118809b095c0814035902e0254191869104f23a6c100821104161b2c02680ed031227ec4ac8a81138a100423f803501424d4415b86550e4202b4661403582f200d40ae418981da09e474d823f284903b604a804d0d96205c1918e9b07ba03b404a83230d2227ec1c9839702f200d44d240cb8152294486f40038006032a07bc00301ed06160018cb680ef000c03b4085800602120a9c00302a50436001810c8257000c09541838006091a0bfc00304d900960018024811b000c04640db8006036a0bec00309a105ee0018a2682f3000c20f41778006134a0bac00309810246001809082df000c501416580060f1207cc0f9089d058e001819882c3000c4af415f800627220adc0030b9d0566001820c82ab03e44c3415181f21d3a0a6c0f913e9051607c89d68287000c2eb411581f2045209fc0f912c504ee0018ae0805b03e4016413780062b0a09ac003159504ce0018ac6825f000c56e412d80062aaa094c00315ad049e0018ade824b03e42ed412180062c1208ec00315f904660018afe822f000c567410b80062b6a081c003157d04060018af281ff000c56c40fb80062bea07cc00312590126a61804927563d0c399404980922e5c0e7800310de3d0ca18879318a20cb401382c7224903de22f8a6d09b5037e3648094805700ac06f80cd009a114c191820b0402101c1ed83df150203b6082847e819b00ac00c802f01bd02be2c78624812b000c196406d80061372017c0610056285c017809502da1b0c02e86c900da22dc0ad94e9000e4492036c09502da00ac4968011173100be8df809504ba05b4017955d13a50186013804f237e021a017c04f237e025412e82f3004f1b243998a23005e1b240138095009e02bc066809700da28ac01589d300c22a2c062817314d60974344406d812a009c36480af0056285c511892d009250c48448b9900d902be017809518a221bc05740cd804e013c2998d50815f02540c7802f1a1a033413980ed009e1e743d880af28a604ba066c02f012a34343c68c51019a03b636486c3005e02543d88a23013103361f593a507d6050a065c2f5083d01b63c980610d1203144ec402f80d622dc0158d0f005600bc0358311142e3ada017c6c3039e1b240324027944600bc04a804f0d8600ac8df8027037201b4364805d06c20034b0f94e901ce257c062853315fd01b604a8027037246fc02e87df2249009e036804f237e0254361802b004e3f943c8874501ee2a0402e800d0092210c0ca86c9064901b6036804f08fe1a3c04a802b125a069c4fa80cc80db00ac42480950d86032c00980491a125634535806d0d96184a065c02b2b5100be04a816d04ba032c0178a6b025900be06580950d8603b468485ad009e11fc8df825d098e03e407b8745005e0c9442140f982da) (q (ReplayFast.packedGroup 6 0x1422019c00508fe1a3c2e984c8804300d4017800300961b0c01080471c7201248c68923000a11fc34794c3033e024436486cb011211b42398033098e287c01b81e70aae154406b938d1692248449e8069034a443a01bd4c3006a00bc001804b0d860084002847f098e287c491868f00223bc4048859703d2030420183fb08960f6a010d4c3000a11fc2618a1f005e000c00886cb032e098c6a18178800b530c0178ef10f8e132ca33800526f212542c28d3a800b1b24010802f0006012c3618035011211b4a6184cb0d9200bc0018037143e05f41918317008e008401a86c3009638e418480350d860224024918d099611cc03280331f7a4f042e480f904e2001438f910f058a025a01bc035004200bc001804b0d861b24044832309961f1c008823908da11cc019861b12ca02ec2104033806a1b0c4f84021864600bc01484cb074e01ec019803719b603fc0758895004202840378ce6806f00bc36494c3037e000c02580491de2024401b8313143e0fc42078a7103d100de01a86c300c900ce01783a729861f1ca3385670d9200a40738301099606dc001804b002200d44ec854112ca14842a7842510c6202c9fd81f703a603ea001c6c9008a009c06c8003006602cc8924033a742530c001803708fe036401f805728a601148df806b1de204fc01a82730066449202bd3a100ce01ac0bc4045806e11fc9d08067007e01aca618a1f032e05e201bc32329864e840358091061a099424093a100ce530c712815280074e84033806b1de20244a6189c70b820c8c1868003006e11fc1328e24806f0c8c06c803723c500fe347832e806f271c2e093a100d6530c778813f01b2012401a84970932132c4ee803f237e00dc05580451456093c39181650126149c0638120808b530c01f91bf006a025c0bd80ac807f06f41a8402fa986003c0174035806a033201ec7c307a6068201dd035094e41c201cc439006a0062016c5330231003683b82ff2091002e02f8265044a5cba004c61b00e20c7a003c16700ba01fc00c8007257200248958045001a47c495f814b01b200f495b803f001648b40318b69055d002e0a585ad24ae0c8c01e830908aa4b0a004c00700ba006403f816f258200348f885e9268200242d69257005a0c8a004c0070032017403f816f26824b0495c8641001a47c42f4922d07461e9c16f81371d06206c125882726e60c8c6ff830901de329a003c00700ba006403f800924ae0c8c0b792c12f2a44ac8f8800d0bd20c244848353005a002c039832680175e540b480572256031c95b800b021614344bc92ba805b190c04e830905c64dc446f80bf276900267c3800780ba006403f816f258200348f885e9257e4a040369795225600ec0168047007a0d6c9de881b1046209c3f5803924ae29947a0922d07460c24302947701de002495b8007257a05a49cd4039a3e25e54895816f25824a040168047007a0d6c9de881b26e25e54895816f25822da4797402daf2a44ac940816f258200348f885e9257e023440d8823103e4dc447081c1005a0e8c5328c0924ae3c1c052402d81361fac4139795225609ac04f803d005a495c321803901a900b6bca912b007629947a080b7245a0c24a3b80ef00b64adc01684bf2cc6290c07b409f90825e54895826b013e0c247a092570c864b0c9aa80d4813f00ec484925714ca514c05b922d07c251dc09c805b022a4aea046d28102de4b048f88f6f277a0e8c1ad806b181200f40dc80a501620c5c0aa406d80ba4a0400c807f001a47c42f492b900da44ac3669257011a034c01f809e811b0174895881b011a3a6a069c28d06b6027e0a5803c811b017400c807f001a00bc9b88111120501b602e801900fe05bc96092b90c8210cc940800d23e217a495f826b1f1e00ec9a0809f011a495c06f881b1046207c9b987eb11c237fc03680d31d224eec33780eb0e7e092c08986a10d3e329c3f782150c061b6440c40dfa3e23dbc2d683a2811b017403f91f102de4b042f4808d03824ef2046c81b103e4dc4470808c81ab4af402b92b70862180c40c86d52585026e30180d9256d003604d828f0019026e17886cd0aa501fe024801880e700bc04a405da86200de03980192c1e1ccc0a4805d09fe052c1a394c309fa00dc91482f71086254c257891280e70064654960f02921cccae182c1012d00e6257803880db129c2ad403983e200e46f9405f806e19ac9059058806f099401b809b0391014e0818088806f06f40278094805302fc6c3806d006e01f409884cb0ace35fc01484811b0500a60148d81089204040758c61010601b401b807d0cd6039c180941d0fde224425e878703a6151c2888228806f00a42978d8080530254014807d020200dc38b806d0f8e014c7928447099635fc1b6861b1a3a03ac1e98fb304a21fbc44895190281014e0368101006e1c5c0cd8c610052362402984cb1afd014e314807d2396020c07582510fe620a416a829b1d6900a601b871700da099417780f3012a1f1c26585651a3a00a43cd403780da01e402f80370fe2201c0398d8300a6040201bc06d006e039c039c935012900de01b810100fe0634087810080bf00dc03e810100de14e46c4405381ce0eac0e9975f199d00de03680791b0619ac13281912416039c6c5830100e6362402f8a6b006e053c698805280bf01b408f80731b12) (ReplayFast.packedGroup 6 0x186c0654011800e000400683d7012e000c2968533002231dc639805f044900460068007001e000c00083d70d920e9c00280350d86014c00884cb0032015423c80228023003400080350d92000c0b9800707ae025c296800f08fe002c112837d082204d2006c6c90002001c00987c3001a005c265813d006a224c1be93e502f5003600080070026005c36484cb027a00d4449837d000e004c36480010d86005c01a800d027a0ddc6298011007a0c44265817511265e640208099025a14bc08540178002001c00983d3027a0034002847f056e004436480132f320c0a009d4c3001a001c00083770d9200d4361801306425b4c00885ad16d5004e365800d0d92001401a86c300264f940eb80cb004e0df2009c4cb0c360034003800100220a440744011800e00041bb86c9000a00d436180dd002e421449784f909fe02a425380311fe22d7405a8d5c801b00340088fc100220034364979921d90046008800d00fa132c009800700520e9c07f8cdb00560ffa009c00d063601f2008c385001b056403e800700020ddc36194c3007216b4008800d05220d22006c6c909965e64449800d0a5e31ca006c001000e0ddc364800d035d004600086c3000e0ddca6180390b5a1b2400897991451004614895b480030004364800707be29cc1ec400d8d9200d43618439014e16b484240098d92001401a86c30d3a437c867800d2775000600886c9000a00d43618003003a000400480dd0112004c1384009800e000c000810507b6007c00e80110d92001401a86c300420024a638023004a00bc00d84a7010100be00280350d921b0ca6380278e3e0282012d6eb209a0e3438f903b0235008e01a86c9000a1b0ca638007074e025c00c871f209900860018001020a007c00e86c9006a1b0c23c808500a90006001801d004200d400083570d861b24a3d80e480431b2400280350d86014a00fc01d0006001c3648005006a1b0c3e3946700be04240008052803b000c00386c9003a1f1c265805f28ce002c08480010669007623f86b70006001c0088005001e008469094430992007400f82f7153a13e435b86c301c9007e003800f0d961b241d380050d86000462981230eee158c00f401d800a1adc00180211a42132400386cb00221b241d386c30bfe008c1ea872d01a21c1c00e834d0a12159c48e8e1a8047001c00786b70d960f6c17b8a9d16fe1c5c36f812502a21b1c2064021800e003c35b86cb0006004436486c3037606d401085ff00460f6c17b8335153a2dfc38b84c7134e1b7c0ab81248047004436186c90bfe001c00780050ba61cb40478dfd01790086003800f0d6e000c00886c9074e001436184ff09fa053454e84c905ee060462997470aba007e2d1830e803700c499740118d6e001c5ef936927560a4c9b080110b7e1b242848505066a118423184cb098e14544bb829680271c7c04b4009806a1b0c01d9078800b001c009801b07ae002436487c3099600140f2872c8037004c0048005099612fc00d83d9001e24ac00f83270d3a30ac014812919a6056c2bb80af0106022a00fc327204e007c29388a919b9007e09780f11a01006e1ea8932802700242658005064200242658005010e0014004800f064e1b24265801b074e000c01a86c30026007ca5580db19fe18a402a401f8252335c0ad80830c52412200dc0090d9212fc0018334802f00d43618aa68027007cb814009864611fc001800726f200d43488013092e12542e485c10caa057400483a1066a111400b8d3a80271a4423f87c70006001c0109379000a004c00d802314ce1b2430d8d43066a27bc9f188870b7e3934527807922aa0af41538b46804300840034019803e00640af80c701c50086191869126f200847bc865502561e34013831f01fa125411c86c9004a00bc1ed83910cb500be9bc83230d2200847bc8655063e03f424a812b0f1a009c36181870085009e89f83de804b00d40b88f390816050c0514021819e4de4191802107be0f643e180248043033c3618021142a1554a0280e48043009c1ed832326f200bc3848d430e0e008400e8d5b0cb500be01383db0f86033c4f78a410365009e1919379072a0e3415980210256126c32d4021a80a09740704005800e0014010402583f228cc6cd8749081500863618021006a00943648b6a804b008401a86c328624eac1bb976505264d842e08013092e12fc77e4021805e009c9bc94531d4e1d54265961f0d961b24532812b000e00cc3858a5f004a0f641bb80030d8606bc17f90850042451a012c003001e0f5c0b18025066a09f45ef81ae806700cc00780a10a6606140b04033ad260f72017c003050d009e001961f006a0e6a010c6c9003e000c01a86c316d64de4b0f84cb003203241be40198266316c08b40078032000e01a86c300f63bc40178003009600140108027000e53a40b38c4d0abe12b41d84027800a013c8df80270066334c2998cd6806700bc0028027237e008401985330f76013c026807b064e049c2bb8074806700148df804f004e33fc1e58c3080430184002d4c301223bc40178003008e012c0028021006600dc01480e7074e01ec599803e806f31344958f66806700bc0018011006600dc3e186c901a100de0108029005e039c00283a700f600fc01b8c5a807f00a46e1811d0f6a3b2404340378ace00bc001804b008e))) (q (ReplayFast.packedGroup 3 0xbfc14681fb1042207c2dd864111d2238466282a900110056003800d002600a400780e706020e9c00083d7184610a442f882900060de4a218d2100220f441bb86c9000a00d4361829b056e186c2d6847f01721f1ca33822504ca05140f1801500b21b8c04c805100ee0b52009c007000200341e88005002e0adc00987c708fd005e003800106f20dac0018011001a067c1bb86c9000a00d4361892f210a129c0618ff11aba2a7c00d4013806a000c00286c300221b24003800106ee037400683792886348400783d1056e186c52285ad08fe02e411282651a7605143cf80510006001436186c9000e000400683d1056e) (q (ReplayFast.packedGroup 2 0x34003800f000600441e883d706ee1b24002803508fe0adc49780170032039a004c0350022000c364800700020ddc00a892f001a004c00780e707ae002400cc019018a021a00cc02d02390026003800106ee1b2400186c3002200548428147006a24bc006801306f240cc1a980050d3a132c00581af03ae) (ReplayFast.packedGroup 1 0x4a80350d86001c364800106ee00341eb83d10022000c1bc94430d96002400284cb28ce0894132800b0eda136451f892f210a0bfc0d740058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38693 : (runProg 6 (evenMask 217) (s38693,get4 s38693 0) p38693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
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
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h84 h86 h88 h94 h96 h100 h102 h104 h106 h108 h122
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38693 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3420,(R Z6627 u122 122),(R u1 Z3 1)⟩,⟨(R u94 Z705 94),(R Z4378 u96 96),Z7248,(R u94 Z705 94)⟩,⟨(R u94 Z1532 94),(R Z5161 u102 102),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2594,Z5915,Z2594,Z2594⟩⟩,⟨⟨(R u36 Z159 36),Z3663,Z6773,(R u36 Z159 36)⟩,⟨Z877,Z4642,Z7568,Z877⟩,⟨Z1880,(R Z5288 u84 84),Z1880,Z1880⟩,⟨Z2806,Z6087,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z343 79),Z3860,Z6911,(R u79 Z343 79)⟩,⟨(R (R Z1097 u24 24) u30 30),Z4890,Z7757,(R (R Z1097 u24 24) u30 30)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),(R Z5414 u86 86),(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨(R u63 Z3025 63),Z6212,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4126 u86 86),Z7065,(R u15 Z517 15)⟩,⟨Z1341,(R Z5011 u96 96),Z1341,Z1341⟩,⟨(R Z2371 u42 42),(R (R Z5719 u96 96) u102 102),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3238 63),Z6435,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3493,(R Z6700 u122 122),(R u65 Z27 65)⟩,⟨(R u15 Z731 15),Z4456,Z7290,(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5190,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u36 Z2659 36),Z5990,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨(R u1 Z206 1),Z3703,Z6812,(R u1 Z206 1)⟩,⟨Z925,Z4714,(R Z7604 u122 122),Z925⟩,⟨Z1931,(R Z5311 u84 84),Z1931,Z1931⟩,⟨Z2870,Z6110,Z2870,Z2870⟩⟩,⟨⟨(R u104 Z392 104),Z3885,Z6959,(R u104 Z392 104)⟩,⟨(R u88 Z1218 88),Z4917,(R Z7796 u122 122),(R u88 Z1218 88)⟩,⟨(R Z2238 u108 108),Z5519,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3086,Z6244,Z3086,Z3086⟩⟩,⟨⟨Z567,Z4188,Z7115,Z567⟩,⟨Z1390,Z5047,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5749 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),Z6480,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,Z6722,(R u1 Z44 1)⟩,⟨(R u79 Z752 79),(R Z4530 u96 96),Z7367,(R u79 Z752 79)⟩,⟨(R Z1737 u42 42),(R Z5218 u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2706 49),Z6023,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z255,Z3747,Z6848,Z255⟩,⟨Z972,Z4766,Z7650,Z972⟩,⟨(R u104 Z2006 104),(R (R Z5341 u86 86) u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u88 Z2900 88),Z6140,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z441 65),Z4028,Z6997,(R u65 Z441 65)⟩,⟨Z1264,(R Z4939 u86 86),Z1264,Z1264⟩,⟨Z2312,Z5573,Z2312,Z2312⟩,⟨(R u63 Z3128 63),Z6282,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z612,(R Z4263 u86 86),Z7175,Z612⟩,⟨Z1407,(R Z5071 u84 84),Z1407,Z1407⟩,⟨(R u113 Z2526 113),(R Z5811 u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3293 127),Z6556,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3617,Z6746,(R u1 Z100 1)⟩,⟨(R u79 Z788 79),(R Z4597 u102 102),Z7431,(R u79 Z788 79)⟩,⟨(R Z1814 u100 100),(R (R (R Z5259 u84 84) u96 96) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2766,Z6043,Z2766,Z2766⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3813,(R Z6882 u122 122),(R (R Z298 u86 86) u102 102)⟩,⟨Z1044,(R Z4815 u96 96),(R Z7677 u122 122),Z1044⟩,⟨Z2096,(R (R Z5386 u86 86) u102 102),Z2096,Z2096⟩,⟨(R u113 Z2953 113),Z6176,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u106 Z489 106),Z4074,(R Z7026 u122 122),(R u106 Z489 106)⟩,⟨Z1302,Z4977,Z1302,Z1302⟩,⟨Z2344,(R Z5623 u102 102),Z2344,Z2344⟩,⟨(R Z3199 u30 30),Z6335,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z657 79),Z4318,Z7215,(R u79 Z657 79)⟩,⟨Z1447,Z5111,Z1447,Z1447⟩,⟨(R u49 Z2543 49),Z5857,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,Z6590,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3455,Z6663,(R u1 Z8 1)⟩,⟨(R u94 Z709 94),Z4406,Z7255,(R u94 Z709 94)⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),Z5170,(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨(R u49 Z2610 49),Z5957,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z172,Z3670,(R Z6778 u122 122),Z172⟩,⟨Z887,Z4680,(R Z7577 u122 122),Z887⟩,⟨Z1894,(R Z5299 u84 84),Z1894,Z1894⟩,⟨(R u63 Z2826 63),Z6092,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z353,Z3868,(R Z6916 u122 122),Z353⟩,⟨Z1129,Z4894,Z7766,Z1129⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),Z5418,(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨(R u127 Z3049 127),Z6222,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4146 u96 96),(R Z7081 u122 122),(R u15 Z531 15)⟩,⟨Z1364,(R Z5025 u102 102),Z1364,Z1364⟩,⟨(R u106 Z2380 106),(R (R Z5723 u96 96) u102 102),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3247 63),Z6444,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3510,(R Z6707 u122 122),(R u65 Z31 65)⟩,⟨(R u15 Z739 15),Z4482,Z7322,(R u15 Z739 15)⟩,⟨(R Z1629 u30 30),(R (R Z5196 u84 84) u86 86),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u36 Z2667 36),Z5995,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z225 65),Z3724,(R Z6817 u122 122),(R u65 Z225 65)⟩,⟨Z936,Z4732,(R Z7611 u122 122),Z936⟩,⟨Z1941,(R Z5315 u86 86),Z1941,Z1941⟩,⟨(R (R Z2883 u24 24) u40 40),Z6119,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3978,(R Z6970 u122 122),(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z4921 u84 84) u86 86),Z7812,(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u44 Z2248 44),(R Z5534 u96 96),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3106,Z6255,Z3106,Z3106⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4212 u84 84) u96 96),(R Z7136 u122 122),(R u44 Z580 44)⟩,⟨Z1395,Z5051,Z1395,Z1395⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5790 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),Z6487,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,Z6728,(R u65 Z64 65)⟩,⟨(R u15 Z759 15),(R Z4537 u96 96),Z7385,(R u15 Z759 15)⟩,⟨(R u36 Z1770 36),(R Z5229 u84 84),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2727 113),(R Z6027 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z263,Z3759,(R Z6855 u122 122),Z263⟩,⟨Z979,(R (R Z4775 u84 84) u102 102),Z7656,Z979⟩,⟨Z2029,(R Z5350 u86 86),Z2029,Z2029⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6156,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z450 65),Z4036,Z7001,(R u65 Z450 65)⟩,⟨Z1282,(R Z4947 u86 86),Z1282,Z1282⟩,⟨Z2319,Z5581,Z2319,Z2319⟩,⟨(R u127 Z3153 127),Z6288,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4272 u86 86) u96 96),Z7184,(R Z616 u108 108)⟩,⟨Z1411,(R (R Z5077 u86 86) u96 96),Z1411,Z1411⟩,⟨(R u113 Z2530 113),(R Z5815 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3316 u96 96),Z6562,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,Z6751,(R u65 Z116 65)⟩,⟨(R Z810 u96 96),(R Z4608 u102 102),Z7445,(R Z810 u96 96)⟩,⟨(R u36 Z1821 36),(R (R Z5264 u84 84) u96 96),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2773,Z6055,Z2773,Z2773⟩⟩,⟨⟨(R u15 Z308 15),Z3823,Z6891,(R u15 Z308 15)⟩,⟨Z1063,Z4824,Z7685,Z1063⟩,⟨(R Z2107 u42 42),(R Z5392 u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2966,Z6187,Z2966,Z2966⟩⟩,⟨⟨Z496,(R Z4088 u102 102),(R Z7035 u122 122),Z496⟩,⟨(R Z1311 u30 30),Z4985,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2350,Z5648,Z2350,Z2350⟩,⟨Z3211,Z6344,Z3211,Z3211⟩⟩,⟨⟨Z669,(R Z4334 u102 102),Z7221,Z669⟩,⟨(R Z1471 u30 30),Z5125,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2547 49),Z5862,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3376,Z6596,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,(R Z6671 u122 122),(R u65 Z19 65)⟩,⟨(R u94 Z714 94),Z4422,(R Z7264 u122 122),(R u94 Z714 94)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5181,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2624 113),Z5962,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3680,Z6784,(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z911 u84 84) u86 86),Z4693,Z7593,(R (R Z911 u84 84) u86 86)⟩,⟨Z1912,(R Z5303 u84 84),Z1912,Z1912⟩,⟨(R u127 Z2841 127),(R Z6098 u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3877,Z6923,(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 Z1156 88),Z4900,Z7773,(R u88 Z1156 88)⟩,⟨(R u44 Z2193 44),Z5450,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3057 127),Z6227,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4156 u102 102),Z7099,(R u79 Z545 79)⟩,⟨Z1371,Z5030,Z1371,Z1371⟩,⟨(R u106 Z2387 106),(R Z5740 u96 96),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3251 127),Z6454,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,(R Z6712 u122 122),(R u1 Z36 1)⟩,⟨(R u79 Z744 79),Z4500,Z7339,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5204 u84 84) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2694 u100 100),Z6006,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3735,Z6826,(R u65 Z233 65)⟩,⟨Z960,(R Z4742 u102 102),(R Z7629 u122 122),Z960⟩,⟨(R Z1947 u40 40),(R Z5327 u86 86),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u104 Z2888 104),Z6130,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u1 Z414 1),Z3992,Z6976,(R u1 Z414 1)⟩,⟨Z1236,(R (R Z4928 u84 84) u102 102),(R Z7817 u122 122),Z1236⟩,⟨(R u44 Z2252 44),(R Z5540 u96 96),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6262,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z586,(R Z4234 u84 84),Z7150,Z586⟩,⟨Z1399,(R (R Z5057 u84 84) u86 86),Z1399,Z1399⟩,⟨(R u104 Z2495 104),(R Z5803 u102 102),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3269 63),Z6536,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,Z6732,(R u65 Z68 65)⟩,⟨(R u15 Z763 15),(R Z4542 u96 96),Z7411,(R u15 Z763 15)⟩,⟨Z1782,(R (R Z5236 u84 84) u96 96),Z1782,Z1782⟩,⟨(R u113 Z2738 113),Z6032,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z270,Z3764,Z6861,Z270⟩,⟨Z986,(R Z4782 u84 84),Z7661,Z986⟩,⟨(R u104 Z2076 104),(R (R Z5367 u86 86) u96 96),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u49 Z2917 49),Z6163,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z471,Z4046,(R Z7008 u122 122),Z471⟩,⟨Z1287,(R Z4951 u86 86),Z1287,Z1287⟩,⟨Z2328,Z5586,Z2328,Z2328⟩,⟨(R u127 Z3164 127),Z6298,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4294 u86 86),Z7189,(R u15 Z621 15)⟩,⟨Z1423,(R Z5083 u86 86),Z1423,Z1423⟩,⟨(R u113 Z2534 113),Z5826,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3323,(R Z6567 u122 122),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,Z6756,(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4616 u102 102),Z7458,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1828 36),(R (R Z5277 u84 84) u102 102),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2781,Z6067,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z318 15),Z3831,Z6899,(R u15 Z318 15)⟩,⟨(R Z1071 u86 86),Z4845,Z7738,(R Z1071 u86 86)⟩,⟨(R u106 Z2113 106),(R Z5405 u86 86),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2987,Z6198,Z2987,Z2987⟩⟩,⟨⟨(R u106 Z500 106),Z4104,Z7041,(R u106 Z500 106)⟩,⟨(R u94 Z1319 94),(R Z4993 u102 102),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2357,Z5683,Z2357,Z2357⟩,⟨(R u94 Z3218 94),Z6410,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z689,Z4350,Z7228,Z689⟩,⟨(R u94 Z1481 94),(R Z5143 u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2551 49),Z5867,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3393,Z6608,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,Z6692,(R u65 Z23 65)⟩,⟨Z719,Z4438,Z7281,Z719⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5186,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),Z5968,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z194,Z3688,Z6791,Z194⟩,⟨(R Z915 u86 86),Z4704,Z7597,(R Z915 u86 86)⟩,⟨(R Z1922 u102 102),(R Z5307 u84 84),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2852 127),Z6104,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u88 Z385 88),Z3881,Z6937,(R u88 Z385 88)⟩,⟨(R u88 Z1162 88),(R Z4910 u96 96),Z7785,(R u88 Z1162 88)⟩,⟨Z2231,Z5504,Z2231,Z2231⟩,⟨Z3068,(R Z6232 u122 122),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z556 79),Z4176,Z7108,(R u79 Z556 79)⟩,⟨Z1381,Z5042,Z1381,Z1381⟩,⟨Z2401,(R Z5744 u96 96),Z2401,Z2401⟩,⟨(R u127 Z3255 127),Z6463,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3534,Z6716,(R u1 Z40 1)⟩,⟨(R u79 Z748 79),(R (R Z4518 u96 96) u102 102),Z7353,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5208 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6018,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨Z244,Z3741,Z6840,Z244⟩,⟨(R Z965 u84 84),Z4754,Z7644,(R Z965 u84 84)⟩,⟨Z1993,(R Z5334 u86 86),Z1993,Z1993⟩,⟨Z2896,Z6135,Z2896,Z2896⟩⟩,⟨⟨(R u1 Z426 1),(R Z4014 u102 102),(R Z6981 u122 122),(R u1 Z426 1)⟩,⟨Z1248,(R Z4934 u84 84),(R Z7852 u122 122),Z1248⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z5557 u102 102),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3124,Z6272,Z3124,Z3124⟩⟩,⟨⟨Z602,(R Z4254 u86 86),Z7170,Z602⟩,⟨Z1403,(R Z5067 u84 84),Z1403,Z1403⟩,⟨(R u49 Z2515 49),(R Z5807 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3273 63),Z6546,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z87,Z3613,Z6739,Z87⟩,⟨(R u15 Z767 15),(R Z4550 u96 96),Z7425,(R u15 Z767 15)⟩,⟨Z1808,(R Z5244 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2745 113),Z6038,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3773,Z6878,(R Z294 u86 86)⟩,⟨Z1023,(R (R Z4790 u86 86) u102 102),(R Z7666 u122 122),Z1023⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5372 u86 86) u96 96),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u49 Z2927 49),Z6170,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z484 u42 42),Z4062,Z7014,(R Z484 u42 42)⟩,⟨Z1292,(R Z4970 u102 102),Z1292,Z1292⟩,⟨Z2339,(R Z5604 u96 96),Z2339,Z2339⟩,⟨Z3177,Z6311,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),(R Z4306 u86 86),Z7196,(R u79 Z646 79)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5087 u86 86),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u113 Z2538 113),Z5853,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,Z6579,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,Z3649,Z6762,Z139⟩,⟨(R u113 (R u65 Z857 65) 113),Z4630,Z7466,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R (R Z5282 u84 84) u102 102),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6072,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3848,Z6905,(R u79 Z334 79)⟩,⟨Z1082,(R Z4870 u102 102),Z7744,Z1082⟩,⟨(R u106 Z2167 106),(R Z5409 u86 86),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z2991 u42 42),Z6203,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u106 Z504 106),Z4114,Z7051,(R u106 Z504 106)⟩,⟨(R u94 Z1326 94),(R Z5007 u96 96),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2364,Z5702,Z2364,Z2364⟩,⟨(R u63 Z3232 63),Z6416,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4358,Z7234,(R Z696 u30 30)⟩,⟨Z1491,(R Z5147 u96 96),Z1491,Z1491⟩,⟨(R u113 Z2573 113),Z5871,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3399,Z6619,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3434,(R Z6628 u122 122),(R u1 Z4 1)⟩,⟨Z706,(R Z4380 u96 96),Z7249,Z706⟩,⟨(R u94 Z1533 94),(R Z5162 u102 102),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 Z2597 49),(R Z5951 u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u36 Z160 36),Z3665,Z6775,(R u36 Z160 36)⟩,⟨Z878,Z4644,Z7569,Z878⟩,⟨Z1885,(R Z5289 u84 84),Z1885,Z1885⟩,⟨(R u63 Z2814 63),Z6088,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3861,Z6913,(R u79 Z344 79)⟩,⟨(R (R Z1098 u24 24) u30 30),Z4891,(R Z7758 u122 122),(R (R Z1098 u24 24) u30 30)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),(R Z5415 u86 86),(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨(R u63 Z3035 63),Z6218,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4130,(R Z7067 u122 122),(R u15 Z518 15)⟩,⟨Z1343,(R Z5021 u102 102),Z1343,Z1343⟩,⟨(R u106 Z2375 106),(R (R Z5720 u96 96) u102 102),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3241 63),Z6436,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,Z6703,(R u65 Z28 65)⟩,⟨(R u15 Z732 15),Z4464,(R Z7291 u122 122),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5193 u84 84) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u36 Z2664 36),Z5991,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u1 Z211 1),Z3704,Z6814,(R u1 Z211 1)⟩,⟨Z926,Z4716,Z7606,Z926⟩,⟨Z1932,(R Z5312 u84 84),Z1932,Z1932⟩,⟨(R Z2880 u40 40),Z6111,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u88 Z393 88),Z3886,Z6961,(R u88 Z393 88)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z4918,Z7805,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2240 u108 108),Z5528,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3087 44),Z6246,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4190 u84 84) u86 86),Z7116,(R u44 Z569 44)⟩,⟨Z1392,Z5048,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5750 u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3261 127),Z6482,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3560,Z6723,(R u1 Z45 1)⟩,⟨(R u79 Z753 79),(R Z4532 u96 96),Z7368,(R u79 Z753 79)⟩,⟨(R u106 Z1758 106),(R Z5222 u84 84),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2707 49),Z6024,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z256,Z3749,Z6850,Z256⟩,⟨Z973,(R (R Z4768 u84 84) u86 86),(R Z7651 u122 122),Z973⟩,⟨(R u104 Z2007 104),(R Z5346 u86 86),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6147,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u65 Z446 65),Z4030,Z6998,(R u65 Z446 65)⟩,⟨Z1265,(R (R Z4941 u86 86) u96 96),Z1265,Z1265⟩,⟨Z2316,Z5575,Z2316,Z2316⟩,⟨(R u63 Z3140 63),Z6284,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4267 u86 86),Z7176,(R Z613 u108 108)⟩,⟨Z1408,(R Z5072 u84 84),Z1408,Z1408⟩,⟨(R u113 Z2527 113),(R Z5812 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),Z6558,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3618,(R Z6747 u122 122),(R u1 Z104 1)⟩,⟨(R u79 Z789 79),(R Z4600 u102 102),Z7432,(R u79 Z789 79)⟩,⟨(R Z1815 u100 100),(R (R Z5260 u84 84) u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2767,Z6044,Z2767,Z2767⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3814,(R Z6883 u122 122),(R (R Z299 u86 86) u102 102)⟩,⟨Z1046,(R Z4817 u102 102),Z7682,Z1046⟩,⟨Z2102,(R (R Z5387 u86 86) u102 102),Z2102,Z2102⟩,⟨(R u113 Z2955 113),Z6182,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z491,(R Z4078 u96 96),Z7031,Z491⟩,⟨Z1303,Z4978,Z1303,Z1303⟩,⟨Z2345,Z5641,Z2345,Z2345⟩,⟨(R Z3200 u30 30),Z6336,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z658 79),Z4322,Z7217,(R u79 Z658 79)⟩,⟨Z1464,Z5113,Z1464,Z1464⟩,⟨(R u49 Z2544 49),Z5858,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3357,Z6591,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3456,Z6664,(R u1 Z9 1)⟩,⟨(R u94 Z711 94),Z4408,(R Z7256 u122 122),(R u94 Z711 94)⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),Z5178,(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R u113 Z2621 113),Z5958,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z178,Z3671,Z6780,Z178⟩,⟨Z888,Z4684,Z7588,Z888⟩,⟨Z1896,(R Z5300 u84 84),Z1896,Z1896⟩,⟨(R u127 Z2834 127),Z6094,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3873,Z6917,(R Z374 u24 24)⟩,⟨Z1141,Z4895,(R Z7767 u122 122),Z1141⟩,⟨Z2189,Z5427,Z2189,Z2189⟩,⟨(R u127 Z3050 127),Z6223,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4148 u96 96),Z7095,(R u79 Z539 79)⟩,⟨Z1366,(R Z5026 u102 102),Z1366,Z1366⟩,⟨(R u106 Z2381 106),(R (R Z5724 u96 96) u102 102),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3248 127),(R Z6446 u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3514,(R Z6708 u122 122),(R u65 Z32 65)⟩,⟨(R u15 Z741 15),Z4490,(R Z7331 u122 122),(R u15 Z741 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R (R Z5197 u84 84) u86 86) u96 96),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2669,Z5996,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z226 65),Z3726,Z6819,(R u65 Z226 65)⟩,⟨Z937,(R Z4735 u86 86),Z7620,Z937⟩,⟨Z1942,(R (R Z5316 u86 86) u96 96),Z1942,Z1942⟩,⟨(R (R Z2884 u24 24) u40 40),Z6120,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z406,(R Z3982 u84 84),Z6972,Z406⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4923 u84 84),Z7813,(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u44 Z2249 44),(R Z5536 u96 96),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3115,Z6256,Z3115,Z3115⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4218 u84 84) u102 102),Z7142,(R u44 Z581 44)⟩,⟨Z1396,Z5052,Z1396,Z1396⟩,⟨Z2454,(R Z5791 u102 102),Z2454,Z2454⟩,⟨(R u63 Z3266 63),Z6488,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,Z6729,(R u65 Z65 65)⟩,⟨(R u15 Z760 15),(R Z4538 u96 96),Z7392,(R u15 Z760 15)⟩,⟨(R u36 Z1771 36),(R Z5231 u84 84),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2731 113),(R Z6028 u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z267,Z3761,Z6857,Z267⟩,⟨Z980,(R Z4778 u84 84),Z7657,Z980⟩,⟨(R u104 Z2064 104),(R (R Z5352 u86 86) u96 96),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6159,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z452 65),Z4038,Z7003,(R u65 Z452 65)⟩,⟨Z1283,(R Z4948 u86 86),Z1283,Z1283⟩,⟨Z2321,Z5582,Z2321,Z2321⟩,⟨(R u127 Z3154 127),(R Z6290 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4278 u86 86) u102 102),Z7185,(R Z617 u108 108)⟩,⟨Z1412,(R (R Z5079 u86 86) u102 102),Z1412,Z1412⟩,⟨(R u113 Z2531 113),(R Z5816 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,Z6563,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,Z6752,(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4610 u102 102),Z7450,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1822 36),(R (R Z5265 u84 84) u96 96),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2774,Z6062,Z2774,Z2774⟩⟩,⟨⟨(R u15 Z309 15),Z3827,Z6892,(R u15 Z309 15)⟩,⟨Z1064,(R Z4827 u96 96),(R Z7686 u122 122),Z1064⟩,⟨(R Z2108 u42 42),(R Z5393 u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2978,Z6194,Z2978,Z2978⟩⟩,⟨⟨Z497,Z4092,(R Z7036 u122 122),Z497⟩,⟨(R u94 Z1315 94),Z4987,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2351,(R Z5659 u96 96),Z2351,Z2351⟩,⟨(R u94 Z3212 94),(R Z6346 u122 122),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z671,(R Z4336 u102 102),Z7224,Z671⟩,⟨(R u94 Z1478 94),Z5134,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2548 49),Z5863,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3378,(R Z6599 u122 122),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,(R Z6672 u122 122),(R u65 Z20 65)⟩,⟨Z715,Z4424,Z7269,Z715⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),Z5182,(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u113 Z2632 113),Z5963,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3682,Z6785,(R (R Z191 u84 84) u100 100)⟩,⟨(R (R Z912 u84 84) u86 86),Z4696,Z7594,(R (R Z912 u84 84) u86 86)⟩,⟨(R Z1918 u102 102),(R Z5304 u84 84),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6099 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3878,Z6929,(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 Z1158 88),Z4903,Z7774,(R u88 Z1158 88)⟩,⟨Z2215,(R Z5462 u96 96),Z2215,Z2215⟩,⟨(R u127 Z3061 127),Z6228,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4160,Z7104,(R u79 Z550 79)⟩,⟨Z1375,Z5031,Z1375,Z1375⟩,⟨Z2390,(R Z5741 u96 96),Z2390,Z2390⟩,⟨(R u127 Z3252 127),Z6455,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3525,Z6713,(R u1 Z37 1)⟩,⟨(R u79 Z745 79),Z4502,Z7340,(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5205 u84 84) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2695 u84 84),Z6007,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u65 Z237 65),Z3737,Z6827,(R u65 Z237 65)⟩,⟨Z961,Z4746,(R Z7631 u122 122),Z961⟩,⟨(R Z1948 u40 40),(R Z5328 u86 86),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u104 Z2891 104),Z6131,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u1 Z415 1),Z4000,Z6978,(R u1 Z415 1)⟩,⟨Z1238,(R Z4931 u84 84),Z7840,Z1238⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z5541 u96 96),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R (R Z3121 u108 108) u122 122),Z6264,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z593,(R Z4238 u84 84),(R Z7151 u122 122),Z593⟩,⟨Z1400,(R Z5060 u84 84),Z1400,Z1400⟩,⟨(R Z2503 u108 108),(R Z5804 u102 102),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3270 63),Z6538,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,Z6733,(R u65 Z69 65)⟩,⟨(R u15 Z764 15),(R Z4544 u96 96),Z7413,(R u15 Z764 15)⟩,⟨Z1784,(R (R Z5238 u84 84) u102 102),Z1784,Z1784⟩,⟨(R u113 Z2739 113),Z6034,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z272,Z3765,(R Z6862 u122 122),Z272⟩,⟨Z990,(R Z4783 u84 84),Z7663,Z990⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R (R Z5369 u86 86) u96 96),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u49 Z2920 49),Z6164,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z481 u42 42),Z4052,Z7010,(R Z481 u42 42)⟩,⟨Z1288,(R Z4955 u96 96),Z1288,Z1288⟩,⟨Z2329,(R Z5587 u96 96),Z2329,Z2329⟩,⟨(R u127 Z3165 127),Z6301,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4298 u86 86),Z7190,(R u15 Z622 15)⟩,⟨Z1424,(R Z5084 u86 86),Z1424,Z1424⟩,⟨(R u113 Z2535 113),Z5827,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,(R Z6568 u122 122),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,Z6758,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4617 u102 102),Z7459,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R (R Z5279 u84 84) u102 102),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2790,Z6068,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z320 15),Z3832,(R Z6900 u122 122),(R u15 Z320 15)⟩,⟨(R Z1072 u86 86),(R (R Z4850 u96 96) u102 102),Z7739,(R Z1072 u86 86)⟩,⟨(R u106 Z2115 106),(R Z5406 u86 86),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2988 u42 42),Z6199,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u106 Z501 106),Z4106,Z7043,(R u106 Z501 106)⟩,⟨(R u94 Z1320 94),Z4998,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2358,Z5694,Z2358,Z2358⟩,⟨(R u94 Z3219 94),Z6411,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z692 u30 30),Z4352,Z7229,(R Z692 u30 30)⟩,⟨(R u94 Z1482 94),(R Z5144 u96 96),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2568 113),Z5868,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3394,Z6615,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,Z6695,(R u65 Z24 65)⟩,⟨(R u15 Z726 15),Z4448,(R Z7282 u122 122),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5187,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),Z5970,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3697,(R Z6792 u122 122),(R u1 Z195 1)⟩,⟨Z917,Z4708,Z7599,Z917⟩,⟨Z1923,(R Z5308 u84 84),Z1923,Z1923⟩,⟨Z2855,Z6106,Z2855,Z2855⟩⟩,⟨⟨(R u104 Z386 104),Z3882,Z6938,(R u104 Z386 104)⟩,⟨Z1171,(R Z4912 u102 102),Z7792,Z1171⟩,⟨Z2235,Z5509,Z2235,Z2235⟩,⟨Z3071,Z6234,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),Z4178,Z7109,(R u79 Z557 79)⟩,⟨Z1382,Z5043,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5746 u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),Z6464,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3536,Z6718,(R u1 Z41 1)⟩,⟨(R u79 Z749 79),(R (R Z4520 u96 96) u102 102),Z7354,(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5209 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6019,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨Z247,Z3742,Z6845,Z247⟩,⟨(R Z966 u84 84),(R Z4757 u96 96),Z7646,(R Z966 u84 84)⟩,⟨(R Z2001 u40 40),(R Z5336 u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 Z2897 104),Z6136,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4016 u102 102),Z6992,(R u65 Z434 65)⟩,⟨Z1259,(R Z4935 u84 84),Z1259,Z1259⟩,⟨(R u44 (R Z2265 u42 42) 44),Z5562,(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨(R u63 Z3125 63),Z6278,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z603,(R Z4255 u86 86),(R Z7171 u122 122),Z603⟩,⟨Z1404,(R Z5068 u84 84),Z1404,Z1404⟩,⟨(R u49 Z2518 49),(R Z5808 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3274 63),Z6547,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z88,Z3614,Z6740,Z88⟩,⟨(R u15 Z768 15),(R Z4552 u96 96),Z7426,(R u15 Z768 15)⟩,⟨Z1809,(R Z5245 u84 84),Z1809,Z1809⟩,⟨Z2750,Z6039,Z2750,Z2750⟩⟩,⟨⟨(R Z295 u102 102),Z3774,Z6879,(R Z295 u102 102)⟩,⟨Z1025,(R Z4793 u86 86),Z7674,Z1025⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R Z5382 u86 86) u102 102),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u49 Z2929 49),Z6172,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z485 u42 42),Z4064,(R Z7015 u122 122),(R Z485 u42 42)⟩,⟨Z1296,Z4973,Z1296,Z1296⟩,⟨Z2341,(R Z5606 u96 96),Z2341,Z2341⟩,⟨Z3182,Z6316,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z647 79),(R Z4308 u86 86),Z7198,(R u79 Z647 79)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5104 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2540 113),Z5854,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3342,Z6580,Z3342,Z3342⟩⟩⟩,⟨⟨⟨Z141,Z3651,(R Z6763 u122 122),Z141⟩,⟨Z864,Z4634,(R Z7478 u122 122),Z864⟩,⟨(R (R u36 Z1841 36) u40 40),(R (R Z5283 u84 84) u102 102),(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6078,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3849,Z6907,(R u79 Z335 79)⟩,⟨Z1083,(R Z4871 u102 102),Z7745,Z1083⟩,⟨(R u106 Z2169 106),(R Z5410 u86 86),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3018,Z6204,Z3018,Z3018⟩⟩,⟨⟨(R u106 Z505 106),Z4116,(R Z7052 u122 122),(R u106 Z505 106)⟩,⟨Z1328,(R Z5008 u96 96),Z1328,Z1328⟩,⟨Z2368,Z5703,Z2368,Z2368⟩,⟨(R u63 Z3234 63),Z6418,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4362,Z7235,(R Z697 u30 30)⟩,⟨Z1492,(R Z5157 u102 102),Z1492,Z1492⟩,⟨(R u113 Z2574 113),Z5872,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3412,Z6620,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3451,Z6659,(R u1 Z5 1)⟩,⟨(R u94 Z707 94),Z4390,Z7251,(R u94 Z707 94)⟩,⟨(R u94 Z1536 94),(R Z5163 u102 102),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2598 49),Z5955,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u36 Z161 36),Z3666,Z6776,(R u36 Z161 36)⟩,⟨Z885,Z4646,Z7572,Z885⟩,⟨Z1892,(R Z5290 u84 84),Z1892,Z1892⟩,⟨(R u63 Z2815 63),Z6090,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3862,Z6914,(R u79 Z346 79)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4892,Z7763,(R (R Z1100 u24 24) u30 30)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z5416 u86 86),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨(R u63 Z3037 63),Z6219,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4132,Z7069,(R u15 Z524 15)⟩,⟨Z1344,(R Z5023 u102 102),Z1344,Z1344⟩,⟨Z2377,(R (R Z5721 u96 96) u102 102),Z2377,Z2377⟩,⟨(R u63 Z3244 63),Z6440,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,Z6704,(R u65 Z29 65)⟩,⟨(R u15 Z734 15),(R Z4470 u96 96),(R Z7292 u122 122),(R u15 Z734 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5194 u84 84) u86 86),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2665,Z5992,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z213 1),Z3706,Z6815,(R u1 Z213 1)⟩,⟨Z927,Z4724,Z7608,Z927⟩,⟨Z1933,(R Z5313 u86 86),Z1933,Z1933⟩,⟨(R Z2881 u24 24),Z6112,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3974,Z6962,(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z4919,Z7806,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2241,Z5530,Z2241,Z2241⟩,⟨(R u44 Z3091 44),Z6248,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z577,(R (R Z4191 u84 84) u86 86),Z7129,Z577⟩,⟨Z1393,Z5049,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5751 u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),Z6483,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3561,Z6725,(R u65 Z62 65)⟩,⟨(R u79 Z754 79),(R Z4534 u96 96),Z7371,(R u79 Z754 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5224 u84 84) u96 96),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2712 49),(R Z6025 u122 122),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z261,Z3756,Z6853,Z261⟩,⟨Z974,(R Z4771 u84 84),Z7652,Z974⟩,⟨(R u104 Z2009 104),(R Z5348 u86 86),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2902 104),Z6148,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z447 65),Z4032,Z6999,(R u65 Z447 65)⟩,⟨Z1267,(R (R Z4943 u86 86) u102 102),Z1267,Z1267⟩,⟨Z2317,Z5577,Z2317,Z2317⟩,⟨(R u127 Z3151 127),Z6286,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4270 u86 86) u96 96),Z7178,(R Z614 u108 108)⟩,⟨Z1409,(R Z5073 u86 86),Z1409,Z1409⟩,⟨(R u113 Z2528 113),(R Z5813 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3296 127),Z6559,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z113,Z3619,Z6748,Z113⟩,⟨(R u79 Z791 79),(R Z4604 u102 102),(R Z7433 u122 122),(R u79 Z791 79)⟩,⟨Z1817,(R (R Z5262 u84 84) u96 96),Z1817,Z1817⟩,⟨Z2768,Z6050,Z2768,Z2768⟩⟩,⟨⟨Z300,Z3816,Z6884,Z300⟩,⟨Z1048,Z4820,Z7683,Z1048⟩,⟨(R Z2104 u42 42),(R (R Z5388 u86 86) u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2956 113),Z6184,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4080 u96 96),Z7032,(R u106 Z492 106)⟩,⟨Z1304,(R Z4980 u96 96),Z1304,Z1304⟩,⟨Z2347,Z5645,Z2347,Z2347⟩,⟨(R Z3201 u30 30),Z6339,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4326 u96 96),Z7218,(R u79 Z659 79)⟩,⟨Z1465,(R Z5116 u96 96),Z1465,Z1465⟩,⟨(R u49 Z2545 49),Z5859,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3372,Z6592,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3458,Z6667,(R u1 Z12 1)⟩,⟨Z712,Z4413,Z7262,Z712⟩,⟨(R (R u94 Z1549 94) u96 96),Z5179,(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨(R u113 Z2622 113),Z5959,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3675,Z6781,(R Z188 u84 84)⟩,⟨Z889,Z4688,Z7589,Z889⟩,⟨Z1897,(R Z5301 u84 84),Z1897,Z1897⟩,⟨(R u127 Z2837 127),Z6095,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3874,Z6920,(R Z375 u40 40)⟩,⟨(R Z1153 u24 24),Z4896,(R Z7768 u122 122),(R Z1153 u24 24)⟩,⟨(R u44 Z2191 44),Z5429,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3051 127),Z6224,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4154 u102 102),Z7097,(R u79 Z543 79)⟩,⟨Z1369,(R Z5027 u102 102),Z1369,Z1369⟩,⟨Z2384,(R Z5738 u96 96),Z2384,Z2384⟩,⟨(R u127 Z3249 127),(R Z6448 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3517,(R Z6710 u122 122),(R u65 Z34 65)⟩,⟨(R u79 Z742 79),Z4492,Z7333,(R u79 Z742 79)⟩,⟨Z1659,(R (R (R Z5199 u84 84) u86 86) u102 102),Z1659,Z1659⟩,⟨Z2678,Z5999,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z227 65),Z3729,Z6820,(R u65 Z227 65)⟩,⟨Z940,Z4737,(R Z7622 u122 122),Z940⟩,⟨Z1943,(R Z5321 u86 86),Z1943,Z1943⟩,⟨(R (R Z2885 u24 24) u40 40),Z6123,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3986 u86 86),Z6973,(R u1 Z408 1)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4924 u84 84),Z7815,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z5537 u96 96),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R (R Z3118 u108 108) u122 122),Z6258,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4230 u84 84),(R Z7144 u122 122),(R u44 Z584 44)⟩,⟨Z1397,Z5053,Z1397,Z1397⟩,⟨(R Z2478 u40 40),(R Z5792 u102 102),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3267 63),Z6534,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,(R Z6730 u122 122),(R u65 Z66 65)⟩,⟨(R u15 Z761 15),(R Z4539 u96 96),Z7395,(R u15 Z761 15)⟩,⟨(R u36 Z1772 36),(R Z5233 u84 84),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2732 113),Z6030,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z268,Z3762,Z6859,Z268⟩,⟨Z984,(R Z4779 u84 84),Z7658,Z984⟩,⟨(R u104 Z2065 104),(R Z5359 u86 86),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2912,Z6160,Z2912,Z2912⟩⟩,⟨⟨Z455,Z4042,Z7006,Z455⟩,⟨Z1285,(R Z4949 u86 86),Z1285,Z1285⟩,⟨Z2326,Z5583,Z2326,Z2326⟩,⟨(R u127 Z3162 127),(R Z6291 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,(R Z4282 u86 86),Z7186,Z618⟩,⟨Z1413,(R Z5080 u86 86),Z1413,Z1413⟩,⟨(R u113 Z2532 113),Z5823,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3318,Z6564,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,Z6754,(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4612 u102 102),Z7451,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R (R Z5266 u84 84) u96 96),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2776,Z6063,Z2776,Z2776⟩⟩,⟨⟨(R u15 Z315 15),Z3829,Z6893,(R u15 Z315 15)⟩,⟨Z1065,Z4834,(R Z7687 u122 122),Z1065⟩,⟨(R u106 Z2110 106),(R Z5403 u86 86),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2980,Z6195,Z2980,Z2980⟩⟩,⟨⟨(R u106 Z498 106),Z4098,Z7037,(R u106 Z498 106)⟩,⟨Z1316,Z4989,Z1316,Z1316⟩,⟨Z2352,(R Z5661 u96 96),Z2352,Z2352⟩,⟨(R u94 Z3213 94),(R Z6347 u122 122),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z676,Z4346,Z7225,Z676⟩,⟨(R u94 Z1479 94),(R (R Z5139 u96 96) u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2549 49),Z5864,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3380,(R Z6600 u122 122),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,Z6690,(R u65 Z21 65)⟩,⟨(R u94 Z716 94),(R Z4426 u96 96),Z7270,(R u94 Z716 94)⟩,⟨Z1553,Z5183,Z1553,Z1553⟩,⟨(R u113 Z2633 113),Z5964,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3684,Z6789,(R (R Z192 u84 84) u100 100)⟩,⟨(R (R Z913 u84 84) u86 86),Z4698,Z7595,(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1919 u102 102),(R Z5305 u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2847 127),Z6102,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3879,Z6934,(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 Z1159 88),(R Z4904 u84 84),(R Z7775 u122 122),(R u88 Z1159 88)⟩,⟨Z2229,(R Z5475 u102 102),Z2229,Z2229⟩,⟨(R u127 Z3062 127),(R Z6230 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4168,Z7105,(R u79 Z551 79)⟩,⟨Z1376,Z5032,Z1376,Z1376⟩,⟨(R u106 Z2393 106),(R Z5742 u96 96),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3253 127),Z6456,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3528,Z6714,(R u1 Z38 1)⟩,⟨(R u79 Z746 79),Z4506,Z7341,(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5206 u84 84) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6015,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3738,(R Z6828 u122 122),(R u65 Z238 65)⟩,⟨Z962,(R Z4751 u84 84),(R Z7632 u122 122),Z962⟩,⟨Z1977,(R (R Z5329 u86 86) u96 96),Z1977,Z1977⟩,⟨(R u88 Z2892 88),Z6132,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4006 u96 96),Z6979,(R u1 Z420 1)⟩,⟨Z1239,(R Z4932 u84 84),Z7849,Z1239⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z5554 u102 102),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R Z3122 u108 108),Z6270,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z594,(R Z4242 u84 84),Z7167,Z594⟩,⟨Z1401,(R (R Z5062 u84 84) u96 96),Z1401,Z1401⟩,⟨(R u49 Z2509 49),(R Z5805 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3271 63),Z6539,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3593,Z6735,(R u65 Z70 65)⟩,⟨(R u15 Z765 15),(R Z4546 u96 96),(R Z7422 u122 122),(R u15 Z765 15)⟩,⟨Z1785,(R Z5242 u84 84),Z1785,Z1785⟩,⟨(R u113 Z2743 113),Z6035,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z275,Z3769,Z6871,Z275⟩,⟨(R Z995 u24 24),(R Z4785 u86 86),Z7664,(R Z995 u24 24)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R (R Z5370 u86 86) u96 96),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u49 Z2921 49),(R Z6166 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4058 u86 86),Z7012,(R Z482 u42 42)⟩,⟨Z1290,Z4966,Z1290,Z1290⟩,⟨Z2330,Z5594,Z2330,Z2330⟩,⟨(R u127 Z3166 127),Z6304,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4300 u86 86),Z7192,(R u15 Z634 15)⟩,⟨Z1430,(R Z5085 u86 86),Z1430,Z1430⟩,⟨(R u113 Z2536 113),Z5829,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,Z6571,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,Z6760,(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4620 u102 102),(R Z7460 u122 122),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R (R Z5280 u84 84) u102 102),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R Z2800 u102 102),Z6070,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3842,Z6901,(R u79 Z328 79)⟩,⟨(R Z1074 u86 86),(R Z4855 u96 96),(R Z7740 u122 122),(R Z1074 u86 86)⟩,⟨(R u106 Z2116 106),(R Z5407 u86 86),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2989 u42 42),Z6200,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z502,Z4108,Z7044,Z502⟩,⟨Z1322,(R (R Z5003 u96 96) u102 102),Z1322,Z1322⟩,⟨Z2362,Z5699,Z2362,Z2362⟩,⟨(R u94 Z3223 94),Z6412,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R Z694 u30 30),Z4354,Z7230,(R Z694 u30 30)⟩,⟨(R u94 Z1483 94),(R Z5145 u96 96),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2570 113),Z5869,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3395,Z6616,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,Z6696,(R u65 Z25 65)⟩,⟨(R u15 Z728 15),Z4452,Z7287,(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5188,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,Z5972,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z200 1),Z3699,Z6808,(R u1 Z200 1)⟩,⟨Z922,Z4710,Z7601,Z922⟩,⟨Z1929,(R Z5309 u84 84),Z1929,Z1929⟩,⟨Z2859,Z6107,Z2859,Z2859⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3883,Z6942,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1174,Z4915,Z7794,Z1174⟩,⟨(R Z2236 u108 108),(R Z5510 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3084,Z6236,Z3084,Z3084⟩⟩,⟨⟨Z562,Z4180,Z7110,Z562⟩,⟨Z1388,Z5045,Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5747 u96 96),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),Z6477,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3538,Z6719,(R u1 Z42 1)⟩,⟨(R u79 Z750 79),(R Z4522 u96 96),Z7359,(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5210 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,Z6020,Z2700,Z2700⟩⟩,⟨⟨Z249,Z3745,Z6846,Z249⟩,⟨(R Z967 u84 84),(R Z4759 u102 102),Z7648,(R Z967 u84 84)⟩,⟨(R Z2002 u40 40),(R Z5338 u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u88 Z2898 88),Z6138,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z437 65),Z4018,Z6993,(R u65 Z437 65)⟩,⟨Z1260,(R Z4936 u84 84),Z1260,Z1260⟩,⟨Z2295,Z5564,Z2295,Z2295⟩,⟨(R u63 Z3126 63),Z6279,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z605,(R Z4259 u86 86),(R Z7172 u122 122),Z605⟩,⟨Z1405,(R Z5069 u84 84),Z1405,Z1405⟩,⟨(R u49 Z2524 49),(R Z5809 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3291 127),Z6548,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,Z6744,(R u1 Z91 1)⟩,⟨(R u79 Z785 79),(R Z4590 u102 102),Z7428,(R u79 Z785 79)⟩,⟨(R Z1812 u100 100),(R Z5254 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2753,Z6040,Z2753,Z2753⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3794,(R Z6880 u122 122),(R (R Z296 u86 86) u102 102)⟩,⟨Z1031,(R Z4795 u86 86),Z7675,Z1031⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R (R Z5384 u86 86) u102 102),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u49 Z2932 49),Z6174,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z486,Z4070,Z7024,Z486⟩,⟨Z1297,Z4975,Z1297,Z1297⟩,⟨Z2342,(R Z5607 u96 96),Z2342,Z2342⟩,⟨Z3188,Z6327,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z648 79),(R Z4310 u86 86),Z7199,(R u79 Z648 79)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5106 u102 102),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2541,Z5855,Z2541,Z2541⟩,⟨Z3343,Z6587,Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3654,Z6764,(R u36 Z154 36)⟩,⟨Z875,Z4636,Z7484,Z875⟩,⟨Z1871,(R (R Z5284 u84 84) u102 102),Z1871,Z1871⟩,⟨(R (R Z2804 u86 86) u102 102),Z6079,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3854,Z6908,(R u79 Z340 79)⟩,⟨Z1086,(R Z4872 u102 102),Z7746,Z1086⟩,⟨(R u106 Z2171 106),(R Z5412 u86 86),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3023 63),Z6210,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z506,Z4120,Z7056,Z506⟩,⟨(R u94 Z1331 94),(R Z5009 u96 96),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R Z2369 u42 42),Z5707,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3235 63),Z6426,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z702,Z4364,Z7236,Z702⟩,⟨Z1493,(R Z5159 u102 102),Z1493,Z1493⟩,⟨(R u113 Z2577 113),Z5887,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3417,Z6623,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3452,Z6660,(R u1 Z7 1)⟩,⟨Z708,Z4400,Z7254,Z708⟩,⟨(R u94 Z1545 94),(R Z5164 u102 102),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2607 49),Z5956,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z162,Z3668,Z6777,Z162⟩,⟨Z886,Z4676,Z7576,Z886⟩,⟨Z1893,(R Z5298 u84 84),Z1893,Z1893⟩,⟨(R u63 Z2824 63),Z6091,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z349,Z3866,Z6915,Z349⟩,⟨(R (R Z1102 u24 24) u30 30),Z4893,Z7764,(R (R Z1102 u24 24) u30 30)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z5417 u86 86),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u127 Z3045 127),Z6220,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4140,Z7070,(R u15 Z530 15)⟩,⟨Z1345,(R Z5024 u102 102),Z1345,Z1345⟩,⟨Z2378,(R (R Z5722 u96 96) u102 102),Z2378,Z2378⟩,⟨(R u63 Z3245 63),Z6442,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,(R Z6706 u122 122),(R u65 Z30 65)⟩,⟨(R u15 Z735 15),(R Z4472 u96 96),Z7304,(R u15 Z735 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5195 u84 84) u86 86),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u36 Z2666 36),Z5994,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3719,Z6816,(R u65 Z221 65)⟩,⟨Z934,Z4726,Z7609,Z934⟩,⟨Z1934,(R Z5314 u86 86),Z1934,Z1934⟩,⟨(R (R Z2882 u24 24) u40 40),Z6118,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3976,Z6968,(R u104 (R u88 Z398 88) 104)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4920,(R Z7807 u122 122),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u44 (R u36 Z2247 36) 44),(R (R Z5533 u96 96) u102 102),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3093,Z6254,Z3093,Z3093⟩⟩,⟨⟨Z579,(R (R Z4210 u84 84) u96 96),Z7135,Z579⟩,⟨Z1394,Z5050,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5752 u96 96),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,Z6484,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,Z6727,(R u65 Z63 65)⟩,⟨(R u79 Z757 79),(R Z4536 u96 96),Z7375,(R u79 Z757 79)⟩,⟨Z1765,(R (R Z5226 u84 84) u102 102),Z1765,Z1765⟩,⟨(R u49 Z2719 49),(R Z6026 u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z262,Z3758,Z6854,Z262⟩,⟨Z978,(R (R Z4773 u84 84) u96 96),Z7654,Z978⟩,⟨(R u104 Z2010 104),(R Z5349 u86 86),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u88 Z2903 88),Z6155,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z449 65),Z4035,(R Z7000 u122 122),(R u65 Z449 65)⟩,⟨Z1273,(R Z4946 u86 86),Z1273,Z1273⟩,⟨Z2318,Z5579,Z2318,Z2318⟩,⟨(R u127 Z3152 127),Z6287,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4271 u86 86) u96 96),Z7180,(R Z615 u108 108)⟩,⟨Z1410,(R Z5075 u86 86),Z1410,Z1410⟩,⟨(R u113 Z2529 113),(R Z5814 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3298 127),Z6560,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,Z6749,(R u65 Z115 65)⟩,⟨(R u79 Z793 79),(R Z4606 u102 102),Z7444,(R u79 Z793 79)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R (R Z5263 u84 84) u96 96),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2769,Z6054,Z2769,Z2769⟩⟩,⟨⟨(R u15 Z302 15),Z3817,Z6889,(R u15 Z302 15)⟩,⟨Z1049,Z4822,(R Z7684 u122 122),Z1049⟩,⟨(R Z2105 u42 42),(R (R Z5389 u86 86) u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2958 113),Z6186,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4086 u102 102),Z7034,(R u106 Z495 106)⟩,⟨Z1308,(R Z4982 u102 102),Z1308,Z1308⟩,⟨Z2348,Z5647,Z2348,Z2348⟩,⟨(R Z3203 u30 30),Z6340,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4328 u96 96),Z7219,(R u79 Z660 79)⟩,⟨(R Z1470 u30 30),(R Z5118 u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2546 49),Z5861,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3375,Z6595,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,Z6668,(R u1 Z18 1)⟩,⟨(R u94 Z713 94),Z4415,Z7263,(R u94 Z713 94)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),Z5180,(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u113 Z2623 113),Z5960,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3677,Z6783,(R Z189 u100 100)⟩,⟨Z910,Z4692,Z7591,Z910⟩,⟨Z1911,(R Z5302 u84 84),Z1911,Z1911⟩,⟨(R u127 Z2840 127),Z6096,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3875,Z6922,(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1154 u24 24),Z4899,Z7772,(R Z1154 u24 24)⟩,⟨(R u44 Z2192 44),Z5441,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3056 127),Z6226,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4155 u102 102),Z7098,(R u79 Z544 79)⟩,⟨Z1370,(R Z5028 u102 102),Z1370,Z1370⟩,⟨(R u106 Z2386 106),(R Z5739 u96 96),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3250 127),Z6453,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z35,Z3521,(R Z6711 u122 122),Z35⟩,⟨(R u79 Z743 79),Z4498,Z7337,(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5202 u84 84) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2684,Z6000,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z232 65),Z3733,Z6825,(R u65 Z232 65)⟩,⟨Z941,(R Z4740 u96 96),Z7627,Z941⟩,⟨Z1944,(R Z5323 u86 86),Z1944,Z1944⟩,⟨Z2886,Z6124,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z411 1),Z3990,Z6974,(R u1 Z411 1)⟩,⟨Z1235,(R (R Z4926 u84 84) u96 96),(R Z7816 u122 122),Z1235⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z5538 u96 96),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R Z3119 u122 122),Z6260,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4232 u84 84),Z7149,(R u44 Z585 44)⟩,⟨Z1398,Z5055,Z1398,Z1398⟩,⟨(R u104 Z2494 104),(R Z5802 u102 102),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3268 63),Z6535,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3579,Z6731,(R u65 Z67 65)⟩,⟨(R u15 Z762 15),(R Z4540 u96 96),(R Z7396 u122 122),(R u15 Z762 15)⟩,⟨(R u36 Z1773 36),(R Z5235 u84 84),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2733 113),Z6031,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z269,Z3763,Z6860,Z269⟩,⟨Z985,(R Z4780 u84 84),(R Z7659 u122 122),Z985⟩,⟨(R u104 Z2066 104),(R (R (R Z5364 u86 86) u96 96) u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2914 49),Z6162,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z459,Z4044,Z7007,Z459⟩,⟨Z1286,(R Z4950 u86 86),Z1286,Z1286⟩,⟨Z2327,Z5584,Z2327,Z2327⟩,⟨(R u127 Z3163 127),(R Z6292 u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4290 u86 86),(R Z7187 u122 122),(R u15 Z620 15)⟩,⟨Z1414,(R Z5082 u86 86),Z1414,Z1414⟩,⟨(R u113 Z2533 113),Z5825,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,(R Z6566 u122 122),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,Z6755,(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4613 u102 102),Z7453,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R Z5267 u84 84) u96 96),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2778,Z6064,Z2778,Z2778⟩⟩,⟨⟨(R u15 Z317 15),Z3830,Z6898,(R u15 Z317 15)⟩,⟨(R Z1070 u86 86),Z4836,Z7733,(R Z1070 u86 86)⟩,⟨(R u106 Z2112 106),(R Z5404 u86 86),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2986 u42 42),Z6196,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z499,Z4100,Z7038,Z499⟩,⟨Z1317,(R Z4991 u96 96),Z1317,Z1317⟩,⟨Z2356,(R Z5676 u102 102),Z2356,Z2356⟩,⟨Z3217,(R Z6348 u122 122),Z3217,Z3217⟩⟩,⟨⟨Z682,Z4348,(R Z7226 u122 122),Z682⟩,⟨(R u94 Z1480 94),(R Z5142 u96 96),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2550 49),Z5865,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3392,Z6607,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,Z6691,(R u65 Z22 65)⟩,⟨(R u94 Z717 94),(R Z4436 u102 102),(R Z7271 u122 122),(R u94 Z717 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5184,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),Z5966,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3686,Z6790,(R (R Z193 u84 84) u100 100)⟩,⟨(R Z914 u84 84),Z4700,(R Z7596 u122 122),(R Z914 u84 84)⟩,⟨(R Z1920 u102 102),(R Z5306 u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2850 127),Z6103,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3880,Z6936,(R u88 Z382 88)⟩,⟨(R u88 Z1161 88),(R Z4905 u86 86),Z7784,(R u88 Z1161 88)⟩,⟨Z2230,(R Z5477 u102 102),Z2230,Z2230⟩,⟨(R u127 Z3063 127),(R Z6231 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4172,(R Z7106 u122 122),(R u79 Z555 79)⟩,⟨Z1377,Z5034,Z1377,Z1377⟩,⟨(R Z2398 u102 102),(R Z5743 u96 96),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3254 127),Z6460,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3531,Z6715,(R u1 Z39 1)⟩,⟨(R u79 Z747 79),Z4508,(R Z7342 u122 122),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5207 u84 84) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6016,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3739,Z6839,(R u65 Z239 65)⟩,⟨(R Z964 u84 84),(R Z4752 u86 86),Z7643,(R Z964 u84 84)⟩,⟨Z1989,(R (R Z5331 u86 86) u102 102),Z1989,Z1989⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6134,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4008 u96 96),Z6980,(R u1 Z424 1)⟩,⟨Z1247,(R Z4933 u84 84),(R Z7850 u122 122),Z1247⟩,⟨(R u44 Z2261 44),(R Z5555 u102 102),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R (R Z3123 u108 108) u122 122),Z6271,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z599,(R Z4250 u84 84),(R Z7169 u122 122),Z599⟩,⟨Z1402,(R (R Z5064 u84 84) u102 102),Z1402,Z1402⟩,⟨(R u49 Z2511 49),(R Z5806 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3272 63),Z6540,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,Z6736,(R u65 Z71 65)⟩,⟨(R u15 Z766 15),(R Z4548 u96 96),Z7424,(R u15 Z766 15)⟩,⟨Z1791,(R Z5243 u84 84),Z1791,Z1791⟩,⟨(R u113 Z2744 113),Z6036,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z284,Z3771,Z6872,Z284⟩,⟨(R Z996 u24 24),(R (R Z4788 u86 86) u96 96),Z7665,(R Z996 u24 24)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R (R Z5371 u86 86) u96 96),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u49 Z2926 49),(R Z6168 u122 122),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4060 u86 86),Z7013,(R Z483 u42 42)⟩,⟨Z1291,(R Z4968 u96 96),Z1291,Z1291⟩,⟨Z2331,(R (R Z5599 u96 96) u102 102),Z2331,Z2331⟩,⟨Z3175,Z6310,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z645 79),(R Z4302 u86 86),Z7193,(R u79 Z645 79)⟩,⟨Z1436,(R Z5086 u86 86),Z1436,Z1436⟩,⟨(R u113 Z2537 113),Z5833,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,Z6572,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3647,Z6761,(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4628,Z7465,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1834 36),(R (R Z5281 u84 84) u102 102),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2801 u86 86),Z6071,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z331 79),Z3847,Z6904,(R u79 Z331 79)⟩,⟨Z1075,(R Z4857 u96 96),Z7742,Z1075⟩,⟨Z2135,(R Z5408 u86 86),Z2135,Z2135⟩,⟨(R Z2990 u42 42),Z6202,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u106 Z503 106),Z4112,Z7050,(R u106 Z503 106)⟩,⟨(R u94 Z1325 94),(R Z5006 u96 96),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2363,Z5700,Z2363,Z2363⟩,⟨(R Z3224 u122 122),Z6414,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R Z695 u30 30),Z4356,Z7232,(R Z695 u30 30)⟩,⟨Z1490,(R Z5146 u96 96),Z1490,Z1490⟩,⟨(R u113 Z2571 113),Z5870,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3397,Z6618,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R Z6699 u122 122),(R u65 Z26 65)⟩,⟨(R u15 Z730 15),Z4454,Z7288,(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5189,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2654,Z5984,Z2654,Z2654⟩⟩,⟨⟨(R u1 Z201 1),Z3701,Z6809,(R u1 Z201 1)⟩,⟨Z923,Z4712,Z7602,Z923⟩,⟨Z1930,(R Z5310 u84 84),Z1930,Z1930⟩,⟨Z2860,Z6108,Z2860,Z2860⟩⟩,⟨⟨(R u88 Z391 88),Z3884,Z6943,(R u88 Z391 88)⟩,⟨Z1181,Z4916,(R Z7795 u122 122),Z1181⟩,⟨(R Z2237 u108 108),Z5517,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3085 44),Z6242,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z565,Z4184,Z7114,Z565⟩,⟨Z1389,Z5046,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5748 u96 96),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),Z6479,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3542,Z6721,(R u1 Z43 1)⟩,⟨(R u79 Z751 79),(R Z4524 u96 96),Z7360,(R u79 Z751 79)⟩,⟨Z1712,(R (R Z5211 u84 84) u96 96),Z1712,Z1712⟩,⟨(R u49 Z2701 49),Z6022,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z250,Z3746,(R Z6847 u122 122),Z250⟩,⟨Z969,Z4764,Z7649,Z969⟩,⟨(R u104 Z2004 104),(R Z5340 u86 86),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2899 104),Z6139,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z440 65),Z4020,Z6995,(R u65 Z440 65)⟩,⟨Z1262,(R Z4938 u86 86),Z1262,Z1262⟩,⟨Z2300,Z5572,Z2300,Z2300⟩,⟨(R u63 Z3127 63),Z6280,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z608,(R Z4262 u86 86),Z7173,Z608⟩,⟨Z1406,(R Z5070 u84 84),Z1406,Z1406⟩,⟨(R u113 Z2525 113),(R Z5810 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),Z6555,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,Z6745,(R u1 Z92 1)⟩,⟨(R u79 Z786 79),(R Z4592 u102 102),Z7430,(R u79 Z786 79)⟩,⟨(R Z1813 u100 100),(R Z5255 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2763,Z6042,Z2763,Z2763⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3810,Z6881,(R (R Z297 u86 86) u102 102)⟩,⟨Z1032,(R Z4797 u86 86),Z7676,Z1032⟩,⟨Z2083,(R (R Z5385 u86 86) u102 102),Z2083,Z2083⟩,⟨(R u113 Z2952 113),Z6175,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z488,Z4072,Z7025,Z488⟩,⟨Z1298,Z4976,Z1298,Z1298⟩,⟨Z2343,(R Z5621 u102 102),Z2343,Z2343⟩,⟨Z3194,Z6328,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z656 79),Z4314,(R Z7201 u122 122),(R u79 Z656 79)⟩,⟨(R (R Z1446 u84 84) u96 96),Z5109,(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u49 Z2542 49),Z5856,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3345,Z6588,Z3345,Z3345⟩⟩⟩,⟨⟨⟨Z158,Z3661,Z6767,Z158⟩,⟨Z876,Z4638,Z7486,Z876⟩,⟨Z1873,(R Z5287 u84 84),Z1873,Z1873⟩,⟨(R (R Z2805 u86 86) u102 102),Z6080,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3859,Z6909,(R u79 Z341 79)⟩,⟨Z1095,(R Z4874 u102 102),(R Z7747 u122 122),Z1095⟩,⟨(R u106 Z2180 106),(R Z5413 u86 86),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3024 63),Z6211,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z512,(R Z4122 u84 84),Z7060,Z512⟩,⟨(R Z1338 u122 122),(R Z5010 u96 96),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2370 u42 42),(R (R Z5717 u96 96) u102 102),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3237 63),Z6434,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u94 Z703 94),Z4366,(R Z7237 u122 122),(R u94 Z703 94)⟩,⟨Z1499,(R Z5160 u102 102),Z1499,Z1499⟩,⟨(R Z2593 u122 122),Z5891,(R Z2593 u122 122),(R Z2593 u122 122)⟩,⟨Z3418,Z6624,Z3418,Z3418⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38693 ok38693)
