import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s37187 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 8560054936911655288840) (lf 57349)) (node (lf 8486322024707295297670) (lf 138551552344148) (lf 9003074050948594499626) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 6863008545114027376684) (lf 16040714443) (lf 16040714443)) (node (lf 16175194287) (lf 1044940126038065160) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812045835) (lf 3506545) (lf 828755793682972684) (lf 1812045835)) (node (lf 131403384971407) (lf 9298023783451228373008) (lf 1062970465587003480) (lf 131403384971407)) (node (lf 53332287332425) (lf 864786791604420654) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986798647) (lf 1098983322371915796) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312403) (lf 85767544397852) (lf 8707628896098669903892) (lf 10537312403)) (node (lf 135802102669463) (lf 837755297430192156) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843423) (lf 8855301946572114755638) (lf 1843423) (lf 1843423)) (node (lf 139104664527069) (lf 945860937054306354) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319063) (lf 117660831105076) (lf 9002839860469435924516) (lf 1319063)) (node (lf 1564855) (lf 4832264232) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 1117005965339246664) (lf 16577781927) (lf 16577781927)) (node (lf 3244301) (lf 1099000918718709842) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3457359) (lf 9002902895471056437256) (lf 1204363)) (node (lf 32438747488267) (lf 702640710196887568) (lf 9003056040948131495986) (lf 32438747488267)) (node (lf 1728595) (lf 7600923344060025405484) (lf 1728595) (lf 1728595)) (node (lf 16175194345) (lf 105014769303564) (lf 16175194345) (lf 16175194345))) (node (node (lf 1171471) (lf 3219847) (lf 990893079265738764) (lf 1171471)) (node (lf 131954281660560) (lf 774704900767809564) (lf 131954281660560) (lf 131954281660560)) (node (lf 121510733439131) (lf 9298276001523035996206) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528305946681) (lf 1004413778584485924) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10134659209) (lf 113262784528424) (lf 9002839851673342902292) (lf 10134659209)) (node (lf 66524279119913) (lf 85767544700956) (lf 66524279119913) (lf 66524279119913)) (node (lf 876647) (lf 864793387868880954) (lf 876647) (lf 876647)) (node (lf 2105591) (lf 105015709204536) (lf 2105591) (lf 2105591))) (node (node (lf 4362346513) (lf 1080963977066709046) (lf 1098968476817227812) (lf 4362346513)) (node (lf 12027664488512367419398) (lf 105557948629032) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1117024664621465828) (lf 1080987063388209224) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408159) (lf 1062977068226936936) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000343173) (lf 3293529) (lf 9003056017858387312648) (lf 10000343173)) (node (lf 8633913991695816810658) (lf 1116971880478474256) (lf 8560280143281303289912) (lf 8633913991695816810658)) (node (lf 48933972369429) (lf 8265069181109560524844) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846332147) (lf 122609640030220) (lf 16846332147) (lf 16846332147))) (node (node (lf 1224988445433233416) (lf 89619861766160) (lf 115454627168268) (lf 1224988445433233416)) (node (lf 8929061901273685835922) (lf 6862963500321660567580) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 105557948629044) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315284712) (lf 860285396503117862) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6107389979) (lf 927836092177694764) (lf 9003001981259928535060) (lf 6107389979)) (node (lf 1126004372998078634) (lf 8043744272225569259548) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990819) (lf 1135009369000935482) (lf 1990819) (lf 1990819)) (node (lf 8658067569) (lf 1044943978019749958) (lf 8658067569) (lf 8658067569))) (node (node (lf 352291) (lf 105558753935395) (lf 8560118003799113007142) (lf 352291)) (node (lf 48933166964745) (lf 117653516222504) (lf 48933166964745) (lf 48933166964745)) (node (lf 16846250187) (lf 1080983764853276756) (lf 16846250187) (lf 16846250187)) (node (lf 3457321) (lf 990866690986311688) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 909817289648668684) (lf 11208417415)) (node (lf 15906218155) (lf 79169669464080) (lf 990902974870650954) (lf 15906218155)) (node (lf 103367511432038939215151126) (lf 9150666019036560490540) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 112434676557187077582258228) (lf 860277698713649172) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12013707411) (lf 1116999919636250640) (lf 6567779561946705330196) (lf 12013707411)) (node (lf 64325255864341) (lf 9297942725255005323292) (lf 64325255864341) (lf 64325255864341)) (node (lf 8389369885) (lf 117653516222516) (lf 8389369885) (lf 8389369885)) (node (lf 16846250171) (lf 1099000915765919782) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572230805) (lf 819750800632234030) (lf 8117333094534983532580) (lf 121506572230805)) (node (lf 8389140533) (lf 927836086473162792) (lf 8389140533) (lf 8389140533)) (node (lf 15638241445) (lf 981890277923520576) (lf 15638241445) (lf 15638241445)) (node (lf 17248952545) (lf 1044957722653294666) (lf 17248952545) (lf 17248952545))) (node (node (lf 125355869642914) (lf 131954482479176) (lf 8560280133385698639910) (lf 125355869642914)) (node (lf 981897982089117834) (lf 6862972516317008347180) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507057823917) (lf 1004392885984198664) (lf 132507057823917) (lf 132507057823917)) (node (lf 3473719) (lf 6789140484234552836104) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 155655) (lf 3293511) (lf 8560090965708674318344) (lf 155655)) (node (lf 31338833174537) (lf 1080981571400237142) (lf 9002839868166017318962) (lf 31338833174537)) (node (lf 16040714383) (lf 8264961094718503436332) (lf 16040714383) (lf 16040714383)) (node (lf 16040911023) (lf 1062972116733624328) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 3277173) (lf 990885382684229644) (lf 11476787339)) (node (lf 16174669997) (lf 1116971880478736400) (lf 1099008059235991640) (lf 16174669997)) (node (lf 103972048137830297584173128) (lf 1116988373153153070) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16712130775) (lf 860280998322323492) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691175955) (lf 1008895937198424092) (lf 7453286327881157722132) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 8855274910680699322396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 1008906378532159542) (lf 1843297) (lf 1843297)) (node (lf 1153060609606910172) (lf 990896933328093234) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1269911) (lf 131952334995508) (lf 8707755005684329529380) (lf 1269911)) (node (lf 11806492703664705568800) (lf 123151745187880) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66527500738601) (lf 123151745450056) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457297) (lf 127550328922200) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3227987) (lf 8707773004689676255240) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 7895909104260166680592) (lf 8560181064089500958776) (lf 90068884532266470469812234)) (node (lf 12470404365078758055954) (lf 8265006130714777223212) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16175177961) (lf 97862910623756) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956875) (lf 3359103) (lf 909835981346619404) (lf 9731956875)) (node (lf 30240126951443) (lf 837755296490520604) (lf 30240126951443) (lf 30240126951443)) (node (lf 138003407855819) (lf 100061195714612) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955258445950943288) (lf 105014367027236) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12416458901) (lf 123158389325864) (lf 8707773011286746021908) (lf 12416458901)) (node (lf 16711622839) (lf 1080949679992668188) (lf 16711622839) (lf 16711622839)) (node (lf 1925349) (lf 8265006138411358617658) (lf 1925349) (lf 1925349)) (node (lf 2056439) (lf 1062972119954849848) (lf 2056439) (lf 2056439))) (node (node (lf 10805813393) (lf 927843788759089210) (lf 9003056033251550101540) (lf 10805813393)) (node (lf 127008023109831) (lf 1008911876090232872) (lf 127008023109831) (lf 127008023109831)) (node (lf 136355549880550) (lf 1135039055815114824) (lf 136355549880550) (lf 136355549880550)) (node (lf 3178789) (lf 1099005860212703327) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3473755) (lf 801722100888010764) (lf 1105927)) (node (lf 1417261) (lf 774698306382430224) (lf 9003056044246666379320) (lf 1417261)) (node (lf 64327135158293) (lf 1080958476085788716) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 120959097602060) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956873) (lf 878304191582781456) (lf 1098993765584617484) (lf 9731956873)) (node (lf 64325255864371) (lf 7895981168451274506268) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398294557) (lf 1080969471201902644) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058410315186360) (lf 1004403883113906214) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14698127515) (lf 963877534184423468) (lf 6272640672762163413028) (lf 14698127515)) (node (lf 4362559541) (lf 9298140883638609985564) (lf 4362559541) (lf 4362559541)) (node (lf 7315726437) (lf 9298239979323086733370) (lf 7315726437) (lf 7315726437)) (node (lf 8658034785) (lf 1062972120894373958) (lf 8658034785) (lf 8658034785))) (node (node (lf 1400995) (lf 981890282822516800) (lf 8117459196424061763622) (lf 1400995)) (node (lf 7047028745) (lf 136347495596072) (lf 7047028745) (lf 7047028745)) (node (lf 1941613) (lf 1117024657037197396) (lf 1941613) (lf 1941613)) (node (lf 3244331) (lf 6051198663690790535176) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3342691) (lf 1044925280483049484) (lf 1122313)) (node (lf 1433647) (lf 1080943082922737680) (lf 8560280153176907939914) (lf 1433647)) (node (lf 135804116066455) (lf 837765192095268910) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028083) (lf 1004400583371014164) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013756563) (lf 107212853018652) (lf 7748371182666264117268) (lf 12013756563)) (node (lf 64324987297813) (lf 85766739230748) (lf 64324987297813) (lf 64324987297813)) (node (lf 139103053766813) (lf 136347495596084) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615733) (lf 1004411579963850794) (lf 8389615733) (lf 8389615733))) (node (node (lf 990879889489084564) (lf 95668451049518) (lf 6789203550022498926628) (lf 990879889489084564)) (node (lf 3557138461) (lf 1008900880973791272) (lf 3557138461) (lf 3557138461)) (node (lf 1099008067021611172) (lf 1135012667535818816) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3162371) (lf 1098989367538212938) (lf 3162371) (lf 3162371))) (node (node (lf 30239724216359) (lf 113262784577614) (lf 9003074048749571244070) (lf 30239724216359)) (node (lf 761931) (lf 8264925065921484406828) (lf 761931) (lf 761931)) (node (lf 9298240007368016167084) (lf 860285394489851912) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3277117) (lf 8560027915313891016712) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 8117396129536604045320) (lf 1138821)) (node (lf 57728185999397) (lf 1080983768276009050) (lf 909824987169898546) (lf 57728185999397)) (node (lf 16174932113) (lf 837764093523214380) (lf 16174932113) (lf 16174932113)) (node (lf 13577380161132323242088) (lf 105013292728332) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624500363) (lf 3375481) (lf 909824986230177804) (lf 13624500363)) (node (lf 12953428113) (lf 1080943082922999824) (lf 9003074085033454960744) (lf 12953428113)) (node (lf 12691900407449987498056) (lf 1008901980485746734) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577781975) (lf 1004400584444756004) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237127) (lf 94568939094056) (lf 8707664924895688933396) (lf 1237127)) (node (lf 35737953558581) (lf 864776895999770652) (lf 35737953558581) (lf 35737953558581)) (node (lf 12987084341976450695200) (lf 963870381587464246) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056879) (lf 1062972119552196658) (lf 1056879) (lf 1056879))) (node (node (lf 1237135) (lf 837769597188259894) (lf 8707773020082839044132) (lf 1237135)) (node (lf 1630403) (lf 100060390408232) (lf 1630403) (lf 1630403)) (node (lf 66527500509225) (lf 981902372551442504) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227925) (lf 134153237332056) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483101701) (lf 3375445) (lf 990866690986934280) (lf 2483101701)) (node (lf 102815948431499) (lf 9297861653864642740240) (lf 8707773031077955321912) (lf 102815948431499)) (node (lf 133605361344659) (lf 927836086473392172) (lf 133605361344659) (lf 133605361344659)) (node (lf 17248952553) (lf 122607894986764) (lf 17248952553) (lf 17248952553))) (node (node (lf 11745222795) (lf 3539327) (lf 1062958370958917644) (lf 11745222795)) (node (lf 92487031301390908245950482) (lf 963856087935942684) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956933029675210) (lf 1135007169977434164) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 113643749955257345633878072) (lf 990882084351082532) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 87970997764232) (lf 783720904101576748) (lf 8560235087493820203028) (lf 87970997764232)) (node (lf 3959840811) (lf 7896134290838605381660) (lf 3959840811) (lf 3959840811)) (node (lf 1925351) (lf 927843783054786618) (lf 1925351) (lf 1925351)) (node (lf 2023663) (lf 909835989198389318) (lf 2023663) (lf 2023663))) (node (node (lf 1581217) (lf 1008908582051905594) (lf 8707628905994274553894) (lf 1581217)) (node (lf 963883583311200390) (lf 113254932742184) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742763) (lf 8043744299713359953998) (lf 7315742763) (lf 7315742763)) (node (lf 3309861) (lf 738665108095467528) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764917767) (lf 3375457) (lf 81369766199308) (lf 4764917767)) (node (lf 3020251149) (lf 783705503489703952) (lf 1044943972181147718) (lf 3020251149)) (node (lf 5973385237) (lf 8855401020266358947884) (lf 5973385237) (lf 5973385237)) (node (lf 9224480056519836713138) (lf 127550328922124) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1204243) (lf 927848735286345744) (lf 134148203937804) (lf 1204243)) (node (lf 29140480991253) (lf 783712100559470620) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725987057749) (lf 117653516124212) (lf 68725987057749) (lf 68725987057749)) (node (lf 8255135803) (lf 105014501244966) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111115) (lf 1008913530458210348) (lf 8117315080136474017828) (lf 14698111115)) (node (lf 3959857197) (lf 9298239962830412316700) (lf 3959857197) (lf 3959857197)) (node (lf 7852630117) (lf 963875879145504832) (lf 7852630117) (lf 7852630117)) (node (lf 8657838145) (lf 945866978798223434) (lf 8657838145) (lf 8657838145))) (node (node (lf 29139809902597) (lf 1135012670153392192) (lf 945847187119161382) (lf 29139809902597)) (node (lf 7181295691) (lf 1135024762163740712) (lf 7181295691) (lf 7181295691)) (node (lf 68727060930605) (lf 9298276023513268551766) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457327) (lf 7305577260705321746440) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740205138888510980100) (lf 3342697) (lf 801731996492808204) (lf 9740205138888510980100)) (node (lf 11142328850567594819598) (lf 9150404794865009737744) (lf 990907372917162066) (lf 11142328850567594819598)) (node (lf 1108007568553853078) (lf 1135002771930906670) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 138555110105330) (lf 945837291984273428) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1220629) (lf 89620667072540) (lf 8707601874500905631764) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 1080949679992504348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1135030266232520860) (lf 1008926169741606964) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8389501021) (lf 1062972119015325738) (lf 8389501021) (lf 8389501021))) (node (node (lf 270359) (lf 1135002774548742190) (lf 8117369123332002562084) (lf 270359)) (node (lf 11658900736126495391788) (lf 95661001654312) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 6912794663) (lf 9150593972437638709312) (lf 6912794663) (lf 6912794663)) (node (lf 3293443) (lf 122609640079442) (lf 3293443) (lf 3293443))) (node (node (lf 88859811120682653817520134) (lf 117658683621460) (lf 8117396148228301717546) (lf 88859811120682653817520134)) (node (lf 893021) (lf 94562832252972) (lf 893021) (lf 893021)) (node (lf 1135039063399366828) (lf 891787499385962504) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3473729) (lf 6567788562548890320904) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138823) (lf 3539277) (lf 7453376393276635529224) (lf 1138823)) (node (lf 10920940896786378440712) (lf 1135039058432458864) (lf 1062947375842787378) (lf 10920940896786378440712)) (node (lf 16107815056) (lf 8855274919476792344620) (lf 16107815056) (lf 16107815056)) (node (lf 1657395039200706664) (lf 90166329114636) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1946296333) (lf 3473785) (lf 891813885987192844) (lf 1946296333)) (node (lf 105564794618000) (lf 9298122862643030704144) (lf 105564794618000) (lf 105564794618000)) (node (lf 104576584825608357357961242) (lf 9298122879135705120814) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2039929) (lf 891817740586237988) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 102265520603176) (lf 828743701202665492) (lf 14429642899)) (node (lf 66524816023607) (lf 8855301932278463594524) (lf 66524816023607) (lf 66524816023607)) (node (lf 1153045214564941984) (lf 9150548930943806783542) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 974959) (lf 1004411580903374904) (lf 974959) (lf 974959))) (node (node (lf 8191210140627507527822) (lf 963877534855512118) (lf 9002956954059747770404) (lf 8191210140627507527822)) (node (lf 1459221260487163908) (lf 864793387331960872) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 108807751456828358694338600) (lf 1008926169741606984) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375389) (lf 1062970471157170268) (lf 3375389) (lf 3375389)))) (node (node (node (lf 106501) (lf 3424599) (lf 8560280116893024223240) (lf 106501)) (node (lf 129205167055019) (lf 819734300642836496) (lf 990893079266000952) (lf 129205167055019)) (node (lf 1089990970752647314) (lf 1080958476085690412) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7852679251) (lf 111063492804620) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892968591) (lf 89619861667856) (lf 990902974870536204) (lf 13892968591)) (node (lf 837769598262853778) (lf 1134992876326158364) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956382669815962) (lf 963872580610506804) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956283625) (lf 1098983323445657636) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 101165808386184) (lf 837764099630121004) (lf 1044916484390453268) (lf 101165808386184)) (node (lf 138001260109995) (lf 1008892084881096732) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 1116994970222919738) (lf 1990891) (lf 1990891)) (node (lf 1958079) (lf 108864469663814) (lf 1958079) (lf 1958079))) (node (node (lf 15101075617) (lf 1135009371618508858) (lf 8707664934791293583398) (lf 15101075617)) (node (lf 5973286983) (lf 123151745351720) (lf 5973286983) (lf 5973286983)) (node (lf 15906726091) (lf 1008923970718318676) (lf 15906726091) (lf 15906726091)) (node (lf 3227943) (lf 828737101985054728) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 747687700647411724) (lf 11208302727)) (node (lf 7315234853) (lf 9150368766067990708240) (lf 9003056051943247773766) (lf 7315234853)) (node (lf 7852433429) (lf 8855419034664868462636) (lf 7852433429) (lf 7852433429)) (node (lf 68727597867061) (lf 129757338238988) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570256915) (lf 1008913528579162128) (lf 1062977062656868364) (lf 5570256915)) (node (lf 3825639445) (lf 7895990175650529263644) (lf 3825639445) (lf 3825639445)) (node (lf 68725987057693) (lf 136347495497780) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 1062954526560845862) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946329101) (lf 1116999921515298860) (lf 6789167521225479897124) (lf 1946329101)) (node (lf 8389091373) (lf 819749693805658152) (lf 8389091373) (lf 8389091373)) (node (lf 7852564517) (lf 1116998268757803072) (lf 7852564517) (lf 7852564517)) (node (lf 17249050817) (lf 990902981514461258) (lf 17249050817) (lf 17249050817))) (node (node (lf 88255274378863047984037892) (lf 117660831105096) (lf 990883183661350950) (lf 88255274378863047984037892)) (node (lf 129207314800843) (lf 1135030259721961512) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091627) (lf 122606552866852) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277107) (lf 9002677715489687502856) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9731907719) (lf 3408241) (lf 91265370996748) (lf 9731907719)) (node (lf 11745419407) (lf 864770298930003984) (lf 9003002015344788996178) (lf 11745419407)) (node (lf 66526426882133) (lf 837765193840148526) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023543) (lf 990873288258060308) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645553156114) (lf 878304192388087836) (lf 747678907909849108) (lf 10182981059645553156114)) (node (lf 101717107957911) (lf 819740898920677404) (lf 101717107957911) (lf 101717107957911)) (node (lf 794719) (lf 7084387493895012302902) (lf 794719) (lf 794719)) (node (lf 139105067180253) (lf 1004403883919212594) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 188431) (lf 13086818356) (lf 828752497295687716) (lf 188431)) (node (lf 516151) (lf 1008901980485435432) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 9298276011418640646208) (lf 15638257831) (lf 15638257831)) (node (lf 3178761) (lf 1062964968028889170) (lf 3178761) (lf 3178761))) (node (node (lf 819750800901554310) (lf 123158389325908) (lf 990885382684606506) (lf 819750800901554310)) (node (lf 1695823) (lf 981879282806980652) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 945860934235734024) (lf 7449731119) (lf 7449731119)) (node (lf 3178821) (lf 8560036922513145774088) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 8707628889501600137224) (lf 90117)) (node (lf 31338833174565) (lf 981902379597906006) (lf 828760193877082162) (lf 31338833174565)) (node (lf 13893197967) (lf 7084369473998944649260) (lf 13893197967) (lf 13893197967)) (node (lf 16040943823) (lf 1044909887320743944) (lf 16040943823) (lf 16040943823))) (node (node (lf 2885787659) (lf 3539313) (lf 891806189405683724) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 79170474934288) (lf 1098999263142838360) (lf 8781505959233624260750)) (node (lf 66526963769429) (lf 95663149350958) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986667575) (lf 1099000914557960212) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 89620667334684) (lf 9002776801278559600660) (lf 10537312389)) (node (lf 135801968320663) (lf 837755298235498524) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827035) (lf 9150449851752004452406) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345131228) (lf 1004418177570586674) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319055) (lf 119859854393396) (lf 7453376408669798318116) (lf 1319055)) (node (lf 1564847) (lf 113254932578344) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 1135020364117164104) (lf 15503777959) (lf 15503777959)) (node (lf 3375377) (lf 120959097602136) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1335435) (lf 3490127) (lf 7748542312855034740744) (lf 1335435)) (node (lf 58827831894059) (lf 7084252365015470014480) (lf 9003074055346641010738) (lf 58827831894059)) (node (lf 50033618231379) (lf 864785692092792876) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194345) (lf 93464864047116) (lf 16175194345) (lf 16175194345))) (node (node (lf 3154255887) (lf 3375485) (lf 1044936275599491084) (lf 3154255887)) (node (lf 131954281644176) (lf 783712100156768284) (lf 131954281644176) (lf 131954281644176)) (node (lf 138003542139083) (lf 837769590141796404) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926621024345) (lf 945860936114782244) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12416376981) (lf 117660831105064) (lf 891794095985967124) (lf 12416376981)) (node (lf 66524816023593) (lf 963856087936204828) (lf 66524816023593) (lf 66524816023593)) (node (lf 942187) (lf 864793388674187322) (lf 942187) (lf 942187)) (node (lf 2105583) (lf 1044940129259290680) (lf 2105583) (lf 2105583))) (node (node (lf 6509830161) (lf 1135007172595253302) (lf 8560280132286187012132) (lf 6509830161)) (node (lf 12027736546106405347334) (lf 927847081589604392) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1117024664621465828) (lf 1117015860944044104) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440927) (lf 1062977062656868447) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074084997) (lf 3342681) (lf 9003074032256896827400) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 774698304234946576) (lf 8707854095871248138296) (lf 8633859947400709554314)) (node (lf 6241820755) (lf 963864884029325356) (lf 6241820755) (lf 6241820755)) (node (lf 16443662547) (lf 12818513932) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224996691971784716) (lf 107212047810576) (lf 990907372917112844) (lf 1224996691971784716)) (node (lf 3825639475) (lf 7084324429206577840156) (lf 3825639475) (lf 3825639475)) (node (lf 53332555816989) (lf 105558753935412) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445854497302812360888) (lf 801731999512805414) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537361555) (lf 927848737165393964) (lf 8707908119275567382548) (lf 10537361555)) (node (lf 1126004372998078618) (lf 9150548916650155622428) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1597603) (lf 8265123232001670463546) (lf 1597603) (lf 1597603)) (node (lf 8658067553) (lf 1044943972181205062) (lf 8658067553) (lf 8658067553))) (node (node (lf 417827) (lf 105564055699520) (lf 8707691956389057855526) (lf 417827)) (node (lf 57729259986953) (lf 119852807913512) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250155) (lf 1080987063388209236) (lf 16846250155) (lf 16846250155)) (node (lf 3522857) (lf 1044909887320064008) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13355901063) (lf 3228003) (lf 945846087204503564) (lf 13355901063)) (node (lf 130303739125925) (lf 927820693310439440) (lf 1044946171204403274) (lf 130303739125925)) (node (lf 103367511432038939215052822) (lf 9298239971626505338924) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 112434528969722038816768052) (lf 738671709124853780) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161191059) (lf 1134996725959720976) (lf 6789140490831622602772) (lf 14161191059)) (node (lf 3557072917) (lf 819740897712701468) (lf 3557072917) (lf 3557072917)) (node (lf 105181121531399715726983196) (lf 119852807913524) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16846119099) (lf 860285396771553322) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506840682645) (lf 878301994572759086) (lf 8560054952304818077732) (lf 121506840682645)) (node (lf 4362444829) (lf 94563637493800) (lf 4362444829) (lf 4362444829)) (node (lf 16443613413) (lf 1008911876090396736) (lf 16443613413) (lf 16443613413)) (node (lf 17248952513) (lf 1062960575552520266) (lf 17248952513) (lf 17248952513))) (node (node (lf 125355399856260) (lf 136352529055816) (lf 9003001991155533185062) (lf 125355399856260)) (node (lf 1053955576127045770) (lf 7084333445201925619756) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104396091565) (lf 860278797419986952) (lf 139104396091565) (lf 139104396091565)) (node (lf 3506487) (lf 7305649318299359805448) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 9002812823478508863496) (lf 155659)) (node (lf 57728185999399) (lf 1117010368419266646) (lf 891810588660383794) (lf 57728185999399)) (node (lf 8781650092016033906830) (lf 8855256905078282829868) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 1098983321566609416) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624270987) (lf 3309941) (lf 1044928579017981964) (lf 13624270987)) (node (lf 12953444497) (lf 1134986279256653840) (lf 8707908158857985982556) (lf 12953444497)) (node (lf 12691792317210438565960) (lf 1135002771931070510) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16712130743) (lf 765702102982148132) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691175943) (lf 1080953531236483100) (lf 7748434233061047418900) (lf 3691175943)) (node (lf 9076653869361651826838) (lf 9150422815860589019164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450695256) (lf 1080963973643829302) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1139548161054703836) (lf 1044940128856637490) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1269903) (lf 131954482479156) (lf 9002902910864219226148) (lf 1269903)) (node (lf 12953526433) (lf 131948911951912) (lf 12953526433) (lf 12953526433)) (node (lf 66528037642313) (lf 131948912214088) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490065) (lf 129755190755416) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1089541) (lf 3277139) (lf 945830694444744712) (lf 1089541)) (node (lf 102816082665643) (lf 8264843985735028801552) (lf 8707755016679445807160) (lf 102816082665643)) (node (lf 12470512451469814947858) (lf 8855301941074556616748) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 17248952557) (lf 122607492284428) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731956871) (lf 3383707) (lf 108857557303308) (lf 9731956871)) (node (lf 63225878470707) (lf 864776894657396764) (lf 63225878470707) (lf 63225878470707)) (node (lf 120410684874907) (lf 963870381587218484) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955258445950812216) (lf 90166329540644) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12416360585) (lf 131952334995496) (lf 9002920916466635718676) (lf 12416360585)) (node (lf 16711688377) (lf 1116978477548503068) (lf 16711688377) (lf 16711688377)) (node (lf 1990885) (lf 8855301948771138011194) (lf 1990885) (lf 1990885)) (node (lf 2056431) (lf 1098983324787834936) (lf 2056431) (lf 2056431))) (node (node (lf 12953329821) (lf 102265520816186) (lf 9003074047650059616292) (lf 12953329821)) (node (lf 118211393151111) (lf 1080969471201902632) (lf 118211393151111) (lf 118211393151111)) (node (lf 136355549880548) (lf 1135043453861691464) (lf 136355549880548) (lf 136355549880548)) (node (lf 3195173) (lf 1099008059235991647) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 828743699054886924) (lf 2617319431)) (node (lf 3020251173) (lf 8855211853688846254096) (lf 9003074058645175894072) (lf 3020251173)) (node (lf 6241853525) (lf 1116987273641623596) (lf 6241853525) (lf 6241853525)) (node (lf 16846315731) (lf 120952655151116) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187983) (lf 864780748316999696) (lf 120952453791756) (lf 1187983)) (node (lf 3557187621) (lf 8264916049926136627228) (lf 3557187621) (lf 3557187621)) (node (lf 8389369947) (lf 1135012667535654964) (lf 8389369947) (lf 8389369947)) (node (lf 1153058410180968632) (lf 1004411579695415334) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12550627475) (lf 981879287706239020) (lf 6567788577942053109796) (lf 12550627475)) (node (lf 4362559533) (lf 9150593952646429409308) (lf 4362559533) (lf 4362559533)) (node (lf 7852597349) (lf 9298276008120105762874) (lf 7852597349) (lf 7852597349)) (node (lf 8658034753) (lf 1098987173548294214) (lf 8658034753) (lf 8658034753))) (node (node (lf 1466531) (lf 1008911880586788928) (lf 8560181054193896308774) (lf 1466531)) (node (lf 57730333745161) (lf 138546787287080) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584194667) (lf 1135039055815114836) (lf 7584194667) (lf 7584194667)) (node (lf 3309867) (lf 6124985639985762959368) (lf 3309867) (lf 3309867)))) (node (node (node (lf 22541129293829) (lf 3178857) (lf 1062939679260966924) (lf 22541129293829)) (node (lf 11142112669538808283150) (lf 1134986279256490000) (lf 8707854105766852788298) (lf 11142112669538808283150)) (node (lf 1108007568553951430) (lf 864786790262145070) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104933028069) (lf 1004403881905946644) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161240211) (lf 774708756574732316) (lf 738671708655091732) (lf 14161240211)) (node (lf 1499191) (lf 85767544537116) (lf 1499191) (lf 1499191)) (node (lf 139103322218653) (lf 138546787287092) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727329366109) (lf 105014769680426) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 120957017759898) (lf 107214061338670) (lf 7305712384087305895972) (lf 120957017759898)) (node (lf 8389042221) (lf 1080958476085461032) (lf 8389042221) (lf 8389042221)) (node (lf 1892455) (lf 8265105220901695832128) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 1099000918181838922) (lf 3187075) (lf 3187075))) (node (node (lf 30239724199943) (lf 1080977171206242382) (lf 8707664936990316838954) (lf 30239724199943)) (node (lf 893003) (lf 819749693805723692) (lf 893003) (lf 893003)) (node (lf 1080994218402152620) (lf 1004400582565707784) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3350935) (lf 8707601867903835865096) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 8560117987306438590472) (lf 1204357)) (node (lf 57727112224777) (lf 1080983770423492698) (lf 9002920932959310135346) (lf 57727112224777)) (node (lf 16175079569) (lf 837764094328520748) (lf 16175079569) (lf 16175079569)) (node (lf 1657386792662171752) (lf 81370235961356) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 909820593553129611) (lf 3408249) (lf 1044932977064558604) (lf 909820593553129611)) (node (lf 16174817453) (lf 1134986279256752144) (lf 16174817453) (lf 16174817453)) (node (lf 1794139) (lf 1080959575597416494) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 860288694903832612) (lf 16577781943) (lf 16577781943))) (node (node (lf 1499287) (lf 107213926793256) (lf 9002812830075578630164) (lf 1499287)) (node (lf 31339772813353) (lf 7896071240443822080028) (lf 31339772813353) (lf 31339772813353)) (node (lf 12987084341976450662432) (lf 1080963973643927606) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056863) (lf 1098983324385181746) (lf 1056863) (lf 1056863))) (node (node (lf 1564823) (lf 864791194952532022) (lf 9002920925262728740900) (lf 1564823)) (node (lf 1663171) (lf 100061195714600) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487820872) (lf 1008923970718318664) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3277077) (lf 134148203995224) (lf 3277077) (lf 3277077)))) (node (node (node (lf 73733) (lf 3424597) (lf 1044909887320686600) (lf 73733)) (node (lf 129205167038635) (lf 774698303698042896) (lf 945857082723811384) (lf 129205167038635)) (node (lf 1089990970954113218) (lf 94563637723180) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1974505) (lf 108864469516300) (lf 1974505) (lf 1974505))) (node (node (lf 13892706443) (lf 13086818339) (lf 1098987168514752524) (lf 13892706443)) (node (lf 92487031319405306755432466) (lf 1008892084880736284) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8191345281055680184474) (lf 864793387331960884) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554793) (lf 1044940127917113380) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 101165808402580) (lf 94568939159596) (lf 8707809040083765051412) (lf 101165808402580)) (node (lf 3959775259) (lf 8043708243428550230044) (lf 3959775259) (lf 3959775259)) (node (lf 1990887) (lf 102260219117626) (lf 1990887) (lf 1990887)) (node (lf 2023647) (lf 909835982755938374) (lf 2023647) (lf 2023647))) (node (node (lf 1843361) (lf 1008913531397734458) (lf 9002776811174164250662) (lf 1843361)) (node (lf 1035941177349128326) (lf 5637734440) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7181262891) (lf 9298122896727891165262) (lf 7181262891) (lf 7181262891)) (node (lf 3326245) (lf 747672307484426248) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 1044916484389896204) (lf 4765048839)) (node (lf 7315234859) (lf 783705504831881232) (lf 1062958370959065158) (lf 7315234859)) (node (lf 64327403610133) (lf 9150548925446248644652) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007157) (lf 127558314950668) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 107212048072720) (lf 1044956066809085964) (lf 3422724115)) (node (lf 64324987412517) (lf 6715398554930970476572) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332555767837) (lf 119852807815220) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599027) (lf 91265841168422) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698373275) (lf 1080958479508570156) (lf 8560036937906308562980) (lf 14698373275)) (node (lf 3959857181) (lf 9298275991627431346204) (lf 3959857181) (lf 3959857181)) (node (lf 893029) (lf 981890277923422272) (lf 893029) (lf 893029)) (node (lf 17249050873) (lf 1004418179181199434) (lf 17249050873) (lf 17249050873))) (node (node (lf 55528894308389) (lf 113262784528456) (lf 8117513239619590307878) (lf 55528894308389)) (node (lf 7181393995) (lf 1008926169741606952) (lf 7181393995) (lf 7181393995)) (node (lf 7584194605) (lf 9298167939321234718810) (lf 7584194605) (lf 7584194605)) (node (lf 3506479) (lf 7748299118475156291592) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79791760605864921497911300) (lf 3244397) (lf 828753594659684364) (lf 79791760605864921497911300)) (node (lf 11745452199) (lf 9297978747454954586128) (lf 1044950569250914386) (lf 11745452199)) (node (lf 9076798001593970114710) (lf 819750795330633774) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136355885498596) (lf 1004418175557320724) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 46732801187861) (lf 107212853116956) (lf 9002749779680795328532) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 1134992876326256668) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553297944732) (lf 1080987063388209204) (lf 138553297944732) (lf 138553297944732)) (node (lf 114852675792889672658419804) (lf 1098971775352168490) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270351) (lf 100066497314868) (lf 8560090981101837107236) (lf 270351)) (node (lf 11658900736126092673052) (lf 864786790262095912) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 16040927463) (lf 9298167925027583557696) (lf 16040927463) (lf 16040927463)) (node (lf 3318163) (lf 1044950575089516626) (lf 3318163) (lf 3318163))) (node (node (lf 100617059360903) (lf 117660831105108) (lf 8707691958588081111082) (lf 100617059360903)) (node (lf 761869) (lf 927836086473228332) (lf 761869) (lf 761869)) (node (lf 1957999) (lf 1004411577682149384) (lf 1957999) (lf 1957999)) (node (lf 3506497) (lf 6789149491433807593480) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 891787498916200456) (lf 1204359)) (node (lf 10920940896786378424328) (lf 1135039060579942512) (lf 1098976173398622258) (lf 10920940896786378424328)) (node (lf 131956429406352) (lf 9150422824656682041388) (lf 131956429406352) (lf 131956429406352)) (node (lf 132507192107241) (lf 122606552645644) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3020038157) (lf 3506553) (lf 909828284765110284) (lf 3020038157)) (node (lf 131954281660588) (lf 9150666003643397701648) (lf 131954281660588) (lf 131954281660588)) (node (lf 104576584825608357357895706) (lf 9150593962542034059310) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528440295513) (lf 1004411579561197604) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12282159239) (lf 105564055535656) (lf 8117396136133673811988) (lf 12282159239)) (node (lf 66524279136297) (lf 9150449837458353291292) (lf 66524279136297) (lf 66524279136297)) (node (lf 843877) (lf 9150593966940080570422) (lf 843877) (lf 843877)) (node (lf 909407) (lf 909832140437930040) (lf 909407) (lf 909407))) (node (node (lf 2214830097) (lf 981884785264377910) (lf 990882084149723172) (lf 2214830097)) (node (lf 1630279) (lf 102259413696552) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205353373736) (lf 1080983764853276744) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3391773) (lf 1062970465587028060) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3178841) (lf 8707854069482969071624) (lf 2483200005)) (node (lf 129204361715851) (lf 864770297587630096) (lf 1044936275599753272) (lf 129204361715851)) (node (lf 8929206034056095482002) (lf 1116987273641525292) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679219) (lf 111057050353676) (lf 7852679219) (lf 7852679219))) (node (node (lf 7600842263877932630150) (lf 107212047712272) (lf 1044946171204288524) (lf 7600842263877932630150)) (node (lf 1089973376620322978) (lf 6420241642551826022428) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1810525) (lf 1008908577555300404) (lf 1810525) (lf 1810525)) (node (lf 141303956283577) (lf 1098968476817285156) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1269787) (lf 864785697394393132) (lf 1062930883168370708) (lf 1269787)) (node (lf 138001260109979) (lf 1080949679992766492) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925315) (lf 1135009369000837178) (lf 1925315) (lf 1925315)) (node (lf 1827007) (lf 108858027212870) (lf 1827007) (lf 1827007))) (node (node (lf 1335331) (lf 105564055601216) (lf 9002812839971183280166) (lf 1335331)) (node (lf 7047028807) (lf 131948912115752) (lf 7047028807) (lf 7047028807)) (node (lf 15906726059) (lf 1080981565829988436) (lf 15906726059) (lf 15906726059)) (node (lf 3309863) (lf 891787497707765768) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 765702099425329164) (lf 13355786375)) (node (lf 59926403915789) (lf 9297942718657935556624) (lf 9003074066341757288518) (lf 59926403915789)) (node (lf 102762974726248130400632852) (lf 8855446056262632734764) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528305913909) (lf 134153237331980) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5570453523) (lf 1080953530431176720) (lf 1099005860212703244) (lf 5570453523)) (node (lf 7852204085) (lf 8264925057125391384604) (lf 7852204085) (lf 7852204085)) (node (lf 8389369941) (lf 138546787188788) (lf 8389369941) (lf 8389369941)) (node (lf 16846315739) (lf 1062972118746890278) (lf 16846315739) (lf 16846315739))) (node (node (lf 6241361941) (lf 1135001675037114412) (lf 7305676355290286866468) (lf 6241361941)) (node (lf 8389091357) (lf 837764092583575592) (lf 8389091357) (lf 8389091357)) (node (lf 827429) (lf 1135012667535720512) (lf 827429) (lf 827429)) (node (lf 17249018097) (lf 990902975072010314) (lf 17249018097) (lf 17249018097))) (node (node (lf 88255274414891845003001860) (lf 119859854393416) (lf 1044926379995103270) (lf 88255274414891845003001860)) (node (lf 120410416439435) (lf 1135039055815114792) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507057873069) (lf 74773166129160) (lf 132507057873069) (lf 132507057873069)) (node (lf 3309875) (lf 6125057697579801018376) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9731907717) (lf 3441009) (lf 1044926379994693644) (lf 9731907717)) (node (lf 16040452263) (lf 7896071233846752313360) (lf 9003056058540317540434) (lf 16040452263)) (node (lf 53332287348809) (lf 8264979110216524578862) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147479) (lf 1044940126843371540) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981059645083369476) (lf 864780749122306076) (lf 8560036929110215540756) (lf 10182981059645083369476)) (node (lf 135802102669491) (lf 819740899725983772) (lf 135802102669491) (lf 135802102669491)) (node (lf 778331) (lf 9297996782744185028662) (lf 778331) (lf 778331)) (node (lf 141304224719085) (lf 891817741525762098) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778255) (lf 113262784528436) (lf 8117396144929766834212) (lf 778255)) (node (lf 516143) (lf 100059182432296) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 113255335444552) (lf 16040911047) (lf 16040911047)) (node (lf 3211529) (lf 1062972121699680338) (lf 3211529) (lf 3211529))) (node (node (lf 1035927981531652258) (lf 131952334995540) (lf 1044928579018358826) (lf 1035927981531652258)) (node (lf 12322920488879339945998) (lf 1008900880973856812) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194347) (lf 1004418174752014344) (lf 16175194347) (lf 16175194347)) (node (lf 3195205) (lf 8707610875103090622472) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 7305712368694143107080) (lf 155653)) (node (lf 22542605918217) (lf 1008923975214694486) (lf 8560118010396182773810) (lf 22542605918217)) (node (lf 16040714439) (lf 819749695013699628) (lf 16040714439) (lf 16040714439)) (node (lf 16040943791) (lf 1062954524547579912) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033271307) (lf 3178869) (lf 945849385739436044) (lf 5033271307)) (node (lf 12953444525) (lf 1008885487811231760) (lf 1062977062656868440) (lf 12953444525)) (node (lf 66526426865737) (lf 1008901980485648430) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130803) (lf 860278799299035172) (lf 16712130803) (lf 16712130803))) (node (node (lf 85771907383428) (lf 107212853379100) (lf 6789203541226405904404) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 7896044218846057807900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827031) (lf 9298023804341949300790) (lf 1827031) (lf 1827031)) (node (lf 1153060609606975724) (lf 105015306551346) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1564833) (lf 123156241842228) (lf 891802892078989348) (lf 1564833)) (node (lf 1581121) (lf 5637570600) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 117653516222536) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408145) (lf 120952655151192) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335443) (lf 3162451) (lf 909801897425715208) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 702640711539064848) (lf 891813887195267128) (lf 90067113590792198824411146)) (node (lf 50033618214931) (lf 7896071249239915102252) (lf 50033618214931) (lf 50033618214931)) (node (lf 1974511) (lf 122606955347980) (lf 1974511) (lf 1974511))) (node (node (lf 5301739535) (lf 3391869) (lf 1062950674377408524) (lf 5301739535)) (node (lf 1466419) (lf 85765396955164) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 864791188308672564) (lf 121510733373595) (lf 121510733373595)) (node (lf 66527500640313) (lf 945846088077295652) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416376969) (lf 119857706909736) (lf 8560181044298291658772) (lf 12416376969)) (node (lf 12953526455) (lf 981870486714122268) (lf 12953526455) (lf 12953526455)) (node (lf 13060808272824844976162) (lf 7896071256936496496698) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 2105567) (lf 1044936275599810616) (lf 2105567) (lf 2105567))) (node (node (lf 6510092321) (lf 864793393975787578) (lf 9003001990056021557284) (lf 6510092321)) (node (lf 12027736550504451858438) (lf 105558753935400) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 131957033582820) (lf 1135030259721961544) (lf 131957033582820) (lf 131957033582820)) (node (lf 3473695) (lf 1062977070374420584) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074183301) (lf 3359067) (lf 738671705165299724) (lf 11074183301)) (node (lf 8633913990596238000266) (lf 7084324422609508073488) (lf 9003002001051137835064) (lf 8633913990596238000266)) (node (lf 7852433491) (lf 981879282807242796) (lf 7852433491) (lf 7852433491)) (node (lf 16443662515) (lf 6376062988) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224996691971784712) (lf 819744752043212816) (lf 1044950569250865164) (lf 1224996691971784712)) (node (lf 31339638579237) (lf 774704902646890524) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241869909) (lf 963875879145439284) (lf 6241869909) (lf 6241869909)) (node (lf 1153058410315284664) (lf 1004400584578973734) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537361547) (lf 94568939421740) (lf 9003056024455457079316) (lf 10537361547)) (node (lf 1126004372998013082) (lf 9298122869240100470812) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8929278100447367282850) (lf 9298140900131284402234) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067521) (lf 1062958376529264710) (lf 8658067521) (lf 8658067521))) (node (node (lf 1351843) (lf 107215269298240) (lf 9002839861568947552294) (lf 1351843)) (node (lf 7047159881) (lf 123151745450024) (lf 7047159881) (lf 7047159881)) (node (lf 15772246187) (lf 1117015860944044116) (lf 15772246187) (lf 15772246187)) (node (lf 3162411) (lf 1062924286097981448) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3260771) (lf 90165859352588) (lf 13356032135)) (node (lf 15906218149) (lf 79170474770448) (lf 1062960569982320714) (lf 15906218149)) (node (lf 135804116164807) (lf 9298276000423524368428) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676543674628493180980) (lf 1004392886789505044) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013723795) (lf 1135014318145765392) (lf 7305649324896429572116) (lf 12013723795)) (node (lf 7852171301) (lf 837755296490618908) (lf 7852171301) (lf 7852171301)) (node (lf 139103322218715) (lf 123151745450036) (lf 139103322218715) (lf 139103322218715)) (node (lf 9298289549712696230074) (lf 860288695306485802) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 87971467575444) (lf 837765199141748782) (lf 8707628904894762926116) (lf 87971467575444)) (node (lf 8389140525) (lf 963864884028997672) (lf 8389140525) (lf 8389140525)) (node (lf 15906676901) (lf 1080969471202066496) (lf 15906676901) (lf 15906676901)) (node (lf 17248821441) (lf 1062960569982378058) (lf 17248821441) (lf 17248821441))) (node (node (lf 1026915284114751620) (lf 138549404860488) (lf 8707908129171172032550) (lf 1026915284114751620)) (node (lf 1053962173196812426) (lf 783720897994670124) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104127590573) (lf 1004393985495842824) (lf 139104127590573) (lf 139104127590573)) (node (lf 3522871) (lf 738665111585325064) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 9518673074317735018500) (lf 3162443) (lf 7305739390291907379208) (lf 9518673074317735018500)) (node (lf 57727112241161) (lf 1135024766928781398) (lf 8560181060790966075442) (lf 57727112241161)) (node (lf 16175079631) (lf 9150404810258172526636) (lf 16175079631) (lf 16175079631)) (node (lf 8855513644349823500462) (lf 1098953083654496264) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476885643) (lf 3342709) (lf 1062942977795899404) (lf 11476885643)) (node (lf 16174817455) (lf 8043708236831480463376) (lf 9003056064037875679324) (lf 16174817455)) (node (lf 12691900407449987498068) (lf 927837186387722286) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16577880279) (lf 1004396186398179364) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838921751) (lf 1116982328255512604) (lf 801722103438393364) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 9297996768450533867548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12986944728738600517664) (lf 1116992771199664182) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1153060609204256988) (lf 1062954527366152242) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1564827) (lf 138549404860468) (lf 7748542328248197529636) (lf 1564827)) (node (lf 17248559289) (lf 138546787024936) (lf 17248559289) (lf 17248559289)) (node (lf 66528037642281) (lf 136347495596104) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522833) (lf 129749620613208) (lf 3522833) (lf 3522833)))) (node (node (node (lf 872488965) (lf 3293523) (lf 8117513223126915891208) (lf 872488965)) (node (lf 96218878664843) (lf 8855139796094808195088) (lf 909828285704781880) (lf 96218878664843)) (node (lf 12470512453668838203410) (lf 9150449846254446313516) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 17248952557) (lf 105015708942348) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745239183) (lf 3408255) (lf 990900775847247884) (lf 11745239183)) (node (lf 92484965266054652776169490) (lf 85766739132444) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 138003407855771) (lf 1008906378532012084) (lf 138003407855771) (lf 138003407855771)) (node (lf 113643491687329514818043960) (lf 122606553071652) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12416458889) (lf 136350381572136) (lf 945837291514511380) (lf 12416458889)) (node (lf 136352328261814) (lf 1134992876326420508) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876163) (lf 9150449853951027707962) (lf 1876163) (lf 1876163)) (node (lf 2056415) (lf 1098979471933562936) (lf 2056415) (lf 2056415))) (node (node (lf 15100813469) (lf 107214866645050) (lf 6567806593440074252326) (lf 15100813469)) (node (lf 127007486173319) (lf 1116998268757737512) (lf 127007486173319) (lf 127007486173319)) (node (lf 1925227) (lf 963883575726997582) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 1099008066416705644) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3342685) (lf 909808493555515404) (lf 4764803079)) (node (lf 24741897609229) (lf 9150359758868735950864) (lf 8707773038774536716358) (lf 24741897609229)) (node (lf 51133264076821) (lf 1135001672419541036) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846315699) (lf 122610311200780) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187977) (lf 107212047974416) (lf 127550328864780) (lf 1187977)) (node (lf 3557187605) (lf 9150359765465805717532) (lf 3557187605) (lf 3557187605)) (node (lf 6241869853) (lf 113254932742196) (lf 6241869853) (lf 6241869853)) (node (lf 2056315) (lf 945860936248999974) (lf 2056315) (lf 2056315))) (node (node (lf 14698111123) (lf 981891932693938220) (lf 6789149506826970382372) (lf 14698111123)) (node (lf 4362559517) (lf 9298167905236374257692) (lf 4362559517) (lf 4362559517)) (node (lf 860261) (lf 927847081589669952) (lf 860261) (lf 860261)) (node (lf 8657969249) (lf 1098987168514957382) (lf 8657969249) (lf 8657969249))) (node (node (lf 1351717) (lf 1080969474624847936) (lf 8707755006783841157158) (lf 1351717)) (node (lf 1663051) (lf 1008923970718318632) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 9150593984532266614870) (lf 7584194661) (lf 7584194661)) (node (lf 3359023) (lf 6567707497755597504520) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40134926016521) (lf 3211625) (lf 1098968476816801804) (lf 40134926016521)) (node (lf 11142328850567594852390) (lf 7084369458605781860368) (lf 8707908148962381332554) (lf 11142328850567594852390)) (node (lf 999917328870719638) (lf 95662343880750) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1135043461982863588) (lf 891794096455729172) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161436819) (lf 878296495806578716) (lf 8117306064141126238228) (lf 14161436819)) (node (lf 31339772796967) (lf 963856087936040988) (lf 31339772796967) (lf 31339772796967)) (node (lf 138553499295962) (lf 1008923970718318644) (lf 138553499295962) (lf 138553499295962)) (node (lf 8389566573) (lf 93464864423978) (lf 8389566573) (lf 8389566573))) (node (node (lf 120956816408724) (lf 1080959579020197934) (lf 7748434241857140441124) (lf 120956816408724)) (node (lf 8389042205) (lf 1116987273641295912) (lf 8389042205) (lf 8389042205)) (node (lf 7047274567) (lf 9150548936441364922432) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 115461539430482) (lf 3219847) (lf 3219847))) (node (node (lf 56628540203047) (lf 1080977173353726030) (lf 9002812842170206535722) (lf 56628540203047)) (node (lf 614413) (lf 837764092583641132) (lf 614413) (lf 614413)) (node (lf 1135039063399415980) (lf 860288693024784392) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3375425) (lf 9002749773083725561864) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 8707691939896383438856) (lf 1335429)) (node (lf 57728185999369) (lf 1117012567442522202) (lf 990889780731117618) (lf 57728185999369)) (node (lf 16107962574) (lf 8043618180232095678508) (lf 16107962574) (lf 16107962574)) (node (lf 1657395039200723052) (lf 122605478772748) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1140957189) (lf 3424633) (lf 1062947375842476044) (lf 1140957189)) (node (lf 16174653585) (lf 8043744265628499492880) (lf 16174653585) (lf 16174653585)) (node (lf 51133398278219) (lf 1116988373153251374) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577650871) (lf 828752497765449764) (lf 16577650871) (lf 16577650871))) (node (node (lf 1761431) (lf 95668450738216) (lf 7453313349478921994260) (lf 1761431)) (node (lf 66524279136309) (lf 8043645193033766928412) (lf 66524279136309) (lf 66524279136309)) (node (lf 17248821469) (lf 1116992771199762486) (lf 17248821469) (lf 17248821469)) (node (lf 1007735) (lf 1099000916571226162) (lf 1007735) (lf 1007735))) (node (node (lf 1826967) (lf 107214598111286) (lf 945846087607533604) (lf 1826967)) (node (lf 1728707) (lf 1008906378532012072) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487820840) (lf 1117010363385823304) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293461) (lf 134155384815704) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1062924286098604040) (lf 1409392645)) (node (lf 129204227498123) (lf 783705503087001616) (lf 8117513249515194957880) (lf 129204227498123)) (node (lf 981902380672499858) (lf 963864884029227052) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2105585) (lf 108858027065356) (lf 2105585) (lf 2105585))) (node (node (lf 11745222791) (lf 734172510832263184) (lf 945866977925742604) (lf 11745222791)) (node (lf 133603213631667) (lf 1080949679992406044) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675162) (lf 102259413696564) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775554745) (lf 1062954526426628132) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 101165137297544) (lf 107213926858796) (lf 9002956945263654748180) (lf 101165137297544)) (node (lf 8254873643) (lf 963856087936303132) (lf 8254873643) (lf 8254873643)) (node (lf 1892547) (lf 1008908577555415098) (lf 1892547) (lf 1892547)) (node (lf 2023615) (lf 945864779774967878) (lf 2023615) (lf 2023615))) (node (node (lf 12953329809) (lf 1080966176089964602) (lf 801731999043043366) (lf 12953329809)) (node (lf 1035945575395639430) (lf 117653516124200) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 9298239990318203011150) (lf 16040960235) (lf 16040960235)) (node (lf 3162407) (lf 765686706262343688) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 1062930883167813644) (lf 9597689991)) (node (lf 59926403964941) (lf 783705505637187600) (lf 1098987168514900038) (lf 59926403964941)) (node (lf 7852499029) (lf 9298122878036193493036) (lf 7852499029) (lf 7852499029)) (node (lf 66528306159701) (lf 129755190755340) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5570207763) (lf 963877532305375248) (lf 1062970465587003404) (lf 5570207763)) (node (lf 64324987412501) (lf 783712101901647900) (lf 64324987412501) (lf 64324987412501)) (node (lf 8389402717) (lf 123151745351732) (lf 8389402717) (lf 8389402717)) (node (lf 16980599019) (lf 122606687289382) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618171440365453450) (lf 1080971124496269356) (lf 8707610890496253411364) (lf 8043618171440365453450)) (node (lf 8389091381) (lf 783720896249823272) (lf 8389091381) (lf 8389091381)) (node (lf 7315693605) (lf 1008911876090298432) (lf 7315693605) (lf 7315693605)) (node (lf 17249050865) (lf 111063492919370) (lf 17249050865) (lf 17249050865))) (node (node (lf 88253503491431971867082756) (lf 10939433032) (lf 8560235097389424853030) (lf 88253503491431971867082756)) (node (lf 50033081278475) (lf 1080987063388209192) (lf 50033081278475) (lf 50033081278475)) (node (lf 8389500973) (lf 9150666047623862812768) (lf 8389500973) (lf 8389500973)) (node (lf 3162419) (lf 666607517547266056) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740205152082650513412) (lf 3285391) (lf 891803990382395404) (lf 9740205152082650513412)) (node (lf 11745452175) (lf 837748701165731856) (lf 1062964968028831826) (lf 11745452175)) (node (lf 53332287348821) (lf 8264961095818015064110) (lf 53332287348821) (lf 53332287348821)) (node (lf 138554908754148) (lf 105013293285396) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10182836931262867980292) (lf 819744752848519196) (lf 6567788569145960087572) (lf 10182836931262867980292)) (node (lf 93696104730989123407757334) (lf 6863008536317934354460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553499295900) (lf 1135030259721961524) (lf 138553499295900) (lf 138553499295900)) (node (lf 139105067245805) (lf 1099000916034355242) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 778273) (lf 102265520603188) (lf 8707664933691781955620) (lf 778273)) (node (lf 532543) (lf 95662343831592) (lf 532543) (lf 532543)) (node (lf 16577798375) (lf 9150666030031676768320) (lf 16577798375) (lf 16577798375)) (node (lf 3482023) (lf 1044950569250971730) (lf 3482023) (lf 3482023))) (node (node (lf 127005875364007) (lf 119859854393428) (lf 8560181056392919564330) (lf 127005875364007)) (node (lf 892941) (lf 94563637559340) (lf 892941) (lf 892941)) (node (lf 7584211023) (lf 909832137216704520) (lf 7584211023) (lf 7584211023)) (node (lf 3522881) (lf 747672310840082440) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335431) (lf 3408207) (lf 8560181037701221892104) (lf 1335431)) (node (lf 1400875) (lf 1135043458626453624) (lf 9003001997752602951730) (lf 1400875)) (node (lf 131956429406352) (lf 9297996777246626889772) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194349) (lf 105014500835340) (lf 16175194349) (lf 16175194349))) (node (node (lf 3020136461) (lf 3539321) (lf 945857082320945164) (lf 3020136461)) (node (lf 131953073684624) (lf 9298239956233342550032) (lf 131953073684624) (lf 131953073684624)) (node (lf 121510733439179) (lf 9298167915131978907694) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528306077785) (lf 909832139095752740) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429642887) (lf 10939334696) (lf 8560117993903508357140) (lf 14429642887)) (node (lf 35737953542185) (lf 9298023790048298139676) (lf 35737953542185) (lf 35737953542185)) (node (lf 876645) (lf 9150666024534118629430) (lf 876645) (lf 876645)) (node (lf 115457138689183988937637950) (lf 909828286174543928) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 4362346525) (lf 1008906383028650038) (lf 1044925280483475492) (lf 4362346525)) (node (lf 47834058006599) (lf 102260219002920) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803303) (lf 1117012562409111624) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440925) (lf 1062972122370768988) (lf 3440925) (lf 3440925)))) (node (node (node (lf 172037) (lf 3211609) (lf 9003001974662858768392) (lf 172037)) (node (lf 129205167022219) (lf 79169669365776) (lf 1062950674377670712) (lf 129205167022219)) (node (lf 5973385299) (lf 1135001672419442732) (lf 5973385299) (lf 5973385299)) (node (lf 7718199347) (lf 115461539381260) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 774708755769425936) (lf 1062960569982205964) (lf 1187857)) (node (lf 1089971177395601554) (lf 774704901304713244) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555817045) (lf 1080966172666970164) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905641238713) (lf 1099000915631702052) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3959660571) (lf 94568939323436) (lf 1098959680724205588) (lf 3959660571)) (node (lf 138001260044443) (lf 1116978477548601372) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925283) (lf 7896134307331279798330) (lf 1925283) (lf 1925283)) (node (lf 9445859000902036996286) (lf 122608834773062) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 303139) (lf 107215269199936) (lf 828753596807315494) (lf 303139)) (node (lf 4899528713) (lf 136347495497768) (lf 4899528713) (lf 4899528713)) (node (lf 16040943819) (lf 1117010363385823316) (lf 16040943819) (lf 16040943819)) (node (lf 3375401) (lf 909801896485683208) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 828752495148040204) (lf 11208351879)) (node (lf 7315234829) (lf 819734300642934800) (lf 8707809069770579001418) (lf 7315234829)) (node (lf 1761367) (lf 9150593961442522431532) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 134148203995148) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10134659219) (lf 1080971122617221136) (lf 1099008059235991564) (lf 10134659219)) (node (lf 31339638464533) (lf 8855220867485170778140) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241820701) (lf 113255335444532) (lf 6241820701) (lf 6241820701)) (node (lf 16846315707) (lf 1098983323579875366) (lf 16846315707) (lf 16846315707))) (node (node (lf 6241361933) (lf 1135014320024813612) (lf 7748398213060121411620) (lf 6241361933)) (node (lf 4362510381) (lf 864785690750451752) (lf 4362510381) (lf 4362510381)) (node (lf 15906709733) (lf 927847081992372288) (lf 15906709733) (lf 15906709733)) (node (lf 17249018081) (lf 1004423676739420234) (lf 17249018081) (lf 17249018081))) (node (node (lf 88255274414894044026257412) (lf 123156241842248) (lf 1062940778773020710) (lf 88255274414894044026257412)) (node (lf 129206509461643) (lf 1135043453861691432) (lf 129206509461643) (lf 129206509461643)) (node (lf 139104127639725) (lf 122604673400840) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359031) (lf 6272631650169745866760) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79174032212100) (lf 3457393) (lf 1062940778772611084) (lf 79174032212100)) (node (lf 16040452239) (lf 8265006115321614434320) (lf 9003074072938827055186) (lf 16040452239)) (node (lf 66526963769431) (lf 9297996778346138517550) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 1062930883168428052) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840616371454885892) (lf 107212853280796) (lf 9002758786880050085908) (lf 83418980840616371454885892)) (node (lf 101717107859607) (lf 9150404801462079504412) (lf 101717107859607) (lf 101717107859607)) (node (lf 778327) (lf 864791188845625398) (lf 778327) (lf 778327)) (node (lf 141304224719069) (lf 1004411580500721714) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 86441664369572614215221262) (lf 5637570595) (lf 8560118002699601379364) (lf 86441664369572614215221262)) (node (lf 1581247) (lf 102258474123304) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 963883575726948424) (lf 16040911015) (lf 16040911015)) (node (lf 3293449) (lf 1098993770618060882) (lf 3293449) (lf 3293449))) (node (node (lf 1035923583015338118) (lf 131954482479188) (lf 1062942977796276266) (lf 1035923583015338118)) (node (lf 12322920488879339913230) (lf 1080958476085526572) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194343) (lf 122604674023432) (lf 16175194343) (lf 16175194343)) (node (lf 3260741) (lf 9002758780282980319240) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90119) (lf 3260743) (lf 801715506368626696) (lf 90119)) (node (lf 57727112241189) (lf 1008923977362178134) (lf 8707691962986127622194) (lf 57727112241189)) (node (lf 13893165199) (lf 819749695819005996) (lf 13893165199) (lf 13893165199)) (node (lf 16040911055) (lf 1062924286098661384) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033517067) (lf 3195253) (lf 93464394285068) (lf 5033517067)) (node (lf 11745468561) (lf 1080943082922901520) (lf 1099005860212703320) (lf 11745468561)) (node (lf 66526963769417) (lf 1080959575597318190) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130791) (lf 1004393987374891044) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 963877533110681628) (lf 7305712375291212873748) (lf 1237015)) (node (lf 9076653869361651925158) (lf 8264979100320919928860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827023) (lf 100061195862070) (lf 1827023) (lf 1827023)) (node (lf 1153060609606975708) (lf 122607492595762) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1826977) (lf 123158389325876) (lf 8560181053094384680996) (lf 1826977)) (node (lf 8657575969) (lf 117653515960360) (lf 8657575969) (lf 8657575969)) (node (lf 1908841) (lf 119852807913544) (lf 1908841) (lf 1908841)) (node (lf 3440913) (lf 127556167467096) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1597587) (lf 3195219) (lf 8560199052099731406856) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 702640712344371216) (lf 8117459206319666413624) (lf 90068884478223274941366282)) (node (lf 12470512453668972429395) (lf 8043645201829859950636) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16175177961) (lf 105015306240012) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301985295) (lf 3416479) (lf 1098979471933243404) (lf 5301985295)) (node (lf 32439284441139) (lf 819740897712603164) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003542139035) (lf 100060390408244) (lf 138003542139035) (lf 138003542139035)) (node (lf 113643749955258445950943320) (lf 1004418176631062564) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10805747849) (lf 123156241842216) (lf 9002902902068126203924) (lf 10805747849)) (node (lf 136902151184567) (lf 1008892084880998428) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892581) (lf 8043645209526441345082) (lf 1892581) (lf 1892581)) (node (lf 2105535) (lf 1062954527768805432) (lf 2105535) (lf 2105535))) (node (node (lf 1319069) (lf 107214866546746) (lf 8707908128071660404772) (lf 1319069)) (node (lf 12027736550504854511622) (lf 963875879145439272) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 136355080093924) (lf 1117024657037197384) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490079) (lf 1099005865245966440) (lf 3490079) (lf 3490079)))) (node (node (node (lf 90169886703749) (lf 3391835) (lf 747678904554258444) (lf 90169886703749)) (node (lf 8633913991695749628042) (lf 774698305577123856) (lf 8707908139066776682552) (lf 8633913991695749628042)) (node (lf 5704933397) (lf 1008900880974118956) (lf 5704933397) (lf 5704933397)) (node (lf 16577880275) (lf 14965997580) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224996691971768328) (lf 837759150552727568) (lf 1062964968028782604) (lf 1224996691971768328)) (node (lf 31339638579221) (lf 774704903452196892) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725718605909) (lf 1008911876090232884) (lf 68725718605909) (lf 68725718605909)) (node (lf 1121531563521933496) (lf 860288695038050342) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12550643867) (lf 107213927120940) (lf 9003074038853966594068) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 8265123215508996046876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 9298167921729048674362) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 1062958370959122502) (lf 8658034801) (lf 8658034801))) (node (node (lf 1368227) (lf 963875884313002048) (lf 7453376409769309945894) (lf 1368227)) (node (lf 5973286921) (lf 131948912214056) (lf 5973286921) (lf 5973286921)) (node (lf 9224444023324234301610) (lf 1135030259721961556) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195179) (lf 1098953083653816328) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 990882084149297164) (lf 7305658333200028598407)) (node (lf 129753983303844) (lf 963849490866274320) (lf 1098989367538155594) (lf 129753983303844)) (node (lf 118211661586583) (lf 819750793317351470) (lf 118211661586583) (lf 118211661586583)) (node (lf 112434676557187076642734132) (lf 860278798225293332) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14161207443) (lf 89620666974236) (lf 7453223277486374420500) (lf 14161207443)) (node (lf 7852171285) (lf 864776894657495068) (lf 7852171285) (lf 7852171285)) (node (lf 123709890977949) (lf 131948912214068) (lf 123709890977949) (lf 123709890977949)) (node (lf 2072701) (lf 891817740988891178) (lf 2072701) (lf 2072701))) (node (node (lf 990879889489084564) (lf 864786796906020910) (lf 9002776810074652622884) (lf 990879889489084564)) (node (lf 8389140509) (lf 981879282806915112) (lf 8389140509) (lf 8389140509)) (node (lf 16443547813) (lf 1116998268757901376) (lf 16443547813) (lf 16443547813)) (node (lf 9482761497348356702400) (lf 1062972121162809418) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1368103) (lf 138551552344136) (lf 9003056034351061729318) (lf 1368103)) (node (lf 8634058124478159274122) (lf 783720898799976492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416036) (lf 860280996443275272) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3244349) (lf 8117306057544056471560) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 828737104132898824) (lf 1106053)) (node (lf 31338833158153) (lf 1008926176385433690) (lf 9002902918560800620594) (lf 31338833158153)) (node (lf 15101190289) (lf 7084387488397454164012) (lf 15101190289) (lf 15101190289)) (node (lf 1974385) (lf 1099000913752653832) (lf 1974385) (lf 1974385))) (node (node (lf 13624369291) (lf 3252619) (lf 1098971775351734284) (lf 13624369291)) (node (lf 16174669969) (lf 1008885487811330064) (lf 9003074078436385194076) (lf 16174669969)) (node (lf 12691900403601495457864) (lf 963865983540953134) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16577880247) (lf 860285396368900132) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237139) (lf 1134996726765027356) (lf 8560090972305744085012) (lf 1237139)) (node (lf 1515577) (lf 864776895194464284) (lf 1515577) (lf 1515577)) (node (lf 106390194929471084095537184) (lf 1135007169977581622) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056887) (lf 1062947375842844722) (lf 1056887) (lf 1056887))) (node (node (lf 1826971) (lf 138551552344116) (lf 909817290588504100) (lf 1826971)) (node (lf 1153027620231119008) (lf 864791188308672552) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 62129453998121) (lf 138546787287112) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178773) (lf 129757338239064) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3342675) (lf 9002956938666584981512) (lf 1409359877)) (node (lf 129204361732267) (lf 9150287701274697891856) (lf 8117477220718175928376) (lf 129204361732267)) (node (lf 12470512453668972421138) (lf 9298023798844391161900) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 1974509) (lf 101161445556236) (lf 1974509) (lf 1974509))) (node (node (lf 13892722831) (lf 3506559) (lf 1044943972181000204) (lf 13892722831)) (node (lf 92487031319406406334308386) (lf 85767544438812) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 138003407790235) (lf 1080963973643681844) (lf 138003407790235) (lf 138003407790235)) (node (lf 113643749955258445145505848) (lf 990896932388569124) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 828750302433935496) (lf 138549404860456) (lf 8117513229723985657876) (lf 828750302433935496)) (node (lf 1531963) (lf 927827290783072284) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 9298023806540972556346) (lf 1876131) (lf 1876131)) (node (lf 2056383) (lf 1099000916973879352) (lf 2056383) (lf 2056383))) (node (node (lf 1319057) (lf 963877535123947578) (lf 8560054953404329705510) (lf 1319057)) (node (lf 1035945575865442498) (lf 1135012667535654952) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315742795) (lf 1008919572671791182) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 666607512983797768) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 945837291111350284) (lf 4764852231)) (node (lf 59926403964965) (lf 9297933711458680799248) (lf 9002920943954426413126) (lf 59926403964965)) (node (lf 7852466261) (lf 8265105209906579554348) (lf 7852466261) (lf 7852466261)) (node (lf 16309182643) (lf 127556167467020) (lf 16309182643) (lf 16309182643))) (node (node (lf 1319057) (lf 927831143100301328) (lf 129749620555788) (lf 1319057)) (node (lf 7852171315) (lf 9297933718055750565916) (lf 7852171315) (lf 7852171315)) (node (lf 6510321749) (lf 5637734452) (lf 6510321749) (lf 6510321749)) (node (lf 8389615707) (lf 1004418176765280294) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627467) (lf 1008900885470511148) (lf 747687704002871332) (lf 12550627467)) (node (lf 8389140539) (lf 9150666010240467468316) (lf 8389140539) (lf 8389140539)) (node (lf 7047258149) (lf 105558754000960) (lf 7047258149) (lf 7047258149)) (node (lf 8657969217) (lf 1099000917913403462) (lf 8657969217) (lf 8657969217))) (node (node (lf 29140078370853) (lf 1116998271643877440) (lf 7748542329347709157414) (lf 29140078370853)) (node (lf 6107553867) (lf 1117010363385823272) (lf 6107553867) (lf 6107553867)) (node (lf 8389533805) (lf 9150666042126304673878) (lf 8389533805) (lf 8389533805)) (node (lf 3440943) (lf 6789068426640514777096) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9740061023700435124228) (lf 3309929) (lf 765703198936973324) (lf 9740061023700435124228)) (node (lf 11142328850567594852366) (lf 7896026197850478526480) (lf 9003074068540780544074) (lf 11142328850567594852366)) (node (lf 1108007568553951382) (lf 95663149187118) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1135043461982863588) (lf 909808494965243924) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7748434236364146507923) (lf 783715955829489692) (lf 8560027921910960783380) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 1008892084880834588) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123160135155868) (lf 1135024762163740724) (lf 123160135155868) (lf 123160135155868)) (node (lf 8389566557) (lf 1044940128319766570) (lf 8389566557) (lf 8389566557))) (node (node (lf 120957017759892) (lf 1116988376039227438) (lf 801730899531415588) (lf 120957017759892)) (node (lf 8388976669) (lf 1135001672419213352) (lf 8388976669) (lf 8388976669)) (node (lf 7047274535) (lf 9298122889031309770816) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 115455096979538) (lf 3285391) (lf 3285391))) (node (node (lf 88859811084653856798556166) (lf 117653516222499) (lf 828755795830571050) (lf 88859811084653856798556166)) (node (lf 7315480589) (lf 864785690750517292) (lf 7315480589) (lf 7315480589)) (node (lf 1135037413930598572) (lf 891817738707189768) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3440961) (lf 6272640657369000624136) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3440973) (lf 9002839845076273135624) (lf 1597573)) (node (lf 10920940896786378440740) (lf 1117015865977405536) (lf 1044932977064869938) (lf 10920940896786378440740)) (node (lf 15034073232) (lf 8264979109117012951084) (lf 15034073232) (lf 15034073232)) (node (lf 1657395039200723048) (lf 105014366601228) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 24740957921293) (lf 3449251) (lf 1098976173398310924) (lf 24740957921293)) (node (lf 16174817425) (lf 9150548910053085855760) (lf 16174817425) (lf 16174817425)) (node (lf 104576584825608357357961290) (lf 1135002771931168814) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9150697582724241866934) (lf 1004403882979688484) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159251) (lf 10939170856) (lf 7748461254658811691028) (lf 12282159251)) (node (lf 35737953558569) (lf 8265006121918684200988) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101304993) (lf 8855401025763917086774) (lf 15101304993) (lf 15101304993)) (node (lf 1007727) (lf 891817741928415288) (lf 1007727) (lf 1007727))) (node (node (lf 1564815) (lf 107214598209590) (lf 8117513238520078680100) (lf 1564815)) (node (lf 696393) (lf 1116992771199516712) (lf 696393) (lf 696393)) (node (lf 108807456308923179341512744) (lf 1135024762163740744) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326229) (lf 1044956066809110620) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 1098953083654438920) (lf 2483134469)) (node (lf 102816082649227) (lf 79168327188496) (lf 9002956965054864048184) (lf 102816082649227)) (node (lf 1089988771729391762) (lf 1008900880974020652) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1990771) (lf 122608834625548) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 878287698908119056) (lf 111056580591628) (lf 13892706439)) (node (lf 133603213598867) (lf 1116978477548240924) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029609626) (lf 102260219002932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775456441) (lf 1062972118612672548) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 101165808402568) (lf 819749701120606252) (lf 990873288056700948) (lf 101165808402568)) (node (lf 102816351084699) (lf 981870486714220572) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892515) (lf 1080966172667084858) (lf 1892515) (lf 1892515)) (node (lf 1958111) (lf 1004418178912763974) (lf 1958111) (lf 1958111))) (node (node (lf 15100813457) (lf 1116994973108994106) (lf 8560090982201348735014) (lf 15100813457)) (node (lf 8486466157489704943750) (lf 119852807815208) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 981902372551442516) (lf 16846266603) (lf 16846266603)) (node (lf 3211559) (lf 801715503818178568) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 1098959680723648524) (lf 10134560903)) (node (lf 3020201997) (lf 8855220860888101011472) (lf 8707908146763358076998) (lf 3020201997)) (node (lf 6241820693) (lf 8265123224305089069100) (lf 6241820693) (lf 6241820693)) (node (lf 68727597867093) (lf 129749620613132) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570224147) (lf 981891930814890000) (lf 1098999263142838284) (lf 5570224147)) (node (lf 3825639461) (lf 783712102706954268) (lf 3825639461) (lf 3825639461)) (node (lf 6510321693) (lf 131948912115764) (lf 6510321693) (lf 6510321693)) (node (lf 16980599003) (lf 1044940128051331110) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 1116987276527599660) (lf 9002758795676143108132) (lf 1286173)) (node (lf 3959791645) (lf 94561490010152) (lf 3959791645) (lf 3959791645)) (node (lf 958565) (lf 1080969471201968192) (lf 958565) (lf 958565)) (node (lf 17249050849) (lf 111057050468426) (lf 17249050849) (lf 17249050849))) (node (node (lf 88255274414894044227608610) (lf 13086916680) (lf 9002956955159259398182) (lf 88255274414894044227608610)) (node (lf 12175328519692063694858) (lf 1117015860944044072) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 110016824881924623630630956) (lf 9298276037806919712880) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3227955) (lf 8559955857719852957704) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9740205152083120300036) (lf 3375473) (lf 909818389160312844) (lf 9740205152083120300036)) (node (lf 16040452267) (lf 864770298124697616) (lf 1098993765584666706) (lf 16040452267)) (node (lf 48934106603593) (lf 9297978763947629002798) (lf 48934106603593) (lf 48934106603593)) (node (lf 138555110105316) (lf 81370236518420) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 10182981046450943836164) (lf 837759151358033948) (lf 7748380189865518874644) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 7084369465202851627036) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 1135039055815114804) (lf 1826911) (lf 1826911)) (node (lf 139105067245789) (lf 860288695843356722) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 221199) (lf 105564055535668) (lf 9002812838871671652388) (lf 221199)) (node (lf 516155) (lf 95663149137960) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 9298239982621621616704) (lf 15638257863) (lf 15638257863)) (node (lf 3383707) (lf 1062964973599031378) (lf 3383707) (lf 3383707))) (node (node (lf 127005338427527) (lf 123156241842260) (lf 8707755008982864412714) (lf 127005338427527)) (node (lf 1495254456089526284) (lf 963864884029063212) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 7584210991) (lf 1004413776705437704) (lf 7584210991) (lf 7584210991)) (node (lf 3547567) (lf 8117315064743311228936) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3440975) (lf 8707754990291166740488) (lf 1597575)) (node (lf 32438747504683) (lf 702640709391581200) (lf 8707908135768241799218) (lf 32438747504683)) (node (lf 16107962512) (lf 864785691287486508) (lf 16107962512) (lf 16107962512)) (node (lf 16175194349) (lf 122606686879756) (lf 16175194349) (lf 16175194349))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 101160975794188) (lf 80999653353768227677749252)) (node (lf 1080969475363537040) (lf 9298275985030361579536) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 138003542139091) (lf 9150666020136072118318) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528306077753) (lf 909817291058266148) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429905047) (lf 13086818344) (lf 8707691946493453205524) (lf 14429905047)) (node (lf 66524816023605) (lf 927827290380369948) (lf 66524816023605) (lf 66524816023605)) (node (lf 942181) (lf 9298276005921082507318) (lf 942181) (lf 942181)) (node (lf 2105595) (lf 945860937456959544) (lf 2105595) (lf 2105595))) (node (node (lf 6509830173) (lf 1008913531129298998) (lf 1062939679261392932) (lf 6509830173)) (node (lf 12027736550504854519879) (lf 1135009369000722472) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 136905372803301) (lf 1135026961187029064) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359007) (lf 1098999263142862940) (lf 3359007) (lf 3359007)))) (node (node (node (lf 303109) (lf 3277145) (lf 8707908112678497615880) (lf 303109)) (node (lf 6862972516324592599178) (lf 79170474672144) (lf 1098979471933505592) (lf 6862972516324592599178)) (node (lf 64327403610195) (lf 927836086876094508) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577896691) (lf 115455096930316) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035172900632860393480) (lf 878296495001272336) (lf 1098989367538040844) (lf 10035172900632860393480)) (node (lf 1089973376418857106) (lf 6715389547731715719196) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510321755) (lf 1135009369000722484) (lf 6510321755) (lf 6510321755)) (node (lf 141303956185273) (lf 860280998456541222) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6107144219) (lf 107213927022636) (lf 8560280123490093989908) (lf 6107144219)) (node (lf 855786745484361882) (lf 1134992876326518812) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990851) (lf 1008908577555513402) (lf 1990851) (lf 1990851)) (node (lf 8658067577) (lf 990900776048754758) (lf 8658067577) (lf 8658067577))) (node (node (lf 319523) (lf 927847087293972544) (lf 8117396146029278461990) (lf 319523)) (node (lf 57730333745223) (lf 138546787188776) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943787) (lf 1008926169741606996) (lf 16040943787) (lf 16040943787)) (node (lf 3424553) (lf 74772696367112) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 891802890870751244) (lf 13355835527)) (node (lf 11611234469) (lf 864770297587728400) (lf 9002956974950468698186) (lf 11611234469)) (node (lf 48934106587207) (lf 9298167914032467279916) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434676557187077582389332) (lf 134155384815628) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10403094675) (lf 1116982327450206224) (lf 6125057704176870785044) (lf 10403094675)) (node (lf 64325255864357) (lf 9150368772665060474908) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725718556701) (lf 981897974504865844) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250203) (lf 1098969576328912934) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127537679366701088780) (lf 95668450787374) (lf 765702102512386084) (lf 85837127537679366701088780)) (node (lf 4362510365) (lf 94562832187432) (lf 4362510365) (lf 4362510365)) (node (lf 16443580645) (lf 963875879145603136) (lf 16443580645) (lf 16443580645)) (node (lf 17249018049) (lf 1044946171204460618) (lf 17249018049) (lf 17249018049))) (node (node (lf 94569074278532) (lf 123158389325896) (lf 1098969576328855590) (lf 94569074278532)) (node (lf 1053962173398212802) (lf 783720896652492844) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104396091621) (lf 860277697908342792) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424567) (lf 6567779555349635563528) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1138699) (lf 3482023) (lf 1098969576328445964) (lf 1138699)) (node (lf 96218744414351) (lf 9150449830861283524624) (lf 1044956066809086040) (lf 96218744414351)) (node (lf 66526426882121) (lf 864786790799114286) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986896951) (lf 1062972117538930708) (lf 7986896951) (lf 7986896951))) (node (node (lf 10182981059645553156100) (lf 927831143905607708) (lf 6789167512429386874900) (lf 10182981059645553156100)) (node (lf 135802102669479) (lf 7084387479601361141788) (lf 135802102669479) (lf 135802102669479)) (node (lf 778319) (lf 864791189650931766) (lf 778319) (lf 778319)) (node (lf 141304224653533) (lf 1004413779524010034) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319067) (lf 13086916660) (lf 8707691955289546227748) (lf 1319067)) (node (lf 1564859) (lf 105557411659816) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 1008919572671742024) (lf 16577781959) (lf 16577781959)) (node (lf 3326217) (lf 1098993765584724050) (lf 3326217) (lf 3326217))) (node (node (lf 1035927981061849222) (lf 136352529055828) (lf 8707908131370195288106) (lf 1035927981061849222)) (node (lf 13893198023) (lf 1135001672419278892) (lf 13893198023) (lf 13893198023)) (node (lf 16175194319) (lf 990896930509520904) (lf 16175194319) (lf 16175194319)) (node (lf 3293509) (lf 7305676339897124077576) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p37187 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c4311873ca6bb20043cbc7eb0f2d4d6e1f883f31f894d6629885330dc91dde2c18776a6af15742bc933490c71cbc39581f705051f2e241850e8f930df43b281b9071d1ee63ac87088f13068c3a684f90bee0dec051832f10a2215c455887f0f3e1f34454878910fa4d5c13880c3018a185430b821d0ade012c041802d0b62152411487cb0f92213c447877110c61ee4006852503e2042433f817d0e3a04ec3668344a6af17dc1bd80a304dd4d5627c874d0a211e3e3ea878ea6a74cd43a9873ca6a30e442838505076d4d3e35b86bf0e794d36141808b01720f8a3eac89f0fa94d2e0e2804503c504e62a286690bcd04d609a818102714d26076843a85e70de417953478ef61fea98ec375263907f60e3806504f607f29a2c2f70eed4d0e0a4814507c14d063f6933f91561f3299ec4f90a22057c429879b914e1e6a99dc1b12673045409b531b8cfa4c6a99bd2d310354cd636a86d30a894cce0e381fc8eef071c3bb533186fa0e3a997c55f0d7a168a996c6d709d21c22995c13f09354ca62fb8616a64f17dc0f48270a64b15742dc85eaa64713e40d2931d0a224c863f9885990b6216298fc379062e4c760d28388a6370de40f485f704e205e417a5317822606c41928136a62b0dfc37093138bf61cf2987c50306fe1b8c39e530b8c9e03b415e416f8c7e1514343867282db05b40bf816ea60b153c0ed53018ae2014c1d252fd835e04da97cc20525ef4a6c979c07323df1eac3bdc8a10ef5151e2a3923b0aba4c22401d17905ca48fa3c9d2f322f11dbe02680748a8f1dbc80780330a8e4c623b9c3ed213d1dae0de87a90ff221ac0ed83990cb61662365c6d90e791b1e36587210d8d151e985923f0ee61dbc80783c90a8e1fe43b588030a5a14a498245478a8e14b4294839908aa111498083e48ee71dbc807930b247e151c010909f005a0f243b9839925ce1e4c91c47738ede403c84f802d012247bc97e85470ffe1dcc3d89307247a15948bc92f584264a6a901d2d10ff11dbe3b7920323de024498c52e787e6427a901d307247a15948bc930f261648fc2a393170f621dcc3ff909f260e48f4987876f00424c2c91f854707da0fcc91692390c5e03343c98399077610641ff92248f2714b4295844525ed1dbe985923f25f24c548bc876f0a5e14b417482d32232480c02080e100511dbe985923f0a5a14a497a87a90ed620943b78041213e44641f683f308b248b491c92e707c91dbe97a87af0ede1e4c98a9179007e4be4985923f0a5e14b401480d12626446422c80faa633427c1f6922ca62703443d887730ffe1ea43b58825261648fc2a380e101c6480c919863b088a10ac1cc845d26254bd698a9179007e06f497c854703b6077497a91ef049a427a98bc1bd05ca092c0ee53158aca4c22989c52d0a4e0eec1da9224a623069c099530f8aca00fc8bc52f9a5f2427c987931122f215941fa923c90e7223c439531180b246f40df930b247e151c10382e503b54c3e02d92250092006c3d887730ffe1ea43b588030ada4c2c91f85470a5a14ac1dd83a507321174222843724654c363768664a5eb14bc293820725e94c2e2b19309a47a4c1e1fa909ea60b0f8c1fc83ff244a15b4981c04d07454c0691c849d24654bfe34a811f06114bf612a824d247a15948bc52fb819a01f297cc039213d4bde919849d08714bd68de827303f94bce12d909ea5e30064008807c83b300e40e0824d0ab60762977c12702420662976c44901aa03f2975c55905d20772974c695023e11ba973c493093a48cc31c80d508594b9607e92e38f5e4b8643a8792a5bf1acc35c873ca5bb1abc3ee88ab11214b6e36b84b4a5b315840f052d587264b5296bc1290246066296ac5c501220f8a967c6e10681037606f80dd03311ed696787b48e1b141c305840a8e171c2c38f870ca55b072c95647bb8f7620264278808a5a722ac43b480d913e2032968c76b10054b3e44f886a8f8b227c3e252cd80420412965c115033120ae3b7882a90db15b41d1476d8eda21b23ecc76f0fb120163b68804a593158495f52c7838a078a962c7410c2d4b0e31985a483bf07140ef47c781c204123dbc7b711421f1a960c89f0f691f5e3eb888f0f914afe0e281e4a57b031c95dc857257321fc3c445f18232047401445ed8be214a42f652b78236045c01452b58222043c01452b38dae052425a4d27814603123bbc06503fd1dd62fb874d09f6028c0d1851110a2215c3bb8775108a1e2443e849b01860fbc30a4d03811209d4123467781c20af205fc097017d19c633b852b0ce12e5e681831f06220c745cb4d039a4e340c1898bac9a4f0c541908b8e982b349c1ae8349182a305c25e8c129a4f4acc6938351184e12f46144d279a5212f469352b398464ac61a88d22a55f112c2219232a55b038432282bca55706040c4816aa45f0fcc1f6922ea553069c0898136a54f05140a483e4a4630fb41fa9230a54b1c9c39292a382c2058c0cc52a18306062c0b5529fa48a0b948bd529d87760f241e2901aa53706f40ec5299838e14cc15a8200a52f1c9c38f823106894a5694a82db05860b5c8bb5295a52a0b3c1729168a52b46041659208a52701740308198a25f10f4225912e9f5f4a4c7d7802d006241127d7d2931f9200dc7d75293805e00d401d8fb0a5034a4c86783f325014a4e1fa83f12195) (ReplayFast.packedGroup 6 0x15749df533d814a0312995c04303bd4c8e076864f057d4c7e007801b02091e261bf87888ed7155c3b541398ac604e23bac4bf0ee94c6e0e393b2a6270e049c55305838e4e7297cc19f26794bae1c9934c9a4f0c6c98d48b180624be23e5c7490f9522be1ba9322817f066c05f48ad86fe4fc2455c4fb27a122a61c193cc914f00cc9b948a58daa4c4a450c37b270d227e1c19394912f071c9ab488f837a4d8a43fc4fb2655216e01d92ea909f06f4982484b8ea24c7a156c1c3055907560de81d487130dd41c4426f86f609ba114c1c10451089e0e082268fef0684693451189f2144217ac37905e907c60df81f083df06fc0f7427186f609c2135c37b04d50bc61bc82f085df0de4177426d86f609b20edc1bd03b5075e0de81d6844b070411241dd837a0772159c1c305650abe0e182ae893713ec24d43fb89fe0fea24bc4fb092d1fd63fb87f48fcb1fdc3f247c38fee1f0a3c6c7f70f1905f642d817c9047216c41147eb90b6212a3c5c85b0f151ece3f587b28eff1fac3bf400d909e0032420c84f108120b6427882c90fb21fc43e482190fe20823e8c87f0fa11f0643f87c09067225c4194839912e20e2444c8a71149211e4538846902b229c40a4865915621923b8c8ab0ee121164558844906b22ac41a481b9156206a3eec8ab0fb921d643a8888907f21d441f47e990ea1fa2408c88f10211f9e44787e68f03223c3c0483d914220f242fc89f10bd1da644f8768904b227c412471d91621c72434c8ad0e39219e457871c90cb22a438e452590ca1492430c8610a49217e42f85248f4f21a429247a590ce14920bec7a702f91e8e3d2817c8f3f1e8c0be47718f3e05f2006c77100191da63b4800ca7fb0ffc1f3449989f61262230c4fd08c1118e27e846287fb13fc1fe450f89f2143a285c4f90a15143627c850ca25f114489753e983924fa29f1c50327c54f5e0d293d6a79f0dfc9e752db8a064b6a1c7c37d071d4e9628093a4a737071c9cd536d8a0a4db29c9c1c927254e3e1bf938ea73f0e549cf53458b064d129fdc1a326a94c763a8931ca6cf16cc9b34863816a218a9a1c39326854d263279348a5b3071496c52cf86fe4b3a959c4e925654f8602281de85070e0c14141e1838a0782205c507081508fe0e4823e84870724121424183920902258c50309610f9e1c983e687c30e4c1f043df87260f7a33bc1cb0ced0c1e1c0830686170e04185430d87020c32219c39508650d1e1bf834686830dfc1a0433f86fe0cfa0ffc1c703fd07ee0e381fa8403071c100424583920912681c1c91a050ae60e582b8857b072c15e443b872a10ea21ac395086907e60e381f8876b0e441da44738a0a11ca238c50508e111be282846e860b0e04182430987020c22160c1cb05810aee0e582ba857f072c15f42478392091a1dbc391076d0ece1c883b2875f0e441d743b187220ec21f1c39307c50f961c983e488730e5421c446b8a0a11aa236c50508d9146628085188973140c25c44b58a0612d2259c503096512de28184b6a54f0e4c95353d987224f829d5c32927b14e661ca9398a70307249c045438a864eaa9fcc56726954ba628292e8a617072c98552ff87024bfa0fec58303f91e863d0817ca7ab4f5487e845123bd4fde01e8398a7eb157c2d193f38a6619ba3dfc8970f7d4ece08a93b302611f7e44b87dea7e308ac19f53ef828e05920f1c1f903f6003c29381e2a7db198c9f5c3990ffe222a9d8c0d3277143de87b93b0a7d309d40448242a7cf1e5444553e58bb2177c2a253e382a24b6a9f0c0650b060eda9efc0b5016200a29eec0170a5a4afa9edc535003e4cca9ecc3810d16044c18453d789f21d442875297829e4a5a896c44f088a11648964437872a10da9eac44f08b243e287bc44508b243da9e9c55d0b4d4f460a086d1084612629e7c6d906814f3611c83408a2713e428953cb890611e45e653c98bfa17ec2a253c78702044c18253c590aa225644b8894a78713e40cf84d30a1d4f067e181591fad4efe2bc85a2a77b159413292bea17f0fac1fa90bea7771c843948702a77300f407d93b7a6ba0e6221bc64f086d306e60d8b1b16160d2c56653b58eaa178c38253b38a0a1ddc9cd869108e14ec687e844723ad4ebe74184471f014eb60d98132886f03b421b5393872617142a24c1ba72630b41a68c1aa75714d400f81fea75314040d987570a310d0e1bf8342a74f05fc0c4812ea74b06cc28c53a39f9605647d953a1834e06240b4539f81c610e29ced397273701640ff53998a06141421953978b0215f439e539584560d02158c1c305614e4e1ab83631a594e461ca80e3086d4e3e36c8342a6271d54989438f8eb20e3a9c6c395086d1df6427877ca5471cd439992a2a717044c1855389838e15e40fd52d386fa06c41c747cda5a61f329c3c0a304e10d161bf8344a70b0dfc36c8344a707051c0b553818b8a0244122537f89d6107a0f2c1c50ace07929bec54d0b314dee0e0808304494de630486050a894dde22f848ea6eb07040418228a1ab0f241de9250a17342e49ba83eb21a94dd61f490b8a6e70f249b8c54d073142e685e83f121714dbe394871f0d914db608a846ea6d705fc0c48130a6d30dfc320864506814d9e0e0808704511ffe42787fea6cb05fc0c48136a6c7035401d82e908924bac9b0d2e301f51e564278794a6bf)) (q (ReplayFast.packedGroup 6 0x378e43a87ae80ef166c742807707020df470e82d1058a54747338ec7065a04ac6f1950f172138767688c6787020e0c03b8c6706fe328c2cd8e8517d6087c75f82410b763b6412d8e1c9da301dc1c0837f19460cc475f82611db20fd470e459baa36542c76080771dba3b44733859b007a116476b863b05621f6c3ca80faaa170dfc1c082bb057251fe29592e180264b1a76bd50905aa3b02768cedd06fe0e041be94a9008a547c76092c705921584763888daa220cb203bd5212a263a14a958ed100ee04ac7338451111a153c2ac950c911b54ac03b812b1cce166ca898e850076542c07d92e10f5e0774124807707060df406682988b370dfc1c080d101a60ae476040779da20e041be952b2a263a14a9086992a16064c1bf81850706378c098803129523b0403b8ed70d7a3b742ac863b089e198c44687b303ba0924319829a80ef544c74280311da20df4a9086992a160e0c2a783cb0426213c3d887ab0efa1db403b859b017a51faa97cb85062e330aa95cec72a263a14a958211041e3b5c6f1838306fa0334a96c633054154aea85952997020e5c5c255278c864e7aa92d2bb29b9544ea8d9512aa47064c0c28130aa275484a8587270e6a547c3608193030a1584a895521aa160e041be8cd9065a3b1c18c831b16fd547e76e838106fa011496385611dae544466c832d0d3e3b1aa88c7270e6a1b02a85c72707021cd41be95091d82542ca8e8e852a363b7416a82c91cce3b1c9a5951106595476a848ec107020df416282d105a63b1c7338edd065a04ac35e8ed11bc60f2c76b551b832606149fc95198ace544e96380430261542ea848ec12a160dfc1c0837d1a422e6c1888ec7065a544c0958e6705a20b547428edd2a2f010ca8ac567258d54261bf83812a11544e6f18193030a543c74281310e4e1cd49fc934b2a231584360550f84260b4ca86ced70d7a3b72a85c37f07020a9c760950985760ae4a54852b0c8a004c73392c71dba0ba4742550787020e0ca82c05903f1540e2fb8614aa035404660834f196954061aa83611a4150f6a1e929aa8bb1934a2e54ff8366045428c872108e153f633d847f0d4d53ee2dd85e6a8bf029ca2f54f9822a04c2a7bc3c526f953d6018820f0ab20b7ca79c07523de076aa78c1530dc612d2a77c75d0d8953b605480ab005153ae3ae94e2a9d305140a1807b00f200a2a73d41907115396349830ca9c706b428c54e18ea25372a6fc1a3290153760d18512a9b71a0c08682f4a9b31ecc3d354d78ab60e62a6ac5f50c29534e38b8610a9a3534492386a12521534634e86a524952f562c58bd4a99f4e040e484b9011a0534122853b005153362c58bdca997047c23954c98cf61aaaa63c14302c949ae85c83ed07ea49aaa62c0eb01ce0662932d26507da433aa61c5d30b9e3192a60c16b2706051412254bf89aa135c2678b3ea97b0dfc0a38198a977051c1a254b9a9524a52a5bc5bb048552d60a3938ea9671914339547b83164fa41a2546d83361d0404c947a8b572194a3645a98b52149c2d554b1a576030aa57c14728f152b611583448fc70434341817d0fc60bcaa37d46f01852146428814d057152ae2b1866e83e3012c0f84851a61652ac15d478990a21e22a55c64d096952a607082b8a94f047c23854a5822a11c2a1fc395072612ca40fd43f103d528e09f8498a9431db43fd549f8dc208cc1a2549d80824e2c014549b8afe0ed2a4cc1130265525e0a484e702d5525612194938a5214e433954918ace0782a47c1df03c20044a46c5290485522e41c8854a80350041fd54898abe19caa43c87d0c2552160d3816a90a7211c4295483864a1f22a40c0a5018551fe30782a0a8fb50f41cc547b8b9e5122a3cc22b270951de2fb93270f9a1852a3ac143028a00a2674c14902d53366674839719b151ce3219390a8e3163c036861326c6031aa37d2b90f452076423881ca8db21dc30a53ed8b1e01b49f6546b828e4e123bac1410da21dd2a34c7210e521c22a33c24704cd51963ab86d90e11518e346873ca8c30f3ca2fc5f907f55176324873ca8b717e4137545983564e0aa2bc045257d51562cc94538eda1eaaa28d2a70815513e3f988590a2551362e18246a8971b5c2728708a80f066c2c7806d0c264d8ca035449814617dc9b95401a802030aa23c0a301855116398828290a3215c43e92b910a24cfc05185f72652228410680c4a88716ec12052cb8a0a4b2aa20c103020200a2a1fc83908c550f63d98800a8774aec2895439a67e1e0aa1bc6d1079e126aa1ac0a707f950ce37184b88bc317842a254318d060434231542f82260c22a09c5f5282550b6843825b23f950ae0c18191026150a62bc942780b24ccaa12c5792665508e2b281e0a843052425b541f8bea0feaa0ec06d0189506e2c183b490871e5c42146198e6211c2309c6190e22184aa0cc78b0fe5505e02192c6a82b044c1965413814a0feaa08c87d0c2d220e3fa8882a81f1da43fc540d80864e52a05d38b00f9502609f86cf08461262a03c099018d5016288940390b22202a00c81b0f054ffe2fc8270a7e315e49cd53ed818a4d8c30b53d190561ff29e6c191026d4ece95d80c4a73b01149cac561258d4af60d1809b257a14429c5c05500ae0662006c00d0f494e1e95e93fa90cf05f44335373818618549b1c78d11054d5e2ab93eca69b) (q (ReplayFast.packedGroup 6 0x31a20f6c077037e0dfc1c1837d05560d3463581ed03d61e9c3b485ad00fe091aa85c0d301e93b66124824b04b2388476c8e54a9eb002c15954f38f621e5407a53b1869e2fba763c5631d8d4d863fa889c9a8b35146a384c3161931a61c18c69268f07a45be530d8e960e227d0c36718392186294886099470dfc1c0837d194632941a68ae29e033c04a858e169f330d6c6914f87a58207ba7bbc5330a56169a7a5c39927a210aa751c0d11d453c067988f011c2201dc01f8873037e393c71e8f771dae396c1748f4b10b53b5e1bf83811dad3dde1c1837d04920a6c31482591ca93d2e22480d526c13d16224863926193d060f6822310bd3ce614a85a49e630e041bf94a89e1b18cc20f4f098b9e4dca780c37f070252a47088f01007e01dc103884f0f621e544398e3d01aa111c07d4f0186fe0e0417482bb0c8a396a77dd5431c413b9e2b685968387190c9c6407780ee54cc0e14ee3807e00cc6ef4eb58a72091a751c0d506fe0e0443982c10c8a3df2702d3470731070e03b8e0503853a660c98185269604c2730c00f257d38ce120952b047d098e1318ed89c0b071c1c0838303c5070e0e18dff8a9a156c759479f8fbe1e7a0e1c1c300ed37e629885e69beb158c336888d8a72179a3d2c37f07020384160476b862e345232ac5630e0219b20e1c1c30caa1dac4468193030a541c3d28130911b3acc75c951119b21a74754476b83861954a9a87270e6a1dac4468f411e961b04a9a8cd90d3a3ce2446c38107060df44468fa72a2207e4a83832d0092380479183bd29e9379e22c93b0911b1c9c39a888d0d820e041be832c911b0eec01f87270e6a1b0c66c95071bce01344464de79c161a7c6f6476b8ed603c4a8395228ed7070c32a95351bce1dac1de8df51cf6064c39a84711f0e334422f94731ee537d61de804d007e223610994f28ed7194c3b586552a6a3d041e48df51dce0dfc4464df5aa8e38cc1f68f309bcf54d46fa8de72aa537d6a838e009bcf194c3b5837f07020e0c1dd81f903f6541c00c8531048e379c446c3311969218629c866e8cab555432a8e8f05863a4c2e586552aaa3a3c3d282cd1cc11e962b195351d32541c6ef804d00663acc1dd856d03261cd42388ea90f4a1c04757844b07321fe496883a508be51cc75146558caa0b2c3b547a587020e0caac86748ed75554a9a8f132a963c2c3b582132a0e37a23b5c7a5007e1dac94d47a584923b641258ee28ed70eec2b187b10f561ffc3b683991cce1a6433986710c861c0478084431e111956aaa865305a60b7c77b85cb87020df444641c39bea070caaa85cb1d660b4c78545cbaaaa194c1c0837d0b963a3c164888d1d25172eaaa953507020e0c1698f0d1df51656a298594838737d4a9a86551e8a38142e58eb51bf200fc1dd856d0c76070c02682132a92553c968885f07320e8c22a844507f20f447cc8f771ec61274a9845cb9c0a0eec2b6863b03860dfc1c083830b96541c6ef804d03f207ec00c8531048e3a242d883eb0f4a3a744048dff07c5172e31d837f07020e0c2e5821303f207eca838861003214c42d882471bcd195632a95551e151956aaa954c8b9700fc0de83bb0ada076c3b587b10f561ffc3b683991cce165c32a85cb10bd37d61bf8381070637d47d0954d2aae006c16095598a6607eaaabc381070607e2aa6d53507020e0c77d8e8f1e1b3c340fc95570a6200fc1bf8383003201641238de91dc6084caa6824f2535555e1c0838303f555561bf83810706554615d82b90a66080600d8200aa970dfc1c08efb1dae3d2a7d0c37f07023e9c76b8f0a9beb37d4702cfa107ea393a6ffc3f9074537d6aa58df51bf3541c7024df587d637d4aa38df90b6255426fcc3eb1bea218431e8df89beb541c6fa4df987020e0c0fc81fb2a0e00642988df907ca12741f88dfe90c30facaaa81c310c22014a9a8381070607e40fd9507009200642988def1bea0f8c1dd83f910d95556a9a8381070615ac2b6820100b237baaa9d5071bdd5546a838de6aa97552c1099550aa9754d4aa58f459e8a54d41fa8e32aa97552caa8ceb507ea385aaa6c0332a99553e018856d078601341c1837d10021fec3bf87b30eda01cc94d8597017a0924307829eaa9b0f0c02691eeaa9700c41e1804d23de0b2c427554980620f0c026877900e9551e1bf83832a8b17140488246aa87550c0488e38aa870dfc1c182470b8a38e2aa0d1ef253554fea298596aa7b14c41f155098a960b54a84553b8a9e515442751efa3de01d2a9cd1ef253554de1fc80bd0c1e1062a84c63b2a1154d61c083830b0601941004f219e4254d47c8869f1f0d54d635286a11f4d3c867908f230d3a3caaa99c38107064e22a98c38107060f7c1f0952b8a62006410055218abe4b0aa8fc633082954761ff92d4aa3715b41cf551380b60ed2a87c34d06ce3502a86c6290bd9542634e84530cc54df601d80fa90e70dfc1c080ed0c9e0b023ebc5b90bcd175e43985d68007000c00282290fae0aca76ec2611db30dfc1c194429daf191415d4ed1869a32fa3c0c7810f593b3638086709d8f190c38086749d832b9c572834f15e53afe34e8cd89d0b00ec07d92e303b5399e1dd856d26f9319e2bb83b48b3718f406d842a80ef0dfc1c0859b1d0a01dc76082bb261652a4a8486451d9a399c6338edd0492223a70ec1dd0cc6) (ReplayFast.packedGroup 6 0x3f4ad84df783464e1a6a2c72d0e4a37dc3848df710be351472686f11cb13516778885f27c201143968501030e063c281825f1c9a0d14712816b1a8a0cc47158f2981c20afc29592c69de3217c70a4df790be566470a485f9bee560c1fa885e9db7196c6e5485f9c12394c73f8eb710be152c794485f9ca637dc73f8e091d6e56747bd95ad1de23d2476d85030a0e0f7c2d685290072217c3fc8399088a3ca69fc8fac90bf070442f824928ad38266fb8e532b9a57441fa8e7f1db63824ace8f7a9db71414283856f0ada3b6a704ce092b5a573c2a781bd0a06141c42f85ad07bd3826ad695cf006e153c3d4929b25ea0844704812b1e51217e3e2885f26ea18f431c832f1e2256ec7d64f49ab423d241df8f8e9163012c45855d19bee56b4ae683f51de1573e12d824d1de15736ac18df69ecf036c1594df79bee0fd47b355cb8ade012c10681eea5eb153c97a4f6787da3d9aadfc54f2535569e5cb86a519b1565602092fa9db73d249ec8eda9f4b1a7c66c4ea185be33626fbd5952b7e3a84acc82572b3a3a9c729854d1f4a37dc75e87fd088a18e443a95a70cc60dac32f55a78d3a3ab2750d5bf2b2a569cacc8ea0ab8f16ec12255a7ab3a140428195a7006e394c2a795c71bee20043d9929b0422084c797812b1c1d571e7298df710021eccae34df79ca6140428383ed1bee57260668416ab8f0b94ade53d78ade15b47a9ce8727b23a6a750c3ed1d4137de7a98df71ed611144535321834a1d441c4932127ad5656aca95beab8b2cac2618da2a87750ec0624f3d8a0a141c76a93d91e793d3e28285071dc24f647a755c38c1e106aadfc3ed2b7d5706a018614ab7f0fcc7ae55bd8a9e00dc0ee55bb8c8a56e607082beab6f4ab478841d78ab6075a1d1c0530ae20e8aadad3c50d5d56ce2948244a6a3016c9a855b18e5a1c9428085030e0a13b27b0c5050a0e55f2729cf611ca5569e38084ec9f4b1c04ad34f619f4a0fb47b055958a02061c0c785032b2956be1929330ab5b140c28395ab812217141f355a98c8a0afaad3c5010a0613b2ad2c8750cbd568e28285032b19568628285030a0e0ebc1d8853100320f9a9f3c0fb27ce1992acfc6450ce9516e053945aab3701140f2558b833e38dc288535da6ba03daabfc48b0ff720f43fd5411832a061c0984fa5ab06394c1fa8fa482b7056c1c44e678e9a4fec71bd4030c2d056ea0887f081fb394c2a6957f1c8e03f40ad958b2b1e399c34c8e37073220043d9959b1c36076cacf82cb1c55567e2b194b2ab37158c9a54e679c8e03f4ac7815b2b16394cabf854d1cce21bc3ff8e370731563e21e959d1c81562e729958b27f238c470d82130256377271bc03f27f2386a0adc0fd1c8e394c39287331cbe1b0434e815a8b27038c21d415b99b20b94acd40fd9c8e394c39287331c2a03f472f86c10d3a0b9c66c40fd9c2a394c72384512b3e1a6401e957f0a9a0e643fd876d1cce158c40087b30f2e568428285072b1e386c10382e31c3e03f40eb93d902b609241258e371c9a38942b687010b76164c30785e8ab3f385401e957f0a9a391c228839910021e5cacf8e14ab43141428180d101aa034c7208e2b0c9e10eaacfc5630ce219cc38086430c8a39347208e2b02b6035416680fcab3b14142819592ab37386caccc56504ca515aacbc643273156560b284eeab27038c21a55918aca563e13281e0ab1b0e549a4558b8422085470d8ddd2b13010c9de55879c6e4f6470f55858aca515aac1c5030a0e56062dc83deaaff141428383c90776377471b957d80b60ec2733c54d0a0a141c7338e3727b2387c2b7859907920ec402d8ddcaaf71d5c27594e2aaf32cfc2608b36aaef1b8c0a98344aaeb146c1cc541b80ca506aab9c4f909a2195c3e59571a78a1aaaab7c75b0d911b2e3aa86ca8f1f034c31d82d501f61e3c159556d878a1534352820b0b314a6617b9299057955ae02981eeaad315e4a9a5003849a400aab3d56705a60b547e455679f9a0ba47ef55658c4e179c29885b70b6a4d3c9e952e58aee0eca416c25725c91f6e41687daaac70b9412b81dcaac31b5c258555f8c5255762dd85eaaab709cca5b55598a6607faaabc62f0bd54b96171815925ca0772aa9c5b907c5553e1218531266555362e283e4aa97514c94d40d984e64cca040c0d901021da2aa4c4ed029213d2aa1c4ed09ea4c0e0a484b8a5db069c0b24f458ada0f0c981488b85ce3d14445879502b24bb2a9ac2f703fd54c636c870483e315bc0f8552b8ada0f0c2cc550b85ee0af2a65c5cf1b153d0608a846c9db31a54a654e498a52149c1ff83b3194700641f141d7807e07720eac231029e0cfa005c0db05960acc65181dc8007000c28f81d70f521f143ea800a80070abc00187d90f5e075271ec07707020df41038205065a04ac35e8e00837f389c165855b007e3b640ee87a90f8a06fc7a08efb1c86112c21e8e491c7a190c3d38c689e830cc49b38e391c86112c21e8e491c7a384632182ad893a4e7a005c2af055a148c0058228837f00fc2ad8ed903ba1ea40df8e211df60fac76e8e5499471f543d44c6987d639523d3c7010557158c33a41bf80ee06fc1bf8381070632a465b8c6f05563d020f6ce171e0206140c68e271c22059401f855b05963b640ee87a90f621ecc3ca80d31946542c3d3833103da38823d3c07706fe)))) (q (q (ReplayFast.packedGroup 6 0x4612af2cb612bca2d7aaf3c4590f1d57961ce8b64abc74a1c89c82d5242d57862e78bfeabbf1a7c94455dd97ea313432c8c4aabb7531421d55d9890e575eada8512abab19f435755d380b64b92308c6110d5e574644a887aab9f0fb49364c1dab9e0d841a48c1cab9f303c1aa8c2eab930fd41f59060ab63197432d8c64a4df49bc1f690dc8ef300cc1e4804b2b961de403955ad83520592ad0cb6b0baa2f6aac7c05b076555e607482bcaa0f0064121406f806201ba005c63d00151f8e27e87e2837f3c040df482d806e20b2a50c73f2941222e2a8888aa60b541c98252eb87064baaa97c44f2a5d4d462b993509e9703a47a54a6f834629ba9c3c54f270d03de2a680f68d970dfc365556d8ade55b2a30c0a728c150de0a09436a8131324a0441e3838a078a3e5c4f90f954c9e1bd9326a5eb00c497a41f1841a07c2a4bc1ad292d55ce0d9933891531b84454485b837a216aaacc0f11a894ace28192b2aa730f1c2288398aa5f155c1e38398aa1312741f254f781ba0412a53c695294d53ce2b985750e7903662bc80d8a943120cab9547f8cfa0bca9ebc22b2aed4ee60a484b4a73314d429685a0a6eb018c1d853518b6a15742a253498af60eca949c7390e62141408e847123df017c0cc51cba396443416590eaa3970b8c166916ea27f115422c913e9f4b3e9416982d1224d3e9688382e9241d3e3e7c7922105d2443a7c7c2d305a245127b8c3c9077a472a001cf6100ee3c8c7778f0b04960cc417680029ec301dc10382031e453d4e5c48b8109022e12037c2052a7201ba7a7d397252607fa7a5c18f031a3cf6a2e82be9e07141c05781989de3071c1c88583266939067f282cb200d38c61a4834d15dd2bb61a4834d15d929ee301854494df028ca5893fa915f1d4445747d98ba21d0430a4797814a17d41fe46a383721d9428c469b811e12941f245258ea61b02247c1ab26610e962fa8e6685630ba416a8e9081ef0eec9fb404f8b0e013c42f8e4701ee161c0278ef12b3a351442f854d01f60eec7158e411c36563c31e80db08be00fc7a540f78b0e013c77880fb0776351442f87d9255a0bdc723854d19be386c718958f007e08443528399294253da027c04f1bca0ac42a680fb077603dc78380d327720b44a8b8eac81ef379415880fb07761534ad195171ee23ab406a82e32771014628085072b91013e3ec8de500d20ac407d83bb0a9a00f41cc87fd107e20043cb87f925a203c4066804f08be0144a8b85252b2e3a9c78180d305a24ee2028c195030e04ca027c2b101e203ec66f83a5091e122c0048051009e1a8c34d86a501ee067c26b81950a0a061c457851110aa215c3ef92b905ea03145378a7b064a04ca79bcbc108fa2f12774d57916713b5612f83449d9f0b341718e908a4b1cb40c7864505ee0af415d801b0a491f663ec8ed49c3f54bc65447d98b0e1f6442f8e1e8fb3161c774854d01f60efc28282b107321ff443a87d91d9e3c6622f8d848fb3141428187d89dd300f401f8d451d0d000600083988fb30e549a495971d8a5424770452583f20f46139834485633ba478c854f037a03c466f85050a06141c22c93af1dc20e549a4843527323c540688021003614cc31b853905a20f9c7b583d105620bac0ff43d18fb20f442924f199dd23c6422c8ebc9e3303c4282850308b24ebc21a947f27313bf600d95589dd3111cacb84511ee1202640487b09d9714142838f5281f7161c07d93d69d930bdc19640fb81f63796078941081f73d846f28e9b01f63e3a704d53f03b503ee07d85330b0e153c7048ec905c600ec12b815929e60772764c5050a06034406a843b1e6d379607d8527282d03ee39287330b0e4d446f293752b5a3b2407d8e9b1a8a545c7a786c305c23e9207dcde526ea56b476482d70b0e4f5c6f293752b463cdcad68ec9007608442a781db0f621e5479e80d5088203ea6f2d3511d9601640ca8733054a379418481fe9bcb4d44765939b284e37947748e9b2a2e3d3c16a82a527563cf4a8b8cd90d3a3d3a774cde50a9e0b441348ecb04e63ba47c7803b049a020c0ee87a90f8a1f5411385231df937962c3958699bf161c2b5856f0ada3c648f78de526a256846a28cdf2b620b2c9ba55b18ad615bc2b691ef1bca4d44ad095ad2b623b22ad6d3512b5956862b7856d23de379478c856b1d96568466f94172a2e14ac7a782e105aa3b24ae79374ab430b4416e93752b423b228f7c069032a061c8f780f10261573e76595cd85ee0af400d9534a3df161c8f753758a0a141c9ba55b19e32161c6a282d719bd3c662b6856f1e323cf29c3c21303b53bf617582f71dfa034c1584f198ada15bc9c38f191e9d56b676595a180b254d29c3c56d0ade4e1cacb8f36ab0f04ac7785387878a4e1c2b6856f0b0e4f5c28d80d527714e1e2b6856f270e561c7a753878ada15bc2c3843f08a64e1c79b55878ada15bc2c395971e6e11049ebc85f1f1d4e1eace8ef0a6eb3bf49ec8ec49e6f14142838ecf27b23cda6f2c5050a0e37cc9ec8de49e33194c2b6856f0e4a1ccc2c386c11d7e3cf2764c5050a0e3c649ec8ec8a3df217c729856f0ada3e3e28285072b0d3dee01891ee8ef34b043bc4f49840e084c6f24e259a8a217c70d4cdf8a0a141c9eb43d385ae0b2c77c40fd90be03f21e8c5030a0e0f4c1e88cde9a8b351442f8e1527f2) (q (ReplayFast.packedGroup 6 0x468c1069150a8fb075c2ad803f28f95bf621e9198a2a7155c8d4514da2aa08348d34ff3a242111488b4fe186460c6c6014fdba29a3fcc7f48fdb04163f827f9cff30422080c7fc4ff39fe6404a8a6d14d042a08241079152a29b5bf48a6820d22f95bf6109820523815bee2a9854d234d5be62be9332adef15f413d93329fe7081c7f94779841a1de2817c459088e48da7e9d02f1fa611147ec502f88b2111c81756f5888e4662b79c63b0cc93fbe80082071fdd5bc631c8664addf11fc24289f2addb15ccb75c55d0b495ba623c8d9280df012c03756e7a01e45e410291bcac7758ec67e567bacf611fc2438bccadcb2ef49e58bb2adc72ef45d98483177146be8d7820d042645228d7d163040a46bab70cfb5049e3ec2b6fc24f20dd50b612691fea0073f148018feaa5e7093ca1645498aaa15248ce41db80624bcc0ed56dda56a04dab6dc43d089e40ba93ed6db087a113c93e56dba512111493a56b78c9e5adab6bd6d7162d1ce639c8b0f183e0d5c69056d98e561c8c38456d79a520d5c61447398e720d8c1a68c108e732b141a58b008e6f1ce439b96d5a98a10d2b69d6210b1638dab68c58b0c2d5936398857b2c9a5a4ab67c74f07115b3633e82f0ad971d3c30a5403a806184ab64d44f26395b1e1de90aead8b5b14583834b15955b161b1834d182d59969e79665271d352e11594ba9617352c1a783671615352e5a9834d1a955aae39896aaaaf30d14abc8340812706240c8809325695b0e2de840107bd49ae39c87370b7e091cb4e8089033142e685c83f324d55b06540836d14bd5afe1a9835516395af63e887e0a9934d84a6456bb8b6a179a682cccb062a341258ac4c116295ae62f28544abaf1d2433d847d2bad5ade0768438ad6b139438143a780a60e9ab59c1a32bf15ac6b58836106ce2882b58ca3106be29aab57c3ab00cd5ab61de9254ad571014a524f678c763d9ab19c72b0e6258cab54c3bb1dcd5a9e91283bb24755a961f483f321755a8e1a98d20ad4308c4049569fa48e0fd4851569d811a5a52b4dc34f16015a663398702ad0b15ec1db4d2b8c8a0af258cd685199234ac1a98b18a5ef013401892f69a2f19ec33e8d16ad2f0db46bc56958b7e091a261c4c309a6361ab49c57b075d5a460db8518ad1b149cb46568f859a48226bbcd7716320d6c695567786920d7c1b08b0c9adb35b4b3b847f08f2353ab2ec55d2cb95a36294860cad1719ec655568986be0d845a956878cfa55c2568cad106ce31c2b42d68515e20d3465e568586be0d2458456838b7a0f8ab40c9bd11fa0d7c4bc567f801e004405d567d8b7e090ab3dcbd708f62f3ab3cc08d03314a4e3918731294a4a4c28c56779ab211dc6b34d6d9ada35442428d5ea52715ec9495571890655c2b3ac3c91f7d59ce00c83b2ace35744356566f8b164a1249ec93f127a1512b36c1e929b559ae1a48b5aac4715cc2d25293ac464a4ab34c5330a721832622cc3f079e3112560cac1157a0d345f64ac186be0d24560566786120c1c08d9332accb053c1215663838e072c1835661a78a1ab2b2fc72b0e461c12434c84710d159762b985a0acb716d42f5565980624bcc97a4a7b8c0e29eab2bc73f0cae1aaa899c43d226559561b68ac2aca75914b28cc35187611e4619564fa94a563cab9564d88de11ac08e83b292a3253c4a88544ac97044c19492fcac930b9c8d0564785aa45ba24cc6d102821262629d64718ba11ec6295647890e11fc6275645ac8a11fc23b8c4aac8b310c2428c528e1f0ef48c3439d814a0e72358c58b0b222daa356c6b10e1e1ab2949d58f075e0ecca7c801b252605840825643829210e2b20c19f144555c63a4865b099e55c2b1fc65d01e6116ab1ec65b0cb22f2ab1dc1e921ed58e65f8859116ad589e238962708d558de0448242ac6b36ac6c7865b19b52076a1b881d28c158ce25c818908e558c6053839d821a0e721fec3fd192a58be32e8cd8ac5b196432b8b8487fb196432b8c6e873b0e7434183fcaae355c4285542189d25082b15c7490a2558a604c8ac4abe7008400d80baa1cb047c1864461821a1182804c7230e621b027c7cf8f21ca40248d45567aace57ca804c2d505d245ca40fcfe905a640221fec81f07f918463a38610ac4f046421c5123a2460eec89c562583120c32b11c00f076558863a68512ac3f1d3428550e59f1e43ba7d2cfa521c94a763ef82f4a1ab435494e561d8e721cdc398830d066e0662b0dc4d5189948c691890a507d6426a378c6f10dda4912b0cd03f204e0fbc7e15617a0520fb47e243a78ae20e9ab0ac153029610e2b09c03125ea0f0c02692f2ac2321ac960956aac1f047c1854f879f0e1ea2b06c4850cae1ac23d6d03f077a495a2ebc5d70f5955ae2b8956aa5bb4b74a6d560b8fba0bd2b04d26d07da4362b03d28507ea4332b02d4c50871580e92990350772407a929c3bd078e494aab3c1cd2ace3f64168900aac0300ec94d55ff80c207faafed1a707923faa8c5c32b0b5143968c590e505aa45aaafdd3230619464683583ed232157e63a495d8abef054c1a355f580ca4cca3dac56f2b961ed42cb55f3aace3fb276dc6591db5528633e94a0a53b4a7481955f1a0420eec82055ef8ba602741e790bc8f6f44fc8a241ef8f6e07baaf4d5e9078e0ee47f155ed87de0feaaf5c7ef0fbe536aaf4cfe5077a) (ReplayFast.packedGroup 6 0x9ccafa57e98b721512bf3c2651c310f5e30f873c810f13fc27d80870b660f5abf2c5310bd55f8e3ad97e18d121b023fdc3990ff61222beec4452fb95f7e9e88398afbb0e649e897db89f613f431c8426aa3713fc27e951aafb320fc24557d789f613f406a8428afab038c01457d3894210e421a868d294901ce03c92fc805b00b403957d18d32195ca45c671250d118eb10948b08c53a163ae93a4814f029c74257cfa82e149ca1357cd8086016403e57cb8cd219ac53d45e187021a2c39e45db8bb61782aa6c0912a995f1e03297c6af93167c2ce8544af8b42ac1dd90ccac53026cb14470faf8a0f2438757c78b060ecabe2cfe907763f8abe1cf8f077e3e92be0c69108e15efe29885290b4d5ef6a2e82baac6b58d4b178ccf0cb2363270ec5591c395eee80383b920095ee6bdc8a01143a196c4c757b9ac5e27fc32c897eac5f195cb1757b78c96191c39e57b58d1a1cf43258472af6715e40ff57b18c8218fc39e54c983421d2ca648388af5f159c33a57ad8db20d1aa0ec1a128394ffe05393fead931d440d296c8af571a1c3428544ad731774b5c55d189ce4e92179c1a105e5517eae8945eaf5348cc222923eaf4f044c0d9868b27560ca409995bb29dd539e194931285e7539c06242a985520bcabd2c74d29b95e8e1ed840a8f9b16343a380a326521f3499357a18d1206e41958115294a55cc099979f80825d9a353c74729ba215442b889510fa1a9cbcec7190c2d5e6e7908cd8af33008c1f257978cd21492233c46700c60ed2bcac68908e110c621884b8a7db17dc05193ecaecb5d945d95793875e5a4cbc8c57f0e795e3ea7985a0ad3314a429c969897bb58f45ee56d1aa025b42bc6d36b02cd5ab6b569036af171d7428c5789820604041c193df03320514a2056998daa5a625eeccd9179219745ee4b8b8b162e2abc3c1c705055e169c08282ace3162cb38945ea88b5114186578380be0ec2bc0c35506c2348abb5c58b0bee5daca7e56d19ab60d2469d42718bee09c43e6945f8e8e5b42742c5f928be3a14138577f898e108c93c412f822604babbec64308654ac6958977d17ea0d24609577d86ba0d2c65b52b198464ac4661577b8b161ababbcd77719820d9466d577786ba0dac6ad577588ee27fabb9c6a305455dc629385310bd15dbe3e482a2aedb094c8b1576baba2185a1cec5f507395da60c58168a7632fb49d88bfeaecf016c03e57659792162c5e357638b820f7abb0c5b70bd15b4e3a396d2abf7047ca5392e92bea57eabafc1b1071d5d7639486f70a49513e3a581a5263a121ca27575b8b3e167499a4e8590461f4a027c04f1ca503fe2ad844701aa3a1207cc0ff000a03e2bacd18b05455d5e2bb85a4aeab157429885b7269e168aba9c2612ab9562e3a6958aa4ab4a1c1e19254aea30d3c55455adaa9256b427a574f88024b52ba5c3912e955d365558baf06b62e625a8c34f16a15d2622c947cadf7163c3095539979211dc5e7402f805e54e2445c03511155ba62ad96faacbb186cb2e54358bf250d2a97c0332a5d4e1e0189386a8431b5ca10560f8d2a583aafac5832be955962ae9564a8ef0deca3b4d95ae925ba46d184751b2934566b68d1b062e0c8c2408d14ae63182c2ff829aadcb5cc4ba6831b064633f2b3dd67b2dc95d3668683171ab14d262029348addb186cb76574b8af615128acc25b22b1498686583ed24c14546105821122a146fe8df9241040e45eab74d74909065ba2ba4cd891b1a11f46c25747980e07a45f3574584321efc3f74a099412284c21189fca85b469ca1690d8a0b70974129825920b51e3e198878eae87023419b80e902a91836b4884148ae715cc3065741a25a114421e9134ae7f0164b7c515d899a135c6df5085811e12ac0aa5063a10a45741289063088a41b2842c25704964214222908eae7b41641289148ae77095c1259167040e422a93dd27b088e4512b7ad73b2dea43cab9dc44508b243a2b8cd07f20da081c86d53eb8aae00f422c93eb0ccd4bce9799718ae735b7c8a6573786322e4ab9ac48508fe36ea308c58d0c215cce242847f16695bfe0ce970c9a370c5c1918d1aac3f054c2774b4b96722c9c2428b4aab831d34ae0961e9fef3fdcb7f8213040a47822bec57d03f550163a694050c295cc65d08bbd06322e42b86d70d2d9d5cbe9b595acae5b15ccb8dc5610b495b7eb7096df2e3646bab95cba1115e2ee2b94c25721195c9e7e1820b1f655c965ae8b6d06322d62b91c4bb0e113feeb91903f04163feab91c21504124792b90d72322fe5c847f55723ae465c841018ffaae47405410291c2ae43083c1049154ae3f45fc852824d23e55b7e12d96deae3b40cc7fa82071fc95c6e12a9700adc35c6cb7056df840a5b7a979d2f322be0954832571b84aa096c7ee5719a3fa433c126919ea29b45348f291a7040a40fa8a6d14d1fd6081c7fd514d84264532b6bc57b080a1832b62d6c52dad5c5e5d48ab306c62da2b8acba116be0d8c5564b9597522e5418c8bd6ae2706940cf8aaa9f773eec1dd8fc2ae230f241de9258ae1f16442c78dc8ae1b220cb65516784ae092c837515da2ce11148ae53e3a7c6554a7fbcff71fce081c81c570ba0d2081483d51c5841e08148e257098412455ab82d7051f625c1e1288fdcae0b5c0c1268feeae073ecc1038fc2ae0341a41069058adff))) (q (ReplayFast.packedGroup 6 0x612ac56d485029227d40a389ad0da2062c09d8391072662b44a384bf2172172414889c5034a1d441a78a010bc627f4c25d84b13d2102c2f99404b15b52140a389ad04920d2c4e28297312314b429d8393312162ae4b5877513f91c3605c870cadef0b948b7411b864e1a2c1c08309060e065408d96f70e7962a63258432ab93069ca5e5191ab924642b3bc36701a13b4606896771da15b8eb7198a717ae12145e258a7890e12045e458a5890e12046b358a38ac617aac50c6d708716276c4e989f85ca3baac4ed89d21e60b3c870589d859a0b9c8bb589b96fa0d3c5c658998dfe1be439e589789063682aa9c3ff2aa56256206958eb12715fc34a9512b12317ac85c51c183d24702c47c325278d4b2633e92c8b11b4bbc0b3588b864a583ab50c14f2d412cde25f84d7099e2cda7b1c3f507da3d8a830c03f00724182c44c57f0d12544a7acc3f307da3d62c43c4d5099e2f2ac42c5b50b6e1cf2a1ec55b2879620e2b186430ce935de89e90eb05a644326a4c7530d912d466bb8b0996a22c241b38d4896a30d345a85881a32a111c875587f8ea619d2c3ec643087161ee044808b0b8d61e639887230d9161de334866b0a8950f601f943d073161d68ce869f2341577eaef9284b0731d7cc1c5873830604cac38c36d1a5d2f3e2418475179d54c63ac9530a27761c489d844f228d61c62288459251161be867843d218d61b63c090c1088a4342c35c5c3068561a62bf8689076d619e87782cd22e561968be869d230128e651d8319147153d619894f50451618e3809806b0c34c8c97f585f822a6176344846eb0b715e4c2a58598cae4922c2bc31b194958ae0d1962ab0ab044caff53b7a76e03e2872c69521c9614e24e96b6b09f06c4097577b80965deac1dd39d04cd5f6600892c6aef7082403a5629ac52291ab09c3ff26e91eee7a287bb2b9557662e084a307c9539e1ff97c6a947167cbd55449905a0a82a0cd7b708714deebec8806a68f022c20183e09f2314cc29585a09f17128cbb14f838c6616a27b6c63308313d561ff83b29e0b190c24e84389dd70b8c16591129daf108c38b94a29d831a2ca734ea989a622ba73ad4190181390e33d847f2ef5223e0cd8099289120b63af92d2856714a429c867484c7084cb0940d19d8259dcb5f8afe8017034473a8e43030a06340b2800b02b23c1476b88731f2244b41738aea8017613c7c5800b04c63bac19880d11cea390c1bf8185031a0594aec40d1b09e3e2cacc800b911e3aa44168f05007e156cc278f8b1c863e0c9a382cb04ae07743d487d50f8a020c198822900164d9c2918f6d1eaa0acc321849d01a210e27c1c3f31f05223e4478f90a68f3b747754ea38aba189c2f3488f9d52390c4168f0505a600fc1bf838304ae558c3d487c50faa223c775954507da3d52447c07706fe0cc4c1d934726f520b64398f6d105a3e44780837f07020e0ca5482bb057239d429c8021048e3bac126888e905b21cc7b68f010ab60dfc32995bb1cea3a8c223882cb0a314e421c584f87ea390aa31c50528c56136a2e82c09e131d0478448498a56179a410c3cf0da20504a1b849b109205cc41083faafab09e499955638ab2558a063c0412fa903060608173018d5e763a387ef0fe2225443e979d0d5d612e25f83cf09371444429849ab07f1b643dc41b58ebe06d4998426d8bee07a4c1f826cb093149c2998674aa0f07ec0fc85312a0d500ea0193fab08f06240b258058ebe6012c22c62f0bd94cde99b9460b0870524274816ab08301b4819560581725edcb025679847e0224b3c583fad7a0bc2c1ec323263903160f480a30bee2284a1c80c4b07718ec19882aeb0730c9cc1bc68b0d9160d63a68e372f4940be24f84329fe740bc7f956678a6214e415f9666ac5b58b45c658338b1a0862c18c5b907c906fe0df8e16b05f14f429785eeb05b41ac846c24b211960ae0e481c504cd60a612e905ca2a715348a94781887a113c864409f806e07743c0809eb04f1574c1085e6a46748cc2239118a987530c63085d51bad609629b852f0b45608e29d852d0bcd608629885290b415e1e0e49786b03f529cafa960eac631a2c184560ba8ea0592aecc2cd02b22b92aeac3ff2ba5560e02094f702c24bba899d1332276111c93a513388a244ca7a5c11307023d2aa95c11307021a547a5c73d061a0cec7a545f98bf258c2964c4870e92164418d81e92baa576444881712c153e76b5c87049ebb01149644e4d9c9a1404283952b1eba0fbc7ce862f082954aeac183f51f3914862ae86290bd110b606a84490c7210b228ec28d083107be04185210a3a146c0f782268a434a6c7c387a90a421f1411354538a9e084c97a94532a553e1e7c3929ab03b05240d684e702d1606e26388aaa9471324a515819814651bac0bc68908d520de42388368c130e0c304873cb02b06a40b558138aee0ebac08c64326d95fde27292da82a30544bfb580f81160f8ac06c1153017069c0985809a5a20e7ac03c5630bcd6016193848eb003054ca1984373001600e0a998018dc60d0a969c32b25a55ffe2238f78affb15dca895361a6c21aa2bfdc55f0cd95fa61c985632fd1532ea658d8eaff30cac15057f7829a00a2bfac5ff2c455e66bcc8544afe7064423957f1831612e2a19c15328655fbe36d86df0a895f762ab97dcafdb15d43468544afd7) (q (ReplayFast.packedGroup 6 0x2714c59840f123e234c4fe89d712d620b43a085cf24a6540c4de93630fed247ec11839508ee247c4f049db93ea11dc4ed491f8b9e247c93e49c5872a0f3c4f489ed0846173c1f690c6934f0e4c1ca89630b9e28244cac3f52169258e1c88393072a497422f924c92ab25544b1898f88f211fc4eb498b864a19da4b1c955315a2566b7789d892ab62b44aa88e1941623841af898092ab258c0ab8955137a0d7c4ac498387260e544bdc3ed24bd1e061ca878092b325fc23b968092ab055c29f8027002e1f244bc810512aa0c9415e495592aa0b8c4ac4979905a33624b1d8ad12f2055c1c9839512f627fc41689bd069a258c4d6497b82ae0e4c1ca8475142e20b44de834d12c626ca4bcc15707260e54505882d137a0d344d78963a86613ba4aec39107260e548c1845f231916ce04c8a6e810b021412685b3045125661c8839522da117c8b5495587220e54885845f220d25460c7873c929b18bc15149478d160c1a2d7c147067d10be27e84fb085d06f60de85550b5e53640ee43d587aa0334c5b83d4928718bc2f3493f85ca0b8c89e49358f4e1252490d6771da1125624a92648a87150c930491f8a7e14b433a449587d61252459c3ed219907be01b81ee8ed3274c20b83cf317e276a2a1c3e907e642da24ac3f5216d0f56296853507220f5496190d4884b097483c43d5922625e429f80270a860f544ca82bd22de0a9c4d3916f059e472c21291a087ab244c2a183d512f212543b4831d123d1da698b89bc892b244c8bc8395232a0e4c8c78979123e22cc1a48769092a22fa459c52d0a6a0e944de93db064e453c2d3820d23391da64bc838506c24c84b4089e72af6277a2a1c91307aa24844bc854305961da22a1c91312420f542a18979123e073c109820f040a24fc459923b05ee476a459c52d0a6a16942d382890ef74f6c760476992f214b429a8769039e084c102893f242e46d42d2828927b51da61c8877b2415150e29f802707220af43b4920b0a861dee3b783932422156c296853b0ef61eac1f5929b24320924aab4543840a150c8da4769859625e2212c53f004e14b400b8675296a04121eac9790a7e009c1ea82bd1c810f567f28935201e156c49089791c820e441ca8ed913b20e4c812902b203622cc29f802705ee0afc7fa832f00a622fc212842307321fe4968876907aa0e8a49ac395205625e429f802707220b1480382bd057e3b6419789d9117e108c4eb4921806600fc7f249138a5a005c96348f38ab64a6a476d203073123a6394871f0d8923968c783ed20c9238641689bc91bb44f4223927691b31ca438248d78136030245bc37906f6258a429c4bf10391f2e25e87ca8fb3068c061465d834652c4288450f89b2067c3a184752812214c28743a5874a0a2c4de450b89ca62c21d2d8b3137a271428583a5051a236432e897b131622dc4408285131625ec2fa89350fb2235c4c748b7814a12ec42c882327f6507c4c384e713051976c5e850b316614fc29684e709d60a1433a982311ba197450089fd0ba222da32ec8dd30460e4c4708a1b0cba175493748e18ba662cc45bc09b116d2376c11839512ba25544a385cf24f92366146852d002e23cc14292bf11da23a40e7852d0a760e4c2f5919091af13ac20d48d5a572215c28848d185fe07fa461c1b1064a0e3a45dc28d08350e964de89c5074a0a1428588bb013262cc4a180a512ba066c14689550bea3c2245fc393072a269ca1989da91770da41b7898e874b26f44e2850b097622ec45f828d2ebe62cc29f852d0a7614d49ee88c3128625544a88913074a163419589589187230c1b4898a9187025cc5988d11242230c49448d1812e007c29a832b064a4e640ff88c91bee0da44c348c9ae02084cb8548c3a9be4aec9fd48bf850a26f245dc50b31660a3414284e50a5a14ec1c983950bd622ec4a1894d3176251a45dc4e507260e5404b88bb142627b44fe83cf317122ee04b84e50ba622de1c990bd072a61bc4fa83cf13d1142ec59852d0a760e4c468850b11b20a3446e8285117e4f7445d88b7118613942f595ef11ad230e45f88dd0a5a14ec47285e90ba2234c1ca809d30dd22ee45f852d0a760e4c27584e70bde239446b85cf23220f3c12b90bc8a17142c14688dc8a17142c41688e08a1712ec28588b7316623442fa88bb0b1a562a410c2bd0685142e14684bb0a16230c29f8027057a62cc468839311ba17d43a688d5296a5084464882111ad2356472828506d622fa285c50b300a2382285c8c307220e5476c88d50cf611f43a488bb06420a3446e858d2b6a142a71bce370a1563060d5838e938b27144de58b187260e54ab049c5b1620a14296853b051a17aa4c1c3cf130526f64e28397137962fe273943eada7121cb6958bdb166106ac5dc3cf013262e685a843d216d62de00f801700f962d604c8df6b167182c1c883930172102ac57c183050549c69388445250562b61c883951e8162ae1ca8481090a11dc50b985f140d62463b094e2a87f0524a1f584b920a04eec58862f027627e4c5893a9304504eea42814913ea051c4d698ad11a604ec4e2984b14020d544bf584bb162612cc58862f3121612e2f18285315504eea42818b315a234cc58814913ea051c4d686d102760d3cc57984b140162c61c990b8b15f26b41a58946b09717243a881a307220e4c2f189fd097e) (ReplayFast.packedGroup 6 0x5e2c339495f922a259c0e581c9279e25941a4895e92c3093484b49318ec64cc248ac96913a625942a081cb0a5e27644af835112620a4c4b68915105a0c944b7982512c216341538673244127664af89d312ca0d4c1aa88ef318225c24b4c95f105a25a432d896e93af18cc2d149d3839607242d788ef12be4f3c1b6897092ff054c4bf49c593220d3447a46058c0a0a0a4dec32b0ce126ee3a582f290d321a4a7049b3841a084c8a749af84e60a6a4cfc61d0c565ec24ccd3cb1e6d2376c4993128fef15bc2a782070b31194601e80d526ba0e62259d12d2e8223720cbc01709661fdc29985410a0e065c3ad85ff2f625edca2e86850ca214ac99a80b7016651044cc97ef081a13b24ccc1832ed11fde259840d017202dc05780b31332101c201899f0fed24d66608d5b06aa34823fbc017065207e4195830f0306062c05089b3288250ac034807d00264e340b389351aaa2ee45428d09190a0bcc0f487110fed24d625d88af1a9e35444d78475126926ce4ee89bb120a27524d7cd4f174258ec63f49ad99aa22bc660499f8306062c4cf812b02c9269e23b8494933f06440c18017026251044cf863321a9267e4cf8a0508ee27da4cfc48108f627c24ccc191133112ce0c884b31333101cbca44b388061034259862f132f13bc85c4987841a43da370c0170dba1b84be44981925e238c03689e492d70b4c70e44b78992137c2698dd28967005c201896b130212dc39486df0db65f244c386e3017202cc123875b0d8213d4259498f86b6332a259c1910306062c25994730262545c133818b310612ca4c3c0b9065602bc14c44b7880626040c584b7081a13d24c1c19f033a066c53e49818bfe1d6c05780b7032e06440c1818b0a0e1b5c25c873d2f6e1a249c69391002601f4098497f83960724371834692d702bc05c832b12c707140e4829912bb18bc1334959897212cc36b84f492ab005c0c880b3016e04dc0638132929325241b0835f167d2526675836715d5056e3a7815a925315742f349238aae0e6248fc32b3181244e85183bb2131241e3178494920b133c45748f9a01a0eec80948e1877a0f2491443958d060e52469c5f7266e5b2a466c82328c122fe3af9330916f5b8480147f78fee50e445048ab8e561c1a451c3c923e921a695d87f6906f1a2c18547818cb60c7ca64477b8db24ed23b4d22f214114fe39487068a6b42fc937452d872a20dcc0d44978cf621a445544618e8e223a1ead1672e790e5621184608727164418d96b2872317dcac5413b8e8e5daa013c319289d007e3b1848e802f0f54c56839307220e5474289f9003e009c00b813a872b1da41ca4393872a11d423e839313fd0e96189966c87270e5423a801f120a0e5423a8392872b27cc00f88a3120d04ee0828391072a44ba00fc497072253ac00f8a07287e280c4f984bd02762664491898106260e9419588af13790e961c88395087a48d209dc9231d824f6c1d28981063a22ba00fc39129d650fc0ab813b30960e442968017072a11d45078987084624a4963801f06523b049ed83a5063a4abc91a401f92520e4400f8535072a267c0ff8313089648d48cb91d302560814816413b87220e5489783910275125e47c8497072250fc29f852d072a19cc09d8479142e28549d48a1d2f725dfa3b4c76913c611e44eb476988fe5dd2367c44f087a48da336c1a70a770594285c1890265125e23a847d13fd124e0d393ee872720b44de835f12fd0e46489877b11c2124c1c8849713f211e450b83930e0210f43c08983059e261a1c9c2a52756267c1c9839509da50cc4d982a7130d125e470847509261da21c8c8b707220e544b183ed218e117c858449391c222dc47084930cda0e5424b850b30461b3c4eb83ed30dd142e28589db079e14ec23b88cd081e274a29dc8d3081e27a224bc8e1092619b424b877b0a5a14ec1c8839320c225744a48963013a179c380855b0dce142c4ed82cb03ba1ebc43a88bf13ae11fc1dc8667249d22fe1c983950846113c92f46cf8d9e22de1fa83eb12911b3e1c8896307da0ee48584497892e19b620988cd08ee234a24bc6cf0cda62fc4ed849708ee22da24bd82308ba234c500840f138a269a249c8e10926125a45bc91f13cd125e22e84968927238404c89490336055c4aa84930ef60a941ca89db09e604fc45b89d70f021c041f5986e916f13f423f847713fe27a49d598b3132e22dc4b5810d3031124e249850b317e19b445f8477140227a4c59840d12d651b44fe495591c20e4c1ca8955092650cc28598bf0cda256445fc8bf06b6279a4acc477135a0d6c500495591c2117424b809912920f3c4ed494987220e4c1ca90a908be42d247ec3cf21692386c5689f3072e2762451c9d9090a23823bdd8ad12aa228c483877b11f2283441689bd06c2260247cc95914151dee4f9853f2af6281c2418a0b105a26f4013898106ba0d244a489af295e52d43bd82bc91472554c5684970ed262ac23a89de8ed327e423d89d6892f125c367d57b0cdb241423b88fc892f125c500847713cd125e4c7853f0a5a125c4ff866d0f0210f4b178982892f12ec1c98395092e13cc4169433137a0d3c47c449787260e54c5f89db0d9e2784209840d13da11dc2118769216a125c416884507ea113c4de88a30e8a1bca4f6c82d137a0d844bf49e1b17e276c1c89823134e))))) (q (q (q (ReplayFast.packedGroup 6 0x24261a9897691eb26c447a89089177072400e81cb279e25fc45d88f692ff072400e81cb279e0d344b2c35f12e9256e0d281a3033e23ec14888b492af135c47d4937b0562432497c19f26a9243e48e8936921b072c0e4801d279e274a47ac353130923ae47a835312e522ee1a488f0843f07140e4972922c9007600e821f049222ea00ec21f003a072c0e489d106960d8c47589b8917b07140e488bd04cd23be0e281c912b919be29785371e71087e10f801d0cde24ec4ad834f1271232e089830c8cdf00740e2852f0a7a0724133866f117b168c134862f054119be14a85e6843f087c00e89d10396072419f8147121e0d7c4c6421f803a072c0e4833f028e087c47d836111e1087e2d1801d0396072419f8147043e259433781e912fe0cbc0e281c706ce24ec13388bd11de232c82c48ef86da243447787c50f52075a486c3671276232e297853d0bce026414a88ca91df071c0e4906f26ce41da45ec0170a8214bc29e85372f3119be4c9836711e9087e48d836711cd00760e581c9003a0a4410f8911117a0d0438f866e917b007414889c2843f24344ab852f0a7a007414b82910bd2168c0e281c70392087c2e888bd03d2260210fc8ef121a14bc29e801d052e0a442f485a3038a071c0e4892f137207a410f91b104b24522477c5a3121a0074148852f0a7a0a5c2f4895711de24bc0f481c9038a071c1ea48ef839607242d782eb038a071c2e888ef1303455412591b0921b007414881cb039224342d7896511ea268c1b78936921b0074148891d121a24da4abc01d052e0a4450c895712a525960e581c703920d0419f87292c49255e0e581c906b226d42d7836f1215252e2d180a3038a072413385c928ee252c4ab891d11e9255e0d58ce89297266c48ec1cb038e623a486c9a306b22642477c5a3117a0dbc0f488f491d716bc48748bb86de0dac47788f08cdf168c2a081cb038a14bc0e3895b036220b499889570cde24cc1928659126e07a48dd82cb22ad007647588bb12b600744c0982f1219007600e801500f923ae48e88eb06de0dac47848eb91762474475836d1265247645d88ef839607242d789c2917b072c0e4891106de0d6448c85af11cd22ee14981c50a5e14f40e485e704cd168e48e85a311de259445e89b11176272c1a5894f050e0a2420d48bb91de0a2c45d491d91de24744a549db8412453a4ecc1c5038e07244ec494b9176252a4ecc96d2e0a09448d749d393a6276449c836911ed27661a8835311d5274e499897506ae23c24e1c9c3126625d41ac898c9387270c1aa836b1271270e4ad83511371252e4e188ef117a168c4b281cb038e072420d860105120a0c4a58191254212ec457830f060a271418e83491231271648b831712e5270e4e188ef038a071c0e488cb1236273414486330c5e24ec04d905b2e7641aa4e1c8ef12ca168cae149a9822a5e5245dc8ef12ca168c45d4971a1e20b1c8ba496fa386491c103917e929722f44a3893b11f60d5c4d24947928e23ac1a68938928f0d2c1b188f6921b07140e488b6920702944dd48ff83425b3a471d4871131236e4a989cd069626d2467c3230b1a056a45ec1cb03920cfc1a0818b0e565e1a2d1c8ef038e072448e85a3051a0a2430082830316233c45e88b8919f007400a88cf1276246c04d863300fa25b2467c1cb039222f44888365125e5eb41a58918917b007400a807d038a071c3178633229a0fd44b645a3917a0a1448e8965039614bc29e81c70392236c2e485e7279e55ec2d188cf11c622d448588fb11ce06842fa970d061e0c8c18b890d128e23d2471c09911960d3446348cf919e026447f45a383960724297853d0bce4f3c4b285a311fe26fc1a689a88b47072c0e4852f0a7a179c9e788e30eae071c29b85a3061e252c481896d265e1c1c28c872b315d25b60e281c712cf2324b818fb0920714bc29e85e70b921504012870109ca10e4c36890292970c3c297853d0bce17242a0802502564ea438084e5087212cc481c9fb1206270c47ec5f52dfd168e297853d0bce072c0e493cf0b92007400a807d0396071429781c70a6e3f6c2c385a3128e23f44a589cd062e26824a5c61311021e2c4a588cb11f602940cd80c292970c5c4e248fd838a071c839905d040a3ee2471c91b11ce0d3448c48dbb05622f648e853d12ca008c1f1852f0bd6238c46d89672af622f44a588eb013623f24a5c9650132066c47e8941129617d405283cf280122f645e88b5013a23f62e988fc92cf139485c48fd838a41ac0e4908c91b714f429785eb00460f8c46d89eb12a6026c2a0802513f6125485c843d09ca284421c88fc91c707140e488e311b6254c50c809b0baa60b2471c96712da072c0e4896f11c60dbc45a85af06b2231a4b7c1c50392026cc16496d92ce259445e894112b602943a094d51102208ca0f83cf129625fc49c834f12761d94ae8835b11d5247629e896500460f8c14780ad050e2474bc349678ba6173c4ad491d8a7a14bc2f5801d038a14dc0e480cd2692169424a8967123a244449585d3078e400a4b3c1c523221504297853d038e14dc0e4914d2dbe254c49e858f2c3208147b849658172182cbc3452d8d0614b24afc52f0a7a555a477c95f11dd245636b870691df24544b3897112ca0d9c477496592e224544b3896d069e25924b6c1cb039216ba4b4c5410a5e) (ReplayFast.packedGroup 6 0xa249bc1f3288924ce0d39846925b157c32186bd0ce524ae23594a70d1a0af2493d38105125512492c18300aa4ce2490c5370af215dc0338028923b063ca95491b8dae1c1248cc7310e461b0a48bc5790b49244697095a88af715ecbc84017802e61da487c0172d71243600b94a2818f005c063490b802e3e72484c0172fdd23ee00b97ec82a3005c0a848f7802e582a47ac01728e923ce00b975a91e3005cbd548ef802e5e22475c0172f95239e00b97c88bb7005c2ed48db802e5b72049c0170125231e00b8a7a918b005c9a848c1802e53a245ec01729d922ee00b94409173005c9bc48b5802e527244bc01727c9219600b93c88fcb005c44b47e3802e4d4a09cc017027105be00b816e8eeb005c99a471d802e4ada340c017256917c600b85f08053005c0144545802e151233fc63b12d519be127825b20dd18468d78fef1fb917e601c90668b5701dc759820b1d251506344956e8a7b41cc10390a2886306344a843938cfa0e4a1eac3851241046e3af811a85531d1c721410982120aa21c3c0a5283906a60d981a8866b11ec2fc4333807e23ca177c64b205d0a9e01b956284db156c8a94223864a613a039c11100e5088602192be843f0984aad414d829a10c20e9c6852f2d074600b82690b464f7a0ddcd151b2906a6b55929282fb084cb2c41718e7e5832012c3790fc5008e26e915c803b0d24b5f400d82e2003429e852f0a8214dc4a2839712790036006860f02e20714297853d0bd6174c10f824b04a241aa006c02502fa24ac00688b50396072400e93cf004614f42098411052e0f8ca1089190b460d2c4e589bf10a627220bec02502e2003445a81cb039200749e785a3004614f449c8953082610444a7894107c650844298924804b05c445a800d035200742a080250a7a03344af817309d210e40dd84eb02f906ee0b888b50396072400e93cf038a14dc46d895313f663044ec932f20c505f600b81c50a8214dc297853d003a22d400681a902e2257c0b984e92f32464406681c703920a5c319973b1fb624ec4a78945061e24120b9c16b254e42e20b8c00d0396072400e93cf05220a540e8817302e226d411089cc82e322d4066801d037650840e281c904ce172414885a3038e17dc0b8817d03a613ac3378ff707e625b20b8c5a30bee17240e581c72e1a0c3c18e817083a75c344e589c9097e50120ddc017003a22d42a0852f0a7a14dc953979909d260520b9c5a3001a0a4414a81d3139a17dc0e8817d02e607140e482670b92072c0e381bb0e9a51dc4c990e502263b0418689c7139e19e423e86108377003414888b5037600720e9c5a3044617dc0e94223801a0a540e581c9003a4f3c4da8221869226220e9c38702e6074445a801d038a072413385c903964f3c2d194772af605cc2d196cb10ee4cfc1378387034a05d41bd81cb038e26c44ce833502260c3433c85aa83a3003400e81c90522072c9e7891912360d2448b41bbaaf6272a0bec1cb038e0c3c9e38993062625da0b8d3c71389042e0d0878325724cfc3f888a10e220e22006c00d02e20034149810b02fa24441a8891682fb0034149810b0b4607140e381c9105a05f40f483d50b4607a42a081cb038a14bc0e38933054e452c1728673237505f64878351123a25ca0b8c1710b45042e08585a3001a05c613489628217007400681cb03924f3c2d181c5038e0a4c48e8939123226440f483d4801b23bc00685a30396072400e93cf118e26d448c891d13221f3441689b6801b007445a88ef318222f4006892b021624744d0410b8b46072c0e281c70a6e0a9c0f4914b05ca0b8c8dd90f5265e46dc109812b1fe10036477801d116a630445e85a3039607140e38537001a22e448e88c5054e07a48a582e523764cbc45d91b6801b168c45a801d11de06acc2188bd001a24744cd87752af62672006c5a30146007445a98c1061e0a9c1368171001a24943ba957b124d003615385a306f6072c0e281bb038e07240f493271d8646b48a587cf0fa6088c110833303a607443ef817d05e2042c08486810cfe00320b8c5a30146007445a98c1061e05c438e81e9264e5af4177471d905a24b2136c5a30bee0dec3a3867d04da2304432871d02e21f94a3f48c18b4613ec3e6892484db168c368833504da2492432c67d0e8e168c05185f706f61c74432878d10ee540c1fa80c2917b168c460898911de245c48e89730f9a25e245ac1cb039200749e788bd11ee22d40e289d311d623c4c4e88e70e02099a473c8f1069223ec0dc8968917b072c0e4801d279e22f447388c706a62302475c025002a0412473c90d03920a4400e81cb279e239a46fc757289522f605e88df11d60d341ab88bd127523be2d18269054123ae0e581c9003a4f3c46f89a5128e02f445e48e791ce25944d248e7869a242246fc5a3003a22d43ab81cb03924f3c4e9829311be0d4c4c48917123a23ac96987cd19b1237e00e81cb03924f3c46f891d1321237e00e81cb03924f3c48c89750b4600940e281c7002a07a44d5810501e6437c16590f4916b072c0e4801d279e23d445a88ef0396072400e93cf136a242c1a98988916b22d449b48bb8b1a20b446f48b5921a256c45d82910b4617dc2e4940509761d3426b84bf116a252c47348bb917624344e588ef139a07140e4895b04ce168c2fb85c912ae5012477c8ef1219)) (q (ReplayFast.packedGroup 6 0x35406b8e0f0882063c6f080810d321af4729804f19be00fca9d40d7832a061c09886532b3a37ec31c843f085603540c78de1007e035a215d59d1bf610fc21540d587720352027c18f1ca626d402744418102336421580810a021414241847919d910ae04085010a0a339423e8ce087cf09cc133430986120204280850512ad0f4e28085072a3d0c26280850707960baea8f8e528563155c4ec41f1832a061c09b41c182b22a920c7c9d1282103f6299867281af02049ab8e0e81ab0f1472989cf078e37ca040c3d301ae03f404082e32b0d020606a808101ae270c748864501fa38940e0804f133a39343d38ea71d5a110428285072afa3a9c74d8eb7077227242a9803d11d903f6040855f07a6035c35e80d5138652cc767812b1cd1035e04080d507a6270c06b8de11bd60b8c3228ddd12d2217a06bc0d701fa063c171885f1c8d063e06a8eac81fb035c07e8de51c4903f606b8e5307960204027820d19be270c2a7941101e203f40c7859910d621c496087b303e24bd417582592b6d063e10685010a0a266206bc08101aa0f4c4e186bd0abe035ca598e9081af020406b82050abe0f4c35e89c3296626fc76240d78102157c1e986bd1386035ca598f0681af02041e986bd1279020606a83d30562020475e82e31d063e54184818f0256383c06b843d078e50f21e8c43d2879063e124825904963eb477a855d2abd035e04080d51d7a0c241718e8313863c541e9872d031e081406b8ee086130b8c42f8e5e82130164ab440758062012c102807481030ac431c80d507a60b941738e650aae11140408e531d5a04ac34e8de101fa54bc75b87fd0dda5692040c0d505ca0b9c73289c31d220f4c75683090ff24b440848e870af20bdc9cd808086130f4ca97812b1bc1042606a82e51d5a0ac428380812ba63a6c1dc89c881030b9406a8de101020ac206bc2f727120f44a54408185ca00cc22289c31d22376431c81c107a60c24280850509ee386c756952f078e1fe440087fd25a220943bf883f07ce3b2c74389e3009a4ddc17b89ef1a2210ac1d08db9010201c433e80d7021202940d1879e87cf27244f042b181aa070475382e51f01070621095972b3a0ac206ac9c30e4a0354acb95a31e29035606a89c31c56140c28383f51e2256041f68efe81ab1c94396818f0a06141c328834501aa1584963801100260afcad485391cbe0f9c1f68f6a81ab1cb40c78651068a1c9439d8d45006a244472989d10e663e0477a8e0f275e03540e0808301f6503c4534911aa2e56241fa8fac8e771cb40c78651068a1c9472f87338ace2442328c7250e76394c6a286510ace097c0f046519cbe19443998e0e8ca305644e88f81275e15341e486508e77097c96c473384be4caa392c2e713a238541fa95911cfd0f4e18483d31e5e0b941738e9713ae39aa1e9c30913863be40ca873307a6013c0f3830b255a274c18489c31df21914399819507a6013c0f3830b057a004c15d85670e4a4afa1e9c195030e0f4c09947258e5a063c76a43d38abe0c244e18ef90c8a072c39d872d032a1c940c78733255a56ec1e9830a93870c2416782cd0596277c4f289c31cd5277e7418ebd13be55624f2ce25032a061c4f2939d2a312796712855f0d7a3ab44f289bf1d0d27961528733032a079c18686bd133a39347668eb70abe19cc29c85330e5a063c1a1832d265e24f4146829304823a34129833117c207a460049e1939e3a6a4efd39d1d79275e9ce8d4493731af42af94890a66275a49ec5010a0a26e44cc8bcf17ad0c261618309127a1584963801313be1cb40c781e104be0d14ad493f905b239a24efc2db061224f49ce82d91d0524f618482d91a890f4e49e94b28613277c1878195030e1ccc18481e706162782184c9df061e013c2af89d313be0c3c39d872d032a1c940c7873307a6598c184830b0c8a52ccadd893d927a15144c982390689278e753845f1d9527861e9813293bf0b5c16d8ebc93bb010408243d3861e4ab41e982c31d21276616a8de693a7274c17182d71cd5274e74b82d91cc927469ce9558939f14142839812939b57146ce49cb807a4eda4e4c45f2601269601b8e1c8563140c28282b12b1a269473949c78ab20b4cb7949c58b16163c55b4985930a2cb24e1d3f91d2d1dae191876a937f18cc9df49b98a0214144cc8bc8936f2cd423e8b3c936b079c7a4820d1bc126c623f8db893570a4c20d49a59f020ba475342b185623a0c73282d31cd10ac61588f1505a23af24d1c5390a5617aa4cec99d0a02141c20a49a184ca17aa07dc04b009a03ea4cec62f07e20fcc72c499b89064f0a4c9c3290d163b043648579284e4ccc09a92a9263d264615f830c931b135445749898c16141c1c196048b573d842d54985ad362c3a1ebc62d07ad25feafa94a6925718ec2a886ed0b62199444287c50faa53d208cc92b023211b24bcc1530dc655dc1a1894b12ef4c2ca1944cb89aa132c678497585d244124b9c6890d8925b67bd92f492d701a409a49698d7a52222d9c4d70b6525960cd809728b650e4a234963877242ba4afc6810261256e2af867492af334466a8475199d254e2ae85e892a3018c8f7494f82a61b8ca7884370685059e45a8166929702442e28242928f069c9d38164928b0afc94a4941881a103c151493d83ce4e5c2bc804e92770bfc34b4939816e) (q (ReplayFast.packedGroup 6 0x22dc979891d2f8e2874a5383c11b292476b9c891d2cf50cf639488b486030e04124902f061e0c0483b8a09067a051c21588b505fe4184826904ea0ef0e0408f869503320cf4215506ba1ca5f1ca534301870209044e885c3060140be9b28a088f27467410a8fe483770a5c2098793065a40bc0dd495192a2336419198568377418c97981bb2cf5418eb8f906304aa4562831d05d049e42023c9c0cf0c6a0a5c31980cd051e104c124832d1c662544817967b0f2648f2830d14d20bf096412e88c91f61413e5d08bb9155a135c457502f819e033499c4e339fb616ac8178e33067a3cda817cfdb0b5640ba826c70f0f5a096c784502f8a0a07ea586c34b06ca2c32816c36306de0d5c697502b848208fc2989672a04b1d54382501f86ba0da41b58b1ca0372ba426b8cd4a00729bc1e39566a0031a3ca174fff832261ca05ac183032202d409b8133008201f27f8c46508553fbe04682449fbb15742f546af8e8e1aba7e8c5570ab6154c8d54fbb88a245027d6cfbf077a42aa7cec7310e461b127b3c5772f8123ee39a819308e11f6e2e388fa8b373d9c3ed859a9f2b23c43604b1589b22c527c7c1991f0303946844f7b8dc657da7b8c9df0dc9267e2b1899f0ce93dae48894aa86030c042154f61927a4e327a7d86125d13d2e866869f21a13d2602783b49e7b008405d4f39922219cc29386969e6f27cc0fc420184020af2797c68f08553c5602e81fe9e2346048b482d521c53c267dd83c92d8d3a368bf8e8d223d3c1e81a83c925093bfe3a985e09c57077c0f0800f1c553be628281fe82334c2c08c4ef59ac212fc6b14ee7a8c61a442a24d779f1e0f14537cd7714de591c8d04ee18a7209124b1c3c512c53b561e283b9230d2a4e22c90d08bdf14ac2f74a75952629941aa8a749da306c44354e878a623a1a767d4d12bbd3b36223845921913b2e49e8ec58e4a4e32761d057088a413a75ed09f0d3a428a75bc3ed22513ab682a83eb20993a9e2bd83b29d373a6c7eb83bd22493a6e1e483bb1fa11a3e349868f0a893a5e3a982690b461ad430480169d2317042154e8d85a2481a743c5390d2d3a0e3a387491b4139fe35a86bb085527860d389e09ce746741dd91849cd73f941e4919c9cd316ec2a244698e6619da031c06308d1399604480ba8f5b1eb41e483bb203d228e73288a31ffd39961dd83bd2001397e1dd922a898736242618b209cb323c43614e53813a026c5124e4dacea4332723c9df13a617ba721c69713a5390696a84949c57149c0ff48d18b022342712cdfb0bd138764ac84ee9c371d4c3824deb9c3637ac5874e1b86ca0d8c5964e158d964c3c2764e0f8c1e3b9a6fec1a725950ade15b85449bf723c427b4df78df624426f9c9110a8937ae1b78d5a9bcf04b409281989bcb23d40cc4de18eea1c0a6eec6812621376618c8cd89b7b0b7417091a09ad753c4aa245f18be211b2244c83f0911351639a87270d8903ee07d8cd89a2b023c045885e941719f45054d11866e099a684c7330579287650e8d09216209348fb4d09849e096c8414ced8c46588a256c4ad08610e4e1c98a4299d30cf41224cdfae8a0e22085c10b070d300619e824697c31b5c0aa4a1194222fc253dc37f0dc210aa07dca7b01f52f3e12c8b3584ae433a53dc48708fe33b2537cd7705d20b4490d4a1da0be462412a915a9437314c61d8c3508fa30da50cc14f142f052c0144a158d8a1a1415e4a1397e233041a58cb494232fec23d8bf688d311a4a4d4a0f811e0f92506c55d0fad0e4e5fd8beb07262fc2505c1e906364b72085c31703d2042a504c38102260662503c1af015a0662502c3d90dbe5fc42054a038c4e28062ae975693ff112c24549fd8eae139428c49fb88ca127c250842b009e4d224fcc1b30e2b045409946e98e7e1c5437486a893ef074414149f584e6252a4f9c06100ba0662076c0ed0c9e542a4f8c633019a5d620f2c04303c9035e1c1838101ae01da4f7c08d033127b60d593ee93d70ba4ba449e98aba1f94bb049e78ac60aac159863f0c820f5c2f449e58d121b224a8cb9716f6336418c8b7e809f013c4a8457b809e15ea0b3c04f02cd0f5e02783d6933f013c4cf49e3809e5ef24f0c04f3119277e027988493b3013ca0c49d7809e57224e9c04f313127460279678939f013cc264609809e18224e1c04f1e9526fe0279582936b013cb6a499d809e5ed24ccc04f1e7925a6027978e91df013c477493d809e5eda488c04f2f6122d60279792914b013ca054871809e5d522f0c04f0bc121ae02794f690bf013c97747e3809e3d3a3cfc04f29e51cf6027935e8d97013c365473b809e5592399c04f28b91cb602794bc8e4b013ca624651809e22d22ccc04f2715141e02788a48a0b013c9cb4503809e4c12280c04f269d13de02787e289d3013c96f4441809e4c5221fc04f25ad037602780dc8857013c39e4199809e06621e9c14909d25212184c1a7274204ca175c04f2f6e576a0f8c8f10d89076e0278951076506563ae97e0814f07a4053418f864635aa028c15904ae027a027c051009d061e299852b0b4903ee66a847d19a1035e68481e91909020623d8dbc809f013c04040d58f561db4773408181aa37f40c78ead0a02141c17580810a02141c66f80fb04264e1c2a781db0f5602f43b695c30b2d03566fe83d30792394a027c1f10612) (ReplayFast.packedGroup 6 0x2341234f71b14e2ecc2418bbc9dcf14246ca80818902121c0404e1595d233041b38cda98bb1c944ec48979876307c18c8c048bbf177c3aa88970eea518a19ac335183d315e773842a989f2b3c8a44c21983a4ec2567cacf2caa30ba503d855035e27cc503933298131c3c1718e9a932730dcb648c1e919b0ee47d2485391e23e5437a842a88270c840978c2c8823023c1f0429793e64cca14ad0b5188d0a3e0a48f70829f07a45f54079829e0a5414b807916ba0a3c2088c3f16ae051cb35428f829e0a5403c828f22591046550835f16ad0a3e14a8079029e0a5c5ae8b59051e2d542088b6116ae0d241888b5b263a25e43f988cd16cd01e62098078866b2b141af8bf080f3264c0a78295052e01e46048335185230b45f7832110a62b0c60f85911882308a429c28f052a053c14b8be3082230fc6108149028e309c4298c0e9327053c14a828f052e01e46048335185230b43a48bef06422f8c60181e9189e1f3c4c94c4f8cfa1f7c44a82f1059e1aaa620c7490cb659844cd4c3f835e032c5044993a7fe45623e9c35b181d0cd614a814f00f20a5c6148c1f0eb60a3c5f189930822300c61081e9066a4ffc61287d31352208c1cd943498130a5414b814f00f230a460f848118450956488948880f301e40a78295181204bc12a96c922b9305e504868f1385095603c812f181206bc14a814f04aa5b240898bfb0692310460b4c0980f20a540a78be998ae2fa461b848518b92fa62408483187504be18e832319b103261a68fa080f318cc0a7829500f24574064875b051e264c5f440c98192456c064835f158e120456240c9a2ca2fc203cc75b035e01e4064825506524eac345812f0d8604043128e152b510956208828f052a053c12a8be9ad920c7418b8bea84ab2fec1a48c1712f20952064c14f052a1d6c03c8411035e0a3cb2580c9061e0c7499c8a10819303248b28349187e2fa46238c17181211dc0a390bf189d30fe240931d268230fa064cc3717ca3014618931d03d2453a03cc1af019201e28b2cbfb09022fd28b0c6d92049457eb648c5c9c2b38549c1515d97f6456e1af8acaa2b310446104ac995920d9c62a49b3ae3a26cc8ed820523393dc60c68431028e3dc28a9cc3d06ce2b12567c36106be2b3a604c38100ee07a46044c3f97ce30fcba393fe8fb71ca43ed514fa6824ffa8a4cbef17fe0d9c55e5141a672286a896c41316d144a603b91290412080c6ef4fe19fc230b418b8c0ca25301dc6f682051d25442e8bc923b0426403a883c20f04063fd2880d4f1086e3dea87bc1e703f6141603b850498af30cc6258487188d110629885390d2e1102620c0cb0e5909565f48b691812310412a8c56a17f032c6fe50bd8af63d2285bc75b0c461adc53d497f92fe439285ac4cf2c35419e833825122c1422612b824b211142c680f8ae706ca2bca857c35715cd2326b8291af04a22322572c437096523de19d80e9058123061a5836315c918b62ef85d90c5a18a44788e590dea0f5a0f6c345029634241a041bf837e07b203dc07b210e092c832407b84a2095c8af4079801a01e403d88c111ee05ac095812125461b22427d0112482084c8bd45958b2a213a855c4d7099e2aba840d3392cf517be29c85ee829f18bc0a7499d933a5f042a25077807e4172837c03d20891a4634885848a7b14f482e4b9786fe06624a8cb9712a140b600680170e0940ae32b8ba4956f2adc553831915552d2625e8b489c7b003c00c948d257d2f3ec16825104ae459259acbcf20c92c761299080961b149c9f94a138d0200a406e8132867b40b45868aff06b22c72158d10123d60ac49004241966a467a0ddc2572149053e12086330376053c345875b0492033414b8625067a07842b383290d8524765d096c917710cf63ad85e104920cf4bbc86d914260d441ae8d20867b22dc82d942d07964bca120c1bb029e1d6c124828f0c4a17842e1824106724eaa12ac3cf014d053e124814f03c2159c12a863303761d6c3608729052e1c14bbc4255829e18cc06682490376104448e825529220cf248ec28f0492523a0a7c1bb0eb6104c208814f051e033431982970c4a033c83788b71c7a418c81586b5123a0034b9c81e703f607e403b8531001e00644f9842b07c6257c85c81610dee13d2815c6c10d0e07ecb9c8ba1177222bc4c684bb27762efa71ed08d1c672e045d0831117210cf63ad86c10e6a0cf20a7c1bb08220334319828f052e1894067814f04921d6c48e8e3320ee4b548158e7f2a4638f48c8502b8eb62474360868703f6418248ecb8106ba2e820a7c0cd0c66033c31280cb051e06ec3ad841120560dfc48e814f21553e3e1bf83371f1d40ae124902b2099053e1248e7f0b86090c120814f03324b2c9ba904ca1570334319841103761d6c36097e30d0e0ebc82650a9a0b650b2846c215041e5db4a165083976a2ecc23a8bb8a0ef09242e19061048600640fc506f916e0f1c979433d8eb61b04bf1833c923b1b249b787350d1222d482641bb8492033406580cf037624740ef804526d6282248ec1bb052e0cb448e4fb584ba094c83b8fb5041a41ba83bc25d04a6422a730c3af0762149c730491d8492033448e502f84ba09448f942559e12228c12a87ac923b4f8409a43019e1209743d641bb819a1044209828f019618cc14b86250c6a033c0dd83011412)))) (q (q (ReplayFast.packedGroup 6 0x421e8438253219d1e4e88587930422507a7f2cfe50786461258ec0b90505082658e9727042a082483d5063a11a418a302c2390c0951061399506a87f10ac2bd8696860f1a3c1835401a8020a720dad42d0ebe06d499898af053950e6b90943904ba3ec41049058a873080c107825b1f6501c60198070a86b15342a99246a05f113c2289120963b428c7dc820d20e5199e8178b1d214906ee33381bb22fd50b6151829901960a0a244c7fd0d3a1222333c25930511986333851f0cc1508614695f49d7b3af4853541f841e40caa0ec3df24615066c6082a2a823158c4d18672a81f56e494a510784ee59f24edd10713b5502e2fb91f4a81347148c0508da11a22daa02c9f328494f7635c86b327b950060da8298a7e7190437b895aa7cb506c9efd2e90eee11ac23685812bfd40361e383b920194f7627b891112b54f6e1be8383053117a6894855f0d721accb1185a5085615e42f49720a797607c0fc95f503f60474be049db93b63f929e4c0e906894eee16b82db234149368c182bea33f18cc15150df8ba65682696c6330d8d2d464e782c10a565aea58dd05902b2437a50bc341068608dc50b4b0b9c622d44585858d16352d2659c8d63069a34fa25bc4b709a22d2265dccbb069e33d258dcb1b1a5a0d6c6bc51979292465c661429ba792356c1b68b0e85330a6403c829aa0f31aec48893ba911741e48cf919521d646844459064a1f3095c86c4ab58a722ad25ebcd590b1a355a5eacbd517ad3e6687c924d1f3235a29e4c36106be2cb29dbd3b7076935ce6c488af1a9d34a669483551ae549cea8096d119b547466698cc118da335c4698ccc9b3f12f42688d9e966b353c6c7836716410906120825d16692c2e7188b510b1a2c2a00ec01d07aa348a87cd50f249938262a782070ade382283cd079040e4a1c9399285219a222c89c5079a3be47448ee90f9111641e2302c1d10c094f0e4ef8928a0b7008c59c4bcfa0b62f3a9ddc6e51cfd4ade2ee92b696372c2c58d53b7a6b215ea9d8c6fb0dea3cba9d7d7312d094e9e2dc869a82a3054425c53a185c6075a9ccc5391f41460e0729182a72f1cd439386c8a71747dc9284e739daa39ca9c3c75d0eae19c29bcc75d306d48be293853330fd44fe28294268d871cd439386c2a137464416e8eac919b23345374769a45e1da41f4909a975744fc5d5525196be57945b686b124a14dde8dc96a69d6f2d7c61d858d18713ab675683f51d6d17a62b189df0dea17a29b3c54f28aa4a6a9afc5bd07bd4d765bf96c917114d5e66a96c9198112b62568c5ca6ab1d4c3cf53539a5619145cbc0e901ca2e5c15d4b8b99b22e2c5c0858d19ad2e2e2c88b8aa6a35d7433a534f8b7a0f929a0d33d26c6535299bc7530d854cd600b84f09d23010c9ca94170ace1b1a2dec5bd1d214c9ec3e985c8fef1fdc2a7954aa63b0accc0353158bc23be2988c1d31172214a982c36f06c6332a914c5c30b7e39fa6fcc2e91d7d26762938df88c3318644ce51b9878a0ee49144e598bca3962838d07107ea46e2977c4d7165948de9498928a27f164491b8d74975748dc5d547b78f6e44fc22b928ca5c31d4c72c52dfa5263f728a9d153183d4b761ff953d2b1d4b5e3ae86c0a5a71d4c38348fb91f6315a797c3811e5d4ade2f28852a56b5a0c1f183e10dbe39fa957d38d09654a8e2da8fdc9d6b0cdc75a82c08d271a4ca1352938a6214a42d25277a2721164943506f807241ba937c1471f414996394871f0d81497e92f9544a4c710542059261aa9a600caa2525fb00656aa221c44324ed2e765ce8ba5069e2f2a929cba517960d9c557524f86ce3482429c75310a549365818b3f069e2c4255ac52b0bd127164e28b4f0b222ad291bc58f0b162eb291ac5272fc9212629c8848a4330b8c165910e916722cc9314a7b8eb629ea028c2e300a1407e26f963e9323044c4c8492b859e24aa3c0c4790f0125560c189549f031b4cc5041ef849a07ba477c1a711dd2b062e995e0918323045604acfa03e2b3a460c35d11813ca60c98f80940b011479446038c0628124cdc749133523de01f94d68db7193447b414d8db60532908c00d0a8914160f38504a40f160421551f7819a26ca8fac4d72b1547ce07597d2a3631a54afd4871834e5e322dac5b510e11ed610687b49b8f52fc6e38b3895930b8c1729120856f2b24612414b82960ada7ddc44b1f751dae3b58cff0636359a7ddc44f1f75445e21e8451222d46be8d791b106c20d9c577517185ca0b3c8b851ef801a22ec97651d3ad2e2c6a8dac019266546c6663836d162d46be5a68d7306be33d28d6c949232f35a41b68b108c9f193cb0a9322a31f4e4425c518d97925cdc5d251899bf6005c6a242b7801a0adc1a2518381d206624d8c9b11b8945d679383f51c5922f600688bca2df2ab45df836717412bde58d831b15ed45b61fa90149c6345bc8b64b07960e38c466383531a5138c6718835f19752c1e58b8e31160d45beba68367069a2e7a8b6cab92ea22aaa6e3c4dd09c2371a8b5d2532c2d459e1a68d34a2cb5f0c537515d8e16246c277515b8e7e196435440d781ae2ee28acd8a51ab2120c6a742b784660adc1a1498f931e32ca8a7c9491985452600e98709a770d3469d512d9236055285fcba118fe07a467e4fbda0523ef41f58fc4a0530fd41f69028991332240f48d0c9f43) (q (ReplayFast.packedGroup 6 0xade9f081ba8477460c15e40b58f922532013c34700e601e401380b5056e1b1c2b1936f30f208ec5ca800d0ae2214c3a985bb23b90ade11d8299056e0d1c97e81152cf6044c11d861912a2151a30cc34700f2009c5ca862d26ca40d42f58531140d167e08a8c570c321cc4c08974a8ae3009c1a380790bd90d1e11d83470545148611b938488c72a941b18b7e868f18bc013423b804e1d7c0d8838f0bd9009e2908463034e04dc0888135020618b45ca93651bfa4aa41a380b5001a236c01386c730f24dbc2cf92ad28e60d0c14c942d0476533c0b584ed1a9219ac34391888a932d74b358b56804f148409a802708c5148623198c1026a4f843168b9526ca37f415b882d0ce259ec1208b572776200a26ccb93174a0c445c24463816a118cc3c84d90a4204d4363964b255a01cc9b78347172a0adc9b283430a9250b498a87531c6115269b28135016a118c36384d92c964ab49b7834325fa0454a399381097215243a984ef0e11152626c80b508c614849b2936f026a1b1cb2592ad06860adc7184521905a118a26cc463068e35c2231c347016a0adc231852109b20a8cb9892fd035e50b40898777210222dc15b8e1c89b3118c26c452188c60d1c05a82b709b20a8c03992fd035e045429090811c3a4942290d3d9275e50b226cc2b726ca06c4998838f0e3e0d1470e8aa116de0d6c5ad4463868e0adc09a846305464bf408993e10a41118e1a380b5056e04d40d8931726760e3c09b9441020e42049f0824116d22db45b58aa116b22d945af8b6f0d62067c33e84d92066467494291db2b16118c019804d0a9215c42fb8f86884b3d242054347868e069c09b8111001a04d408188db0c5a2e549b28dfd255224c42ff80b5003e05ac14c84250d8e4dbc3ad956f262a4ab4a398a170d0e0a0c11d94cf205a13b2212c347003e04d4013d3e10c5a2e549b28dfd25520adc4868026868f24c42ff80b5056e04d49b2842520c61b1c9b7875b2b3617849568347105a2f3c5508b5d069a2d6a831c425056e1d7c70e8b6916da2d745af944f1c6f0c7c5ab4e1dadc6421a212c0b5026a4d943af829904e6109476086c7255a1b1cab7868928e64dbc1a193810972265a212c75f053209cc1348079016a0adc09a84252c1e59ec9f0824114662a845af80991c99109615b8027016a0adcb7184249887018c205493180f2105a45bd0d516bd148629080269043387485c402796d22db45ae8b59004e2d7a3afc1b1126102d605a86331f0615746b8964b00e65ecc3169035280102d641086331f0604d47ae8587172a18b415b9365188638dcb25807325fa06bcbd981152282518405a82830ebe123c45b8b6916d62a84a058b549c6f18b4151829d0362182c09b985b0505310e83192fd022a18cc2c382b718862da45b28b6b16c22d8c3a685f5099e11d471b4c43826a20847ae8bce916f4bcc84192f3116e0f0450e4821a6ca2e5483181af188651843198f832282061c31692fd021e592ca8f840b2a9a4e043718820a0c718cc7b8cf831ae320b41514bcd9ae22f3423b8bc49ae311ec2408bc0988718cc08a933b25fa0a8a5cac185032604da51cc1f3053128465b68b59062a2d5a486d67b04811e4e5de8b91062a2e02316c183279917a651c8a408a4309040dd8f7117290ade6b893db026a4d94a3182990a421b1cc3c936f2b363f6c139859f056e0d1439c85e9054601cc50393150ea65dc22f4c00d0c5a0cf42f4459fa6ca4aa40d381370fc648bcaff42b7a8c60a6429081351ae21b1cacd8fdb04e61e4c9b7987927b64d942cf82a32c9601cc97e92ad262a04541a38753067a1ce4b62847b056d167ea3182990a4204d46b886c72b363f6c13981e726de61e49b2875b2ade178434492ad068e418c2cf85e9aade1a243c996c50b3b120423d8c428a4335c49ed81351eba16742e4855d0c5217a494985a511d24d54290459da8c64f6c9b294550b39167e60f8c37180a30d418b95eb1095167609a9463053200346b893db26ca02d413a82771422069c6fe8103026e5184340823b0122102c20a875b0b3e167448693dd0d8902d605a8079228206d205ac299054602d4a3a4a11a8ee04d49ed8d7128c63b047ae89db26ca467c03c92fd035e061c08a810f28c20af4508945b290f307c1af8ac4a8ef04d47ae9438a8eb188c1415463905a35c2a30c5771e91516eaf4900d078e0b14bdd51419f3a157cb114d71826a4f849b293db28b635c48a08079246a281a8a0d141129a35c2a2bc12f1ab20c846604d719f061e4c5f491410532516c1398f8320c5346eb72876b0902121468d8d70a2833e0c09a81b1262e04dc498945b288257fc293946128ae4502a30c38f2ee145063c990632281516e7c1945b026951762278d8ca897512c7dc545ba7c23f6aa2ac579140e467a209c12f08262fba7d9d1910406083c1fa8fb2847708ec141544ba146084c82e4c0d86420c4c606544789ea42e2a1cd439037551165b496c916b9507e305870d01725e129d9c0a3276547f6b4f820922da0fd410691c2a3bb4c54a1651858f3e15124edc9db2dcd433ea5b807aa06b5574b2d82828ef3027404d8a1e884b1de42129185079247f23bcd285206a433c8ee809b0ef110962a99185084a47f42e987b4a3fb09747df518584ba4332885c60b1639423634483b4a10f421c12e825123f9) (ReplayFast.packedGroup 6 0x3b548a091531b194626b5b93d7264545c61ea898f01a139d66618a6519ce2bac47f80991ce945b687782e7235145ae42484f32aee0aea8a9d7190d3a41a28a0c3ed02b2439a67dc2e305ca415c1f6912a96a30df45a889ed2aee13ca63ec3ed23252e7e63e8b9f03d233ea898d171234a0b2c90e5105a20a0b3cb7b5105a4360b2c8d04b978e521cc439a8c56941f16e450749b1972e0af2040c0811361437e49f88e4a11b033420f5087a2161ddc3865083999e33544828cc095cb2b94c4e508198de2e146738ca90f9a2992831cb3d16762bec56b8a270f9a2aba828c57b0a8941368048d09313938de1f683f524d9104e2098e36932b111c1f5899497c307ec28286d903ce01dc0fd81f91e6e141400c801b17c10856107821523453a3e16182d71d1d40d65be8aa5069a2dfa20bc70f082e0b5cc4d4fe1a4f6116422291309fab5c44af84ecd811a33a2761c909097135e61d888e097bb2f74b168cd89a0b34146bc4af79d9a3b0a55bcaf7156d1dae3b5918c9f872aac04c8a3a95ef2bdc191831715f93ece1f590ba9f0f1a8435290da831f18bc0c74f678532189414146658baa199271bcb5d1c6e2db27aec7750e093a86027819903b602cc0144c0d809e0664044802893df02244f74a119422303466c831b17d5394e07089989c9b0ed47a4801902a9328e1d783b10a62328a6f5ce4d078e0f147e148f99bd6454a470c8e111f138c672996289a37346c8074e1d8d0e423270ac403033137f674982cb1ded1bc6378924b0dde490a1a3c339068d29eec0184ec823b1d6c0068a7b133102de08e80b69b8b3f5422c903695272a4c8284d1b877a489205bc0b72d5d288eb5896c11445346614d8e14986b022c0cc436f96ae0dbc5c64bcd979a0fcc1fa9242979b42941f890a097272b0c04c8a44972352ecabb9762948f14ac95f4a07859e0b9c88249418e52161247dcba526422f1220bcb7f17320d545d7436f86de2a920c7c4170c66009c14482932bea23ec5238a07148e18cc20b8027051223ec14981e700ee4d943168941031d291e9848633082e009c14495f526ee23ec9e581e700ee4d943168d95128306cc5048f3691f71d6cc3c936f0bc243da3dac2892be9105e31980270526105c3ad93970d8e61e49b786c90bc21a243da813527f23f6c47d840d116a38cc86a86330d8e04d49fc8e730eb61b24344987926de178426c847705ae2e1a47dc6330d8e1d6c3648689026a51cc9b298790d0e4dbc2f09397056e38cc86a88b507fe3d2425c81a7132d1ed620b875b0c6661e4364868926de1784363802705260a2403c930923fa1ed409a92ad056e10347428ba116ea28f45da8b9106ea028c0d084fd021a23ec556957b09ce0acca0e48fb813251bc09f813d176e600c5cd4417804e0a4c319841711f655cc9b2862d0366103450481372dca4dd486a890d9ada24348c684852a7124363b58317064611dc68c48fba6121ed48fe8bbd176655cc23c8bb4882f009c149863300f223ec48684171282281e86a81b492830ffc24a490d804e0a4c144818e91f718cc98491fd2dc5214e80a91c3041a491a3dac3c5078e404a2ebc5770aea3d9cb13846b11f6060424f85188b131b3cbd44571927a10ca15bcbcd210506d6a2b8ba117020c7c5de418fadc6346cc0f8d951dce35b40c7832308ee37120c7c18f1b9902b62eb929a804f009c15b80ad0eba186442940ad8ae216a415b81b5004e4f6c3e4976f053206dc056957326ca04d409b8a092b0a17b43ab89412d224dd437c87e3121915c631782b78b120adc0da802727b655cc9b281350c5a06cc50485710546281c3ae86c730f24dbc207959b0fc61ed4a164a078ae218b49b28027036628240da8a07142f3f84b924a078b1215c41518027036604dcab982b7036a103c9ba93771d6e5a7a486cfdb27162d7c5b6847f16c922de2c78c608b13009c15b8761036a4f6cab99365026a18b40d98a09081a18943e482990b121b1c9b7959b0fc60a0c3dacfdb25aa24345af4589804e06d415b81b30c5a4d945048137081a55cc9ba87c90b125b94b2290d48b13009c0da82b7036618b49b28a09026e1034ab993750f920a6413480790c1e22dc9bb8b5f1876291c60f8c05186a1d2c0d0969f071216243da95ea916f45b47dc42b7804e3e0c3ae81b527b615c43199293054645040db840f01965a4445b92312ae64d9409a8a0900e651847ae97b3056e580c7d9890d96ca269c5b148b78eba4f6c96a83e307be50b400c84a326290ade15b8b5e90071a8475042b79f665c820dac1b5004e0adc3ae880310a71b1c3e4862f05465a4438085ec900706d430cc55d0c524a4c2f541b5836a0adc36381352b364e5c01381b30eba4de49b2936f0fc63f6c36486870d123d2482685711c6606ea0dac2b7004e18cc8a0862d26ca06cc504813702225ecc5ca957328c204d47ae8e850eba20b40da82a3081e50e40dd92d50c3223a438290df22d638ca30cd3f309d115c63e4802688c7027404d8a26868f170c37242b7a6ca2e5401381b30c5a06640888a09026a03743e482991f060d1c15b85ed13461d5cabd85190df21c0477c90350aca3f6c23182bd25290ade01387c9068e0a8c31681b326ca2e540cc9573081e0ada1a3c0270c5e4d945ca81b30c5a06643e49573081a0ade9ba8f83141204d415b83012dc9))) (q (ReplayFast.packedGroup 6 0xa847be80cf163230fe61f811302c204c258cc3810976003413085c909ea13bc2f285dd0df21bfcabb868f08561b045838b190be63b9cae0505b8aba16a467692930d16274c2f35023850e107a7f8c16302c206627efd0e522824ba27bed1b10c964ba261fcc3f05413bd66418a831b1a1f346834461947a2eec5568bbd08c22dd26f7c57513a52cf69cf849f1fe22cf263ec00b078e0ee46f74b499692320a4c8c3830bca177437c8753262223c430485a492f7408c10291ce9293145428b877703ce01dc2ee86f909d62f843f1828704f609e434d840b08312396227843d12f5228e227843d1ef91c76472844f18fa41b21b8c64d29750cee4248419080e08ea0d6c199067649320c2c71d0619027e36b98a8803b1edc006826104ca09242e4801d06e2055c0b681ad292e4a840b59383028a037c351957b29c653ac0c287210e460cb445d8849306226449cf81f300ca110c150840b017a350404f91d08fcb0b2c172900b04264882383cfdf013f3c243878fd51146020c2ac809e86e3007413086a306e206143ab87070fca1464b48872b20b50616c13875d0d6e14640c293c286e3007435183710f6e098413281b31d0a1464196871f0e461d5c08981311dea3b248a092e921060d140c582830542494c4a48d6d23ed420e0d985190eae2124adc4ef5836614643ab86a31dea3e6282dc18320b53bd61a0833f0e3e05fc28c4d5f8572278c15d9183081259a26a3c40f1a77442c1504bdb93ee0a825a4cd8b1a9e2c842fb96fe967b24f49c84371803a1a8c1b84b0ba99a2f6a577c4dd09b62ae21b8c26106e24504221c44324390dc61b8801d04c206cc74285190e3e0d0459e8b491616112c5774b49961649fc227928c967b3a14c134aef88aa4a1a428cd3b1ab50dc69d4801c8047421c150401da3ba0dc45778b3d003a008c4248b14804705b479880e104c24504187946b2566351ca548ef525d2357c8a996c8803b0984577837123ba420c00e8261167a4504577837123ba1edc132802321562cdcabb86d710a24b6c969838105ee4ba40bf818b249a3e4477389b280472ce40118b48967b2bbc1b891dd04c22cf42d781a702d6052486587af1a82130667584c119c5432e0068b3d02da040c0d3816b11ea05240a2810125424aac577837123ba1edc13082650bca17746af8dc7220a432c47892d30a4a24843ba50cb865a1a3c18681f312fe454a6e3c4bf19c5357e6af8ce49a835e046b483491a812cf657783711b8e0dc457791dd04c20c3c9e78b49166e1b5c9698b3ca107339426b8aea95df0dc41308aef2282110e22a844b08852bbe132908315de069c0b5814919e1420e2259104a0b70a0c1504d478ea64b4ca35872b13311ebe3d78d299a520d841a48d46967b135c59e488391065b3a59ecb11167a513c5904b9d91c61aba4dbcb3720b5263e2608d8691f7506c86a4371a3ba1edc1308265061e0dc43f4913111f646b40b692ab25422c544eb94a9173a0ca417b8f911fed23ee18787e9226245047a989b71d9223ecb3d8ff71f222c544c78d5e962b069c67a49b786521d4c58a92d2931f0c3c76488fb136e0d7c4c74f53b0be4ba41964d5f9ac647f41a4946b1a7d32ee08a846f0b031c842c0498f9ace11f46af48fba062466c47d820523b11fa666188af19c90dc68ee87b7001a0984132830f243a0dc40b680e3034e040c0b59141029223d4898939f086a191ca528065030e3fdc7a9935c8f5f32ec663437184c2487432591dd04ca0dc48a080d107aa44c44c74371a43a4774130826504920c3c373922f228244c41b8848121050dc686591f923364a0c9909215054e0cc43d787e906e148be130921d0c964774583464baaee5adc325521da4e2113c21e927895df133c26e8aee8c970d0419f864b2c292d3686983ed24d12d1e26284dd168d131e5a684c7168d008eabb80228db7555436d51fd9ac60d7c59c4b158e561cbc36c89e2803b00748d789492aee2c546b445818e521cc462b4473abea07ec79b857d0b0206240c584ad08e54776148841e99e3133c2628cf0a32705ac0a288baa31b0eac20d516b8cee0af40878130a2834504b5b4cf582da4e0cadc44cb8996133c67a428f83f63cdc0fc857d0b0214cc9b5828f263d455e33b8f290261454e0408d94a28355dc9914fdf9fbe1c3a36dc1fb1e6e1b6c282508581d6421286fcfed235208348ab4fdf85960b94907922128a6402a5e0cfed059e3f7a3dbc7b7211a04b4446c563270e14643d3870111192d4604c80c08f6f04b4095908d04ca2d445e083830f6e4bb40b694c727de0524275818b1092493421c989d09663b566618ceb069e32da3dbd08d16a22f04143812d025601a40068261061e3b5473a84b3228216a41968b8b19b249dc3db90df08f2121437f85e50bba1be466881a91e5d4506194875d1d0a10644c4849d210d220e4418612a1bf49dc2428d189dab09948468b5117820a1c978812d02560984c4e8ed505ee442c20c4ed5865a3a148b5841913fa60c48434bc1819a0a825a8c12d02564234130826506fa0a441c68285064a20b48c586a325e2541476a989d17824dfca638b509dab2e2c66c908124ee121467dcca719ae2e0463687cd14c12f0620c989d261645ac25989fd0df2418cc1890df178207b44f14bc1ad56101467d8bb3179211fc5e04cfb99f6) (q (ReplayFast.packedGroup 6 0xd5e5528b5706ae2df2857cbf517de2fec7548abc835b182c05c81ac81d30af415d80e92709371e4608cb3215e2fba48ac75709ca245261ac09b14410a061409636941f283c61a983099e333c46e38ce4a3af56e433b811313ad2c76ac098310c16475c58e51dd9156106a8e9d1d3109d475e00c81fe9bab3754b648d7495932b2416b82db05b243ca564cac923020b9c8714b978e422e5a8e9c3f32895474626b98b4a39f08acadc51ad8c16106a8cac1a32c81464e33b94a9270a21220a5c2bd02960aea536c323063629b28b9c04510d545c68c182b8927f24fcb2490ea9ba713846e94cbb997633628a5d415229524e63bb870d1271452e0d98130997306cca7c4aed99722bb4662514986ce2dfa8a0cf952542019a886d255206d1a3e347832ca197004ca8585332a6942fe935840aa17b0dfc15c508180b64d22831cd8b0b1a36324ddc0a3137540f61a1872b24c540661e39018a04f19f4b455019a0320eec8134c17982e0cb27e5c3391ca5374e2668dd292ef25dc15d464d857219341a249698dea1bec4b44f599eb244f4166921a833f067c2894f95801a464c4384f7d81322a8a7acc2e7059e443279ec43309651aae3a486aa9c9b39346c384cd1641393626284dd164938560f9832c9c034c7c4358f3d02092cf649e8b3c9bc71d747ca4dcd82d64e0c7d04d478a2a277c2f34225866208924c7c98f1b1d2d1e17b9550966f32d4660834d15d126de59b8b47136d345e637834918f133ee1a48aa899df330c691835316212e7625f84d716491a3e347833a8307062c0c18164947f162c5ce498585f20bec0d6c1ad086206624a4c949147d21464c2885119de493a471c7470b1a238c3544cef865e0d6c4c24cbbad12474a63ec2e721dd28fe1729041040a479a4e3cdab06da2caa4a4c2e50426081c7fe47e592921f941678bc1229608348b9493ba7be24ea1eac2071f9503468b880d107aa452249cd5f503f215f402e840a80a3014474d48cba07a469410291e2915702cc49c47e393be5b5c21547b786922c0238ec7231155156601f855903ba378c4e3460da306273a29fc7210a7d0cee465832c803b007419d931d0d6a1aec35e800d04ca177438086f5002e141438e860d08311c762ee80170e0223ac95b8585037e0ffc7ac434f8f5e11d46628cb9069e33ba383cd171a3a1a0c6e74461a7c6560219dc01d036e158ca59800d0ce219cc2ee833b003a158c33986430c7e19c42ee84610b521edc006841f050e0a4419693b12dae11ac348d0d501030204275cee7090a11dc6e64461803a06dc2b194b3001a19c433985dd08c20cee351833a88c3007433885dd001a47742b186730c8619c40db832d27624ba420a8d950802150a19dc63f0ac60cb49d88113061a09ec150840f2cd106de3808df481bf1c049d440d787521a4200ec0df01ae06dc00e87b704c20cec23082870fc511863db80d7003a037c19d899d036e07eca2487b701ae007406f833b246e0a3c93288490d3206dc1308265049202f414880cf019608ec7be83410eba351c96b8689116a4354383871d02ae3b541ea847719890cee00685e50bba1bfc7ca88f119da16944e9857718f9037e0db80df050a0cb2147c00b078e0f1470040df836e007406b87b704c2099419685a906fa0e2c148838d1bd6107c20c828f0e3a0ffc202840701be57d419d9003220a048c2308ff1187e28fc04c906281bf00342f285dd0df213ac2728e15197642f42bd81ed26d6037c726471d9faa0b94387446192920f1c1e2881e851f33641cb908081af035c41680d7050a0e34148838b06fa06dc3db826104ca17242d48cfb0e3a58d4424828f22d625245df846106aa16bc5cd49498fca437a38ec1b701ae0a441428cfb003a106420f838d07160df43db826104ca17242ee894909d6139470a84610e3a10042eb81231e52627238ec71d1dea362a70ad141313a038cac981a913b133ee67d8cd89323329c3e68b8081af06dc00e800d04c2035c143832d13221f8e1c1841f0a2e145420c92372216421c93293a70fc52d2659584791645175e34d8e1481af035c00e8515036e003413085c9061e0cb4150840f217e15740c38ced0b4a4a4c35b92370bae13ac27289d30866560400588e5169142fe006951124ca40240f692b724e5035e0db80d70039420e5cb846e81af12ec187841f0196033c1968f7d0aba33b491b86b713a601dc06b88af217d3df6006951120124adcaa48f7d2b59416e7f8813091cb2394c365023adb610f4227902292f7465422291a08e3b416cc36843d0e3a0fb44bd505bb0da1c741f682e524cd05360a682b8987f30fc8825023a3ae08148cc4f7d8246066261fc44f0e3a0b2c58cd21307da425a469c09912cd06de0db8287070200743db826102262c640d9813111a606cc1c084190a2a02e4885860b14120bfc4e98431094e13ca58cd023036d234e081810103a23fc20dbc325003a1edc13082651632416c46982a11efa103c0db8329022604c461f931f076243547ea870f05ca336423f848519c1416e1c0905a91a72c6400e87b7061e0a840db8329187e0a8420782611efa06dc0898131263e099468c8515070200342e485e50bba1be4272868f085647442f996f9210647dc6b6835f16522b5458f88d31649420e5d08bbb2dfe2ab258cc381003a416c3db801d04c2) (ReplayFast.packedGroup 6 0x441f18fbd092a0f1c59b52b5835e04c40878113065a4dac326833f25fa545400892b5166e4a7e7de8495253e37aa8a1c3ef20312cde59b87b7a2860d7c3db4585835e04c412f936b021e044c326942b05220cb41438f3729f201e400e833f082a16149ca94612e5a1af4008919b0816576438580d08b0b105419f81c525fa1aeca8a856703861ad400888212c2610042c2934ea5fb499470d80d091cb239424a52e7ab264e440a993989bd3511c344985f0a4a1d4c7c092e68ab33f446f49191092a14d44728558a5e74ba4327897ea5cf19ac914859ea5b700342b48f5ca4e349c461940938246024a969d1051d370f1c74d52c99fa246447de853500de0b4c838529f879638da946ce5923220b2c8384071809601c272cd19111623ef2357d3c50d5d1dae2d4838106fa2a843b58f229b3b36742c68d9a969b5a945a644af8802023a218c40b011f023c25784309c3f1c0472c4d79a63e25446bc4cff9c3e0c741898cfea4ff341c18b8d4e9803023421885c318012f565d58dd517a949ee4e28aad16561634594527980f200728eacfa104cd14be29b852f0b49418e87d844723a92a86831976487232a845b58b6916aa134c1c85063ae1e418a938cd4f06c62c82623c35f17e9301e6198b63180e311a90bd62f2b622ffa523c2b90576004c52350b59d6e42d2909cb8117420d7c5564aa9aace485c7d24029838e0194014435786ae2aa49098aa098bf5a34b11484f811e0f8a14acc5f0529085610a884e895f12bc1f2526d80f21052603cbe7180e4b2462552699866174c6c55259863a0c4c60152559d8a59a47b040fd8a4e03f244bc8971325024e0238092a307054caa649cfa3060cdc4e7512daa6244b2928c07928213b8604683371dc2493290fc64501d108ee8c1823aa42f013403852158222584c1da853701254836192920ba62647663909330a30f0ed4869853129ca0cdc1225143ad462c3a5e0cbc105960b948054a0b99b22e2c6538cd1170231b407d8a0aa21b3adca4350b586be307a5adcb5b16ad3a0e39c938f11f1282e7418a0a9fc72d7c1b48aac9d6f0d741b48b0e9bb30c4418f8d1c995f37646574e0580163b8c1e3867e80e301c40198e049d375eecaf48fe305a60ee4b564bb9a1aa3f9407d4acd8b52254485a4abb9d363c243d6815904ba2aea11dc23b2cd23422565ca1d07724bca45bcbb924a2368a401c495246214d440191908d63485475b86b1116d2afe90c986695772aec5508ac515962b349648abe96df2dbc1b750df91923ede50d91f6882312942084c0f981e0d4c561455985a615626f4d19120e222c47db4ddf8a6a0b948c8467f9bd2382c33f8dde99d333a48cd50d3a8360a0c8859692a17b1c3420a478fa3fe43648a19291243e00d43c75021a04243641f890d2a0430fd41f9928a9f67582471b8fb2a00f3c241fa87ac80a357a40288dea95ff2bfc6e35005a17a46fa7f2d0071fc9056e2fb815a8cbf152c32f4fe3a00a3f8a803d021103e0f048c34fe5a21a3f9486f919c9fcb3f9416990070786482a679ccc9115e33ca8cdc5010b5102de9ef80b6903f207c8205187a30e4964169920ca0430efc1e58fe5200b40141699020a1bf0b4c90b5031a3b240c4037919a98fb252463e90de9bab3754b648bd6a0cb162cbce4badae2a5c5cb8996c9174e2eb45d595d697af2eac5eb4dd5a4a241946ea52518b2216346d0492ba3f64a1c495921697ab5b245ea464d8c9a45aa927c25d20d1056e0ce815aa0c32f3ca209060a42b2db43588b5ea40f2eec2e78bbe9fcb3f941e583bf1fc5197e34e865ea3c31cbc38251a38332460c69750e9847658dc90a50bda346080c8f050b5971603ec91d50658b1e368a828c7e516b510ee90e8aa085d70bacaf9843aa0534c3c17d980292831c144a08f5c9f6f40a47db4119a94e0462678ccf10fd1313e8828677127d2b3e5678c4e9a1342f4684481d97e62f7c5fc881d17d9317e85a84db18bd3f86432829c9fa7277c8284c13989a2fd41aa8c1296df48741b58ab896a7025c5a949879fa6261c7f04b5b96b60d545b74aa986d20d445544b6196aa2d6c5b0881d16cd3dee7bd82fb261d40e63d995be8c13005c47886089ba710f4874473f8e7e1bca25bcdd3096d3efe8668fbf042641922bec1fb0afa4d649034909a6d64bb22c2c42b0b0a242213fc27f1cc93f9e2ee8dfa842b085481c82111fcd469694f82db05ae469291cd2e72471132e96d98308983132c2604eb5a81e2b2272cc5dd0dfe3962747d4b91591374e26b8dd297234b545c84dfd9d1e37f2697c08d1d6924ae129892a983b34bc60e40d78c0e035a4f2c75d13c90a062df8280a31f12ec85c4e69839239a24b6c20d12d91e263a68788a05b24248c74f398e423ce23edc7310fb5242e006890a9dd31b9cbe84c4189063102768c75320593b3e1be8ed0898f0c3c76744b79dd212dc263524395d60d8c66144c189823392917c68d273d422656486772529419e8449066a43b0db41b48b6ea4270d4c5ad50b191ea05aa57fc36911820d4457f4c4f989e484c8584d2f86ba0d441b58d2ea42b0af49e482baa4274c1462751fda3fa0da41af8c28a3fb2b2c1ae8b16a3f3038433b837105712c76aa68b1c9493026452451e7889e5bf255ec5bb2cca510a469cb571486234c55e48fd97de2ff455e88fd17e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x490c5fa407f80f201442d4964b035e061c8b5809325b21af494980bd00fe048c98f97b3019621ac0cc80110476103c96f83e301022f3c8838ce88477024c02880bd035e01e40c385a90d7a592c8b5807f23164c7c065812303321afc35b81c3a52616a420a9731119a10c2040d2c917e101fe96c94f928564daca308ec50966333c6198d8503862ecc5378fa5039e117c2ab919880a3024c0d780cb00a20cac1c6800d00fe103c351808104760d0408a94f903524b2c290931f07662cf42938531210508ee9f0942329f239848034081835e0a2c1c6832500f208ec195830f01020e44767931f002207e40e98967066a2fc46198c3b180a30e46188be50cb619f405383ef11c50e460d78079047653e49b58f3703a647dcb28906111922af42f64081835e01e49f0949103be508c0f0948f29f2004cb468f6109662a84934878e80ff0144145832b064a032c04981af00fe37ac04083af1d9e4c7c00881f907221614b71439180f239ac8fb825716c61ac41c843af835e53e49b58f37075e314c07d8ee706d22d2a040d3e128460784a7c936b1576149c7a4407f85160cac19281af00f201fc0408ecf263e00440fc81d323ee16165f48335a0c252dc46441d39fc62e02040d4f90262282c6ca810f127e34ac8e5407fa7c252440ef81e1291e53e49b580130a5619347628a0b1b2a12cc55095e280a3032c04981af00f20a644108081081e014409180dd033201fcb25875d1d0a041498f841100220cd42c28deb159e27f40e9975d02aa45ac21c8ea711523d4c38790d520323a5c12b8c451fca11dc5fb4585861e5c544b3873911f21b640e9916b11523a5c70d87e50b9223f404e8ae8866b1d740ff88d11df2149c299935125ad01fe0d781230332037403f83351bd51486a7f91f31e810ebe73591f704ae0e5c5b143419bd601e41a0964504ae097473995fd246a0eba1a0cdeb00f243547358ca304ae1ac44594335820a0cb498f8acf002227f43ab81550db23a9ca53870f21aa095cb22407f82465c540d78199065a0cd403f8f530c9e41aa03fd2711ada2d241b190b517e10146040840f1042024c14c82690b460c3c0d78079017a53e4098936b008e4dd44af807f068237ac3878c0900a2095c2aa88fc86831ce42908ace810320840658093061e06bc2c2812303320204b25931f068237ac56788970ea61674bca985f0d124d24256459d8b3a2bfc12b86d91ce61a462bd83b48b3b42bc2ce91fc8683032c0d78199061e413c19a83412f2a617c3449349095a1d4c5674341a21a255a19ac0790d220cd2040c0cb035e024c41085850246066406e830f00f2020419694a725d21a5498f864f06764d244d784ad0e3e265c1a083572d8a306c95888c11b8e2bfc2c88c411585265e19d89af06821ce247dc3c7078a3fa244bd0d51cd61ddc12b91f728891a4603d89af23ed02060918299061e01e40408105263e004444b86912836461a44bd04f066a36549ab8dd5039e46722c2c30f035e53e4098936b022602042c28acf03a645ac9c78dc72d8a4ac424091ca8b0b0c3c0d794f90262044c087936b0b0a34ac74145858b0a255c5728d891ae6135c5904585866a3adc9ab408180f2161444b808111f647da44bc0791b2a225c8fb8dd51f7e26bc8ce824d23f5208604981af00f24f84098811326d60cb4a4881df03c238ac8049265002214a4295942d048a45ac1a14585acf62eb223dcaa124f603cc5c543b7a1ca53941db415b96ae2d8c5ac8b692d0e2db2057c5d319cd024e0668079003a06bc14385850126048c0ad85a90d6e1afc057840f08f502be03c815b0b5206bc049931f050e1afc35b86bd2526048c2c2801d104202bc78184af119a102c3958e1b288d23362028c67095a617a410c0790b521afc35b8123003a06bc23dcc5f04ce032c600819882b70a440ad840f00f200742c28093263e048c0d7828704ce032c96a819910424bcc1d884b708f642e446896f90a2a300225bc4b71bd5208696a832d03f21d7423d8deb096e4d24c348c00896f43548a1960288f7484c212c96707b70fd48a6415b81264c7c0918585035e0a1c03c801d061e032c14880dd10d60664008801504ce49b41ed964b25e6056c34883b52bea14c4a7283371f410f6e98f832d03f234bc9308de924c24c7c97383db076a14c47d08153132d0f6e20584950e564024b4a88eb056e550c0a984b71fed056e8278d951baa581a049c585035e0a1c03c801d061e02f4a7c81312856011c087811102260a441968093081e1d741d8823b24aa0034133895f00fe08c41ed85870d7a12ccc4e8cc315d6339c0ad8c6e87b75ba40288b3683872aa46674093835e04c4a15829102260cb42c2804729f20c3c03c80930392257c11891710386061c35e8ec5096662746678cc319ca338423d96c88387024c0d78585008e07244af8091026250ac1488113065a4dac08794f900f20074936882103863b1480485330849024e0d7813128560a44089832d0b0a011ca7c8079003a0c3c05e9215001a257c0499031030e1af48b58ec51fa212cc20a83db19e223345545031835e04c4a7c8047001a024c4af8113050e4dac79b8079003a092405e96e924da0f6c27789b720623fdc15b4585835e161406591728b0b06bc03c801d02624dac08781130522097c326833f0b0a103c95a93952526) (ReplayFast.packedGroup 6 0x1c64afc4347a18e0fb492e428f8a4e14ac100428ba18a424c2cd90da84770be47708198835f457c61641938b9e28fa065c8c115fe303c6e340aba49a0c32046cbf1187a0d5460840718e660d1c215406f8fa630ba014c4650afe191c34b4015819a00a45ca8079035e00a40c98015011a12dc9fc8077017a4f6c12492791bfe0a3c1c840158052023403c80150256002c6a285a9075e1daa00ac015011a040c014837f070201bc9ca807122523a3ca944071805201dc0f3837d002a023439a837f070252a419d869900de002c081939500f202f49ed801d04923f44038406f80520e041be85cb2a2225447918f2b0a9600a403b8ded011a02f49ed824900de3a4cacc9174811b00a40c692ed002901ce45d813280530334046802700f200a42d4964b035e061c0658015136204d429780731176075499c8ec52f66319c09b92ab273a0a1c416815b04ce5514055957b12b608ec84489db015e33fc8068cce82b716a4949852f0aba5bb491b88f113a502ae20a954524c61cac7ce88eb2a85023603c80290b5206bc0c380cb002a20b494986bd011a275c0cc813120b605140a1814902064e74490939f0b4a110c2ae8693256102a667385cf19d5024e7c89488811b0054040c123126500a6066802880f7385414c40298b3a06bc03d80a9019600a4039813726720ed4031809301f900a600a8103020206bc091882113ae0664ad48145029200a4a9393f901560204195985f011a434c14c4081802a275c0d781990156051418786712af6056c192828b13a249445e7946926da02020adc2991ea60cec86995c728d102a603d80150b3a06bc03c80bd0152056c954813726ca4ce495693f9004e092414382911e6e3f6c1d5936f25560d0c1f7957b09ce103c44682b32dd20f7c35d841726ed1aee9468b8087df0adc86a8e3312390eae954867112a255ec470967b1239056e00a8101020606bc03c81231042275c0cc93f9028a05247ca91410156056c742832b0d761ad414c934f2179056e07e815b051638520adc299064a07ea055c079003a099c34985290a7248a433940a9802a062c05480ab23dd01ee00a859d020606bc03c815b00f64aa4039813726721b1c01383b526ea48541488533081e097c8448acc80f700542ce81030202056c06581af00f2048c41089d7033205140a48f9500520fbc45988b1064a0cac14586a3071a52a44e888cd075623942218c0700f62324b7148e5a73e59a44ec48cd835e26d486f8443170a5b8c88248b1802a040c0808123104206bc0cc8145029200a44eb88b1121e43949918f52916300540a48079065a4024a168fef116214e49cf48b3802a048c06588cc87df4d2cacc852907a74ff485c415b802a167408181af00f2032c45992a926ca4ce43638027050e0a4479b895111c20fbc2c493912b2614ac1e992c72c6a3f6c0ad923e916700540818101035e048c4108f95228222cc47288fd262e28e247ec015020604040918821035e06640a488b311ca45044eb94a911fa26a4195890f936a22c247ec1af00f20cb414586a3071a11cc5dc8a0b1b2a4412472c123002a23364eb8079050e007413388bdaa8a42e2459c123002a275c9f0959905221c2c80392729163110c95848a98a8e4354b724897a96a29ea410c8bd1fe11e3e66d85cf19ad1ce66ea8bd512391c3e00e90b88d270a1c8ea467f934648d4721459dae5e00522c2c53505ce3ab22acc53508b23ab2265d1e712f50fbe5d98d8d1a0e0c6c1f744b9a22e48ca1f7cbb319062a848e08d06860b0c14349942e811b02349148244868358dcc3589d0802b0d049ed8014868303341a08249002a002c0c981af00f202f409b9523273a3cc400e84b71fa216a434c807180e2113c70583c707dd01c677180770cfe381403844b7826e1af407e932e87df01dc70588b11d710d060668340875f113c1c0837d1e56569c7d34341868200521c8c2672a8e39621a0c28f06fe0df459b4015819a0052028c6d90eae1c1200ac051002a009a0e1c6c71a9219d2057d02313b500560d78051267218b40398137021e01e405781871d8a16a408997b326ca518409a9293049202f44359173057a004400a82870522070c207875d1d0a0f8c62f833511d21e7c25c84f30dce243c11d89db0ab240348118cfe847708ec24a433592b61bdc274423b8476403474d84d908ee2e1a11dc8e51765070e02881af026a18b44358287002a004409b810f00f202bc0c38113057a45cc99c8ec526ca518403c85a92526061c20a81c30aba231491b88f10816274c26541c380f24a4c133903d048d056e5da8479177902be0d78051026a18b48b98073026e044c14381f91fb60a4499c936500f202bc207937502b6098444691930d8e4a546bc8b8082b7099c96a84b71c6648c2057c1af00a204d4316917300e604dc089828703f23f6c148933926ca0adc05790d51e92584c2998ec512b213bc2a140af9c66413a049cd49309102067db815a80ff34649c78b3680a3033404981af00f201442d481872526592c35e92d922d601fc0658081081e4b7c0578123263e0664972884f135257a4b0192d304b22fd44d38bf6815f4b64a7c936b200651847629603096602bc5fa40818126014403c918b00fe032c2d4964b035e061c8b592d90d7e1adc35e808102464c7c0e18198810353e48018ec50966)) (q (ReplayFast.packedGroup 6 0x51c8fc833e846f040c080814706fe069c00a800d1d824aa450489f303a222ac732942926de52ea0eac82d020604040a381a7002a00346a28d7311561cb43408c690b5e075411b829e98d30dfc95682bd23f23e74299852b0c9202446344d73801a051c6a2841898d313dc6344d458eb635141a18a15a55a28526a2c6e126dd31a698592ad057a0ce432494ef2a85287685483bb1439314e13b8572988b31bc0f48ca898834d4c8e549858e66261261fc25904ae41f2618c37906ea300a617d5a91591303e50c9384963318cc2b089169403503401649f1802a10e4219939f00fa53e24b5c30f131925862428b84918301e451b809b05262d5a2d2c7290e4214142d248bf8e420bec68444c98ebe0a7224bc37709921b4427d84968efb1d24243806d287516069b79879262911ae2c0846a8b6b155457f41ef82b2255a0e3c5b709d1046e187896a805b063c2d44007800e46ec6229177005a080c10282072412402c91089f1049230ba03ac3f9083100b684b8c53212e00b405e81c6805b01d491085b52016046c3d8877d005a2c649079553003223020e3c0072376071c8f68c4522ee01d491085b52016012c0f782690c5e22fc904801d053922fe00391bb188a45dc03a92210b6a402c01f811b0f621df490d83c72ef516d6317811b0f524b0400391bb019a30c42d48a01241e55ac13488bf054101d608d87ab0eda1ec43be8007237631148bb8075201630c4904956d243501d61e48074838f046c3d492c1000e46ec62282610b6a48840e39209181e402cae58b1904d2252a0e3c261188a45dc0e3825716ad16d62dd8261134d071e1878d44823731148bb8c69066501862ae92c2805b01341de802c800f046c00392210af2018414496eb1881046e0308f13038e09ec00392210af2046c62086290aba16d49e9411ba12e16c48058c53000e48849f880cd0af218a49e982a313d2046a2d8c069004d001e0038c4522ee2584805821307924a545c04007988a45dc4b0900b0426153c030827323da09a461f824905124bd400e87a924461f142d88227000e0f240184c3fa12e31148bb89612016084c030827323da09341e48b5e92c330fc4b04d45988a4a524b0cc45244630c494a92231862018413991ed1a8a31148bb9209042225845ab4d458b0e01846228289187e488c618929519d31b1c5c540d58a9e084c97a83c301a90186afa920f00c24884622917719d20924683900b038e509c29395050a62303c8004d2f8a9e0354b004d078a9e33fe10983c319e301340184ce9838e0a64674900b284e54142938531064a4002674c061244231148bb95f5241e31a497a82630f5602f46744c6998d2425a674c76d00c2488462291770426153cafa920f053a0f0c7074061a12e5094030857903f63c4c1fa92230c524f4cb18801d254531a6622825722ed317e02192fa98a70fd49114c45ab223102621c49d2a9931069118c3f87ea425a618d589181f303c8bb8c2f8256444c90d9097313a056460dc45127424b8c07c4c0fa2ee095c84b4c09981241041e2903698130f1c1e49286980f301c1b69148980f2a941b08aaa980b0cb476c932321c92fde390876306752f9601e803920ad2f6e40492f4940f281cb47912097ab063c1504bb98c8a475a5dac70b1fe24a948f048d98e4223625d6d57b170f005420f46bb802a18cc35d44d999fe13625b6c25f17b52d2eb138f3c95ff012c1028030815b15540564ae588262fcc66c8a4317de234c4814acd81fa159c6f94aa9a1a61c3249dc3eb22111c0ea93939f0da61c0a473d8c1158d234e5218bf100da2d5a33fc8e724c9132e0c88c42865f0c940d889b085172b1c55e8015159a2aa431785650ac6157429585290a4e17b420f841903721a8c4fe85c9070617b43ac80b90c1626144c48ae513a60c94195867f163a24ec22e92cb210e3fbc197812b0516132cc368257187e234a145caa1051644145e087e5078e2eca145c8d308c60a2a572d89d0966339c5328aeb170a501c6674acd802a02d631780b5083d2b1e00a894c958b46fc8a890049587619435286a123512af63178abb802a0a72554c0150c5e0a8c3178aa90d46107a554d37f0bd929ee317894d318217b24c2c985136128fe29585272b9928e62288dd28c371d542af86f50bb2186c6fb9184941703344d7c0432ecd02ae39680aa917f06c445f49a78c4e3f724cbc3c71f7925ee24f8c5c926314643b08418882b24c420a495f879e1e0c40d941292b300541514957958e0e5c5624953864a607a495d06511fd208eb8687f30f16208caf680c28b3b16e4c51459b9bd6167412b82510b360f2c8b14921875610aa2dac5b51c49247686782409193259c464825d296e45320a7cbdf029e2d5a487c5b512a523f601f906e91cb3d8c6348e3891c3092401348cda5760302460c5771ea91c963928f04916710ac17d89e281cf4e349c880e7026513ae8a984eb1b2900de01b929a806300c4aa048b183921a04122824303a2275a446c273291d01f6009801b00f920862f1801c8fa7015405d4647878e191a3b5c62f083d1aeeabd841e8d274dac0d9804f081a06cca7c83b08c8f0ee480e45a585fe07ea2cecdeb04ae39aa2cdc2572e0d14be317801c82bf066c04c815e896f24ac94244179f7a084c8c843ef8b1e375a1d7c5f72ce10eae2e182428723) (q (ReplayFast.packedGroup 6 0x46aa1bed06d04b24372129c2532402094486e42c380063892157c2d705860b648704229918a2462112c4631492255a0f5cd690b9e35920dfc6252dad06f6561987522f103fe1438418810b000c1408920810718048d6407799122ef2005c54f049a00da001c00300d22e540de862f003a4f6a001c1bd1dba0df479e800327b614bc1248edd0b563a4c7918ded1dca38b401f95bf0f521f1496887d50c5e033403b88731e3e002c1e283d080ef020c74980771dee37f41988225010a08a478d8523055e10640f583f907fe3c5c1dd886c80070df479e830f0b5637fc0df8eef1d66092c01f929b0f521f540018f011e7a0df475982d7061e16ac4398f7306fe03fc73d437f90e60e0400592ad0f4a228c7d38f210c6e2692001c2d71dde0c3c03b8f0b00060bb41988523055d06fe1be8f3d061e16ac6ff81bd0b9606fc1c1863a837f0dfc1c081bf197d18ee03b856f0072002cab686a5078a0fb41f9886f26ce1ffc7578e9d073218bc2dc844f30c63ae22e5c30f1e7a4e5a1c1c25719d10df60de826527b506f69ed85cb037a0dfc1c1837d0ace3a622e5c1bd2a2e0dfc1c1837d8b96099a0dec2491e7a01dc1be8f010c76385c01f81bc8c771c9c397870500ee0dfc1c0838304be389c72a8e5b1c421bb41988b9e837b393c7138e551cb6099c172856f0c7608740de8efa8b975514472437d9e7a0e041be83f50b961b0c4a88f269e0700547814f3d87060df479cc0152a593cc6a9994049e5714f49cd944a8fcf1e7c36447918fce1e42129c25304ba423a585cb0b177d3c4e2bb971a9e130bbc2594f0385423c0c14141ab83560592781c25f05453be600a976723e62292773c19d26193b8e22c8fbb08ae4a0a255c143095661449534ecf8aca099475bc5b92aad3a6e06692f125b93a5e1fa90489d13016c97d42fd85fa3cda741d29d0f9d349e99f87dd1a4d3a0633e8c0a9b3b3ec412e8fea976f36745db485bb1260c32417c01b00264bea2aac555105e20943d9888510b6077271bc08b11560f8a60dc0e10f8e56e45c888ab23ad216e2ea96f08ccb034c31d93e68aa30fac85d85c91c6d12b61718c1a8893189420f442d85d2154431c8449085a20bc41287b3110a199442d418d831a12b239ac7310e6911a67988468981f00346074c538b7e314a732c54d2d512aa605c8aa89cc306c49064e59802a5e8243fc75710fd22fe39888be80bb0174bea44cb8e62132a721c0b32f4509fe02e827e834b069400a91949c73069c8a0478983461e22606c1c9181907b61bf81ec895b05fc25647358e6a3ce2519c00d1eb9235600a8a3290ff1b5cb5a48458bc6237a1fdc1a301861d2446a43cf814a04fc1e7815f0f32206c42283fb0e2e21fa712c9ef0485385600681a721611de63bc8957013228ca707c7470e8236aa705c2611bdf0a2cba94de9980e2ebc5c6835f157118263a9860925c133fe00e85ec99e300543b54ce99c2e094474449e9a0d209448b1446f88de11b42bf83b292ef25dc3a4874b1aa925de6d187511ab1223604c8b428bd754943ec4031806237a21e1c25f1119089e1ff958e8063415c018856504ca33c41f685eb0b7244aa018c015044e3f6408d82271fb243cc6789121003a48d4030905700624512113ccf1044e415c20f8977228a33c42f6957b1bde38c2113ccf1003a2b244bb914519e233a2018d1210062153c113824904c24bd488187a901061f141e18cff224d0f0eafa934504d2089400342278a9e00c411391270786095c4f44def878a44f2678d05707ea18bc8a349e9842633c2113d7eb220657d41348def1fb227a48a2824d01064bd431787a90f8a089c2d6828b0bd537be4f4914500ca160c6f7942721e609cc0ff910320ae093431780cd0d6260e415149e99d0225dc31489e9269a07f4702c501004d37ce14683252a0937be02193bd1bd125de31985a9030e033403e913d12ee280c6f4d14707ea415a4bbd12713520ee49c691352e823c62018d05700620fd48a34031a1fa25dc2a780312279375e2a783c915fd25de12b905680630814025803107960f048a28a03224d05369858977286605326eac5b9093a5424b6180210872276429586ff0c561f5a6e9d6332606102c39497f29b8f371c27084d5164d371e9778da48b431574b2e85a11bde267250cc06714313656a0d910b2f06434a6bcc7c9083d186e19891b2867f186c19f4d738eb61b126a2d4692db213da65fce8f2f3532c600a82a098430cc45f64c1da8b20a1412349699ece0a8a18cccd919620c64665461b86fe05fc0c5814722e510de2b1861b12d1046608c84369473005420c49e1802a5fe21a5cc1d13c2332c5ff834b197d27863738c2106b20d9465946e194726202324c2030422418a0eac4930dc20754091837f020600340d38101028e2784606832913ae074479b88ab065604ac32494b50686497c36e92652f5e0aac20b84951a8a580c8a18f089a8b2e845c08361177d105e4b384171c6d1926194832b0256069c00a916b255a1924360875b05411b860ea812313ae040c08081d106560dfc00a800d0d6e0a84370873c8757022414083ab0a0127860ea832918d107560a3837f03aa2784950885e93c327849548c6893c3069c1bf81470202040c11b81d5011208c44f08026846f003432888da83ab08dc0ea47d3802a18b404487d298d3) (ReplayFast.packedGroup 6 0x54052956f05411d0e64080a50b461d4c14c874330f235249b786c70d161a1c00b8c6f069231e411981ec8e87320435d8ad706be31ba1fec6872dd50bce00a8a5503461d0c26a851110ba1fd4052875b052632044b586c90d162ddc4258c72814b005452a83fd191a02946418c9505e6324400a8a5503461df45bb42f385e632541fe8c83002a29545bb859114720a4c7c1862f17ce026c6268c970baa4362626d57b15ae0da463742f387fa3254640874b002a295464680a519063134179806d16ed0ff664a8c8307fa121c648840d002a0a8464a8c8307fa121c648840d08fe323c46b8c951906324c2c5801514aa2ddc2d4806d0aa25bec440878b0182026c5f38e7b003a573a46bc11503660ffc201852103310ff66418c95002a29541fe8c910e92537442b92b910fa235c6498b7700da5bec1fa80c091af0ff4648801514aa32543a494dd10ba1fd442b92b91d722ddc00a8a55190601b414988d717cd3ae6640983d16ed0ff61fe840d19250ff66418eb91902183c2d48c950b161f24762957b192e19c41fe92869d8b320c00a8a5516ee01b456b9033025644e40ac90cc9d73005452a8c83192a24ac626c32316ed0d96626835d06ca33aa626cc4d06c22fd2759c34d196d3abe21586d718a530fe61f90589d4f024c750c75504a910de006843692eb3cbc68442d39e223bac16989749d3b255c0ce819b14893996317841904c239ec69d453d9cca14f274cc52920421a6c7d94e938c96421273fce7f040608448f24e7b852635e2732ce7b0406084483d4e5b9cca396c73d83f51cff469c10591549cf741a410590589ccb25bc1fa853c9cb7080c108907b07ea479272ad3ef24de49ac29885c30d2e10aa729d047208a081c829400380063be217ec00305f91f9e00187e69bcf000c6f34dd58006375211bc003046d35160018d44886f000c21b45a18006168268ac0031a2927be00189ee959b000c566497b800625ea055c0030155243e001890e88d7000c235458180061602349c0030d2522ce00188b28d23000c348498580062612392c0030e490d06001834082b7000c0ad49cf8006273a727c0031dc1391e00191729c5b000c82d433580060cd2713c00322e138960018fd29c43000c874429780060a5a175c00305d5385e001919a9c0b000c7b541ad800606b2700c0031fcd283e0018a0e8afb000c2be4d478006351a239c00308e52cf60018b3c9bff000c7f84dfd800641326fdc0031c011836001860c9abf000c6af47e380061f8a2ebc0030bad37de00192b68ae3000c2b84c0d800630326f6c0031d41379600193b68b3f000c2cf4ce9800650fa65fc0031ec1328e001924c9913000ca304c6b80064d3a62ec0032451315e0018ec48b7b000c2de4c5380064d7a5fcc00326292f5e0018c5c8bbf000c2ef499f8006267a5d5c00318ad284e0018a12973f000c7a44b9580063a9a5b9c0031cfd2c560018f3695a3000c6fb49fb800627ea561c0031bf527ce00189f29493000c72349e78006279a0edc00303b5013e001804e8af7000c2bd41678006059a1ebc00307ad278e00189e293bf000c4ef49d9800627624e9c00313a5274600189d0937f000c4df49b5800626d24ccc003133124f6001893c9223000c48848b5800622d2452c003114921ae001886a947f000c965485f8006217a3cfc0030f3d1cf6001873c8e77000c39d473380061cca328c0030ca1166600185988a0f000c28345018006140227bc00309ed13a600184e881bb000c06e442b800610aa0ccc0030331272e13d973e934b000c76548bf9eee5fea361c4570d85208e66c858b199d0eae00189ef048d03a607493ce867b0044966429f802a0a7a042c33d06521a2c0428d48867b4eac1d58645067917d64168958875720b41d54085905a021219ec33d0ce915ce02087c6867b157c41683290d160054ab782a280df0cf403743ab8d160ca400a8d7305450ad69d583290d161d74bd386c526f20ad44ad40c9834217d4052882311fd01be4ab80c900dd0cdea36836716e50c9e11d800705ce3f341e4910e84770b34167803083932f5c5d58ba0823b000c7024085802a467a038c08500e204740428277039104760948003010a01c407088bf023a314c35f89a5081208ec09191a280e3000c35f85011ca61b64038423b85f20bdcb0e926a80e3000c07088bf08d2394c8148070810b000c07088bf025208ec17c8085064e26941d58f91304256e419c8337085606642048572924341b47e3820520fd0eae00186231f961cf2193c0e1117e04a411d8085002a18c41c68f91239e0a8211dc921071a0cb2042c00305f208ec4f793e904ea02143189820823b000c311811c8393000c0e4829907560c9c1c5801522e242dc14e49a5800608ac13b8e52924319dc23486231f210e46b69858b0721246600181a71bc923965fa8bfb09a612f44ab92b317f1228e1ff8ca290e7152c34e8453078a4fac4e586e702ae3462437cad118d51f56aa290be8f8b113c2288030887f000c21f47a5947e4b1a0e3c0030e02157c0e3472f800641e43384727962a1f1a06cc06501b1095600182548d871154018463b877a4bda2e5d6c30802139420a45abac223992291c28b1d6d118e0668f70870709eca1241c7b0c6609cb5d81c687030054718437fa21a2fc4660836315d10df61be825704ba)))) (q (q (ReplayFast.packedGroup 6 0x49409593ef075609cc13b828509ce060cabd800d0e5e15a46f18515182d0d960d3805f016604ac00a82f3114a000c1b294172a2e5034ac4852909664a9c29d832b05262a847d9453bab12503475684950a6a16144398e9886cb02cc29781a700be02cc092812b002a0bcc9f7976725f60154452826709ce55341b2852100fa55ec29d82b5065628e415c82891f4214e462e92af313a3b5229dc1a700be02cc092812b002a0bcc9f7976725f60154452826709ce55341b2852100b2000cabd8671096628e43b082930c6618944c28395a4e66274a948cd919c211fc44543658e1a1f52059c05f034e02cc0c880550266040c97d40b3834e017c1798355016614ea1aac00d001e00640888dff1bb90bce02f81a7002a14643518e8512621c8439182f300e60d5402d811100b2166420593130292283c4a88bcc86ab017c0d3801512620bcc0398309016700340818121123101ce0d3800d03220154059807285e7017c095816c83d70034203805b1231017e0d3801500be24c40f583ff05e60d542a183c516990d5602f8e85312216a2179c2f3034e017c00a893103d60ffc74298910d4606d4387876885e7005402f82f283d7017c0f58870845308a486a42f3b1225dca0f5c05f29fe069c00a89310a321c8c38f98910d46003408081031156102c0f593b92a9a4aac0cc8a0f254e14a49a58267054507ae081800d020222ac20581a72b2612ac721811d8d02066202fc4e706aa0bcc1ca811d03aa017c0f58f8304530f14323405f834e139c3a282f3072a04740ea805f070a55ec00681030ce208a495488db121a31a4367823106c908a60818101034e139c1798395002a0034114411d872a0bcc0d384e7002a0034484810102060474114c1231c5a22ac9a384190c5e265a08ec5751212040c1ca82f300be0e14273957b034e0054006862d026e4aa446d81110a2a3794806890d031e10647ce86c704520474205457592120584081839505e6017c1c284e72af6069c00a800d270e19c4c248b9f069615d4316813711b6063c20c85db263a04744cb45dbaaf66124338938709ce1b24c3c86850bb65ebc133954d099515d6abd82b30206040402f838509ce069c00a81230e5e38b420481d10e8610621cac3952af6075402f838524e50e561ca82f300be55ec2ba84791b2e0d84668457599b20d846d5439580be55ec6c78361199d0bce48482f300be0e14abd81a7001a04040818395024638b445585752c6a19c486883ed24e62e449334575aaf614b21cac05f070a55ec95483950a5b07549394395ac6a19c4b72923e85e755ec0d3890902c20bcc5068b9f031e2674451849485e72424abd8015001a4354179862d0c6610641ca899d04524f4a1cac0151212435402f82f30c66106400681a70206236c9548515070a139cabd84952a9a31a41a5811d1402099a179d0d5020604040d38015001a048c71688ab1ed907aec0581110a2a139cabd84931bc9017eabd84e700be241c179980d026a0c3cc058113072a04440d387450a2a07ac0ea8de521aa1af42598925198507ae9b581350a5a12cc6b385750d262e7c64481eb1aca2674b374575a1aa1cecb01863303d514b658688bf173e43521cacd4f1aa2356c6a98cfd072a14b434188351a4222440ea96571ab10bce42e818f0a2a069cabd84e700be241c081885d05e62954954862d002a003420c85750c0e2124114869727a622a46a34607834e55ec273805f120e040c42e82f314aa1d14303960307ea3eb2303cd4f1aa2356c6a98d570846173c93a4575aaf614cc303840b2a9a31a43fa857521aa24d252ac1370222003446d862d0a2a228c6f296a1004d21760808103002a00340d381231c5a22ac02f84e710b9241e2738015001a1f2448481230202040c6ff88ab10bb4d1c483841880bf017c42e87c8941b069c00681230202040c0b08dff115625ae02783b090bb139c1aa93172af60054006832b137a24240918101020637fc455841905263e0c317965327c2212e8308bdd06f91fd63fa842a8e8b564ca1589b486ab069c42e884a80bf139c02f8355022a11c47a0922f30190d56abd8d6d03aa24d43a2892508ee35bc1aa8d24924b35a41aa8d228e870acca8a899f0756099c1a5405f89ce55ec0d387431ada1d740ea8de500b6044402f8e2c8e871d0c7a984e710ba06a400a807d0a2a276242ec115001a069cc058e2d0202040c0b0805f115637b42378533273d212e08a846d08e21a344f847438e8619b22edd57b001a5fa4c22840b0bb628e23facc6b07ba1b923a1c2f31ada55ec0ea875d09ce005400681a70202040c0b08237003237943a181910242063c20c82290fea1b1cc3c891108165ebc0488bcf04ce308c6128477183d1fd66b6811d1f7a0f1c9394745998a11dc661411dad8602441ee811d12221a14362411d8dca60ec08e4229a63a212411486c7141a102a3a1c1a70206058400a88a5026d0bce273800d034e045499c89f90202040c4df8925115611bc9cf85330d1a593a0cac6530329029605282f306563204637874303aa0d7c56b4743814a0bcc1958d1719010bce052882d05320054a9682f28d67061c3428d728c831acc4ad855f0d721904bfa842a85e732043a18c970e8a005452a81a116ee320c05287f50d1631cc18b838905421fcc3c58387191a10341798c908feb) (q (ReplayFast.packedGroup 6 0x22fc49485b709d100d627e84f9006a38d472283c7091620fc3fe802f11ee229c2a98e191ca2395c3138f12806b0134722400b8016047401a8e5707e2392a0aec3c70772380c6f883ff0aee10440ed400189fe13f427c83b9091620ec41f92d10ffa0002005c11d006a002c72b83a71c2600f422c83eb1c7639140ae8e51085a310c71184451bb65754a068e351c320ee412789ea888b116427e84f92a5e0f1cabf442d823a002c709803d1c8a00d472b84fb1c7e5f7421683c7077238646ed8a0b1c690e9e08e80351cae113c70c83a71c7e114c1f58e3a874f00fc08e80351cae002c22283a6889f04742278e3f00161114bed8825110a18e408e80351cae1bb49ce8e510cbe3912227c11d08a6113c71d4453823a13ec27c849d1886614c15696c31c46192c714893d066214546a1444f823a00d41f4c3eb1cad04761fa811c87830334be643a7afb60b942aa41d789fe13f41d3404d89fe13f427c83c1009a4dec1d0411d806a002c01c8f8d089e04741f68fa31eca0fa40eb8f4687d3002c22784fd09f20ee4abf892283af13fcaea83ff1c0e0f1c6bd411d889e057207cc49f085500d607c803507da0fa47254035823a002c07c803503ae0a2c2ab83ed1c8a113c1dc8455010e114c711445589fe13f4407880d100a1fe4000c0010741075e1f68e34806b047422a828b054e002c01a80f909122cf4524857f07da391471f986d2fb6075c41486e7102217bc0438e691c4512261f68e1288ab18ac37f85ec854f1874b2d41d78016113c31c97db104a221432f8a031ca103e60eb800b1c7600e407c8f331eae113c0ae8a031ebd03e60eb800b023a38ec01a8e6f07e63d6c01c828b1eae113c0ae83b91ebe5f74313950d0b423d444d1965b0df21bfc2808973272100d60eb811d001603e4153803508aa11647ab815d89fa13e40ae4455801604740eb83ed054d114e317955c854f03e422c803d0a960a9c3fe8399078a3912153c62f10ea11642f686e705ce198434e8e4481f313f427c845901f238ec728855d0c4e269caae98211c461a640438e45102620fc24640f988b20fb47af86270aba269cb2d85b73042140434c8f571e3a0b8407c41d78a460476132811c82cb480ca8d415d878a1224491411d802a09240058261023a388cbf3862f05ca075c20c8e450f52113c406947d010e0ee471d83ff1c690476005801502ba115412482e5023a0a9c3178419083e00740b2844f07da3c7473786a101f1059628b82e50b721a6c1ff816508a639b422783b928f9114e0ac845315d50a9e005815d08aa0a9c13087a90aca2094bed880d09c5047615387a9104a2034130811d0aca5f6c2714565901a1114271ceed1ede021c6ea8f56823b113c15387b110821ffc172824909fa13e4a3e952f078a123434c86a1023a380c0958f2488ab098427e84f91d16155c317801d1d563a5422782db0d4203e4731848d107620f44068825110e021cbed86631d3e3a9431b82ac81f313f427c8159091a210c07c415d80161594124857508aa138c0ae83e91c7515d672583ed1eb51596124800b0c5e106400e83ff0aca3ac48d28f3f0aea51f41dc8f848aeb113c7c2456588aa0924271815d2fce38d4172947d07723912271c4fb09f21bbc271884d0f66075c1f98e1883af0b940eb453b8eba25ca005ce5d00163aec1f68f690a763eac132853b1f56159475b400b80163bcc29d8fab0a8718bc705400b87da3da40058e0d0a763eac12685430aba39247d48fd51e9a2f6ca8d4543849a0fb47b4800b1c1a14ec7d585431e9a147440587b30c5e3adc0ec801d041e3cb22a1c00b1c1a14ec7d594e72aa60ffc76f801925ca375c7d4400b8a8616fc75d858529ce5754a8e8edf1f523bcc72e820700161ec47c987ff078a15d447b45bf8a7656247d545858a763eac2c295891d75161629d8fab0b0a3ea40adc0cd0c4e107c7c1815b1d0916167a683bb2a364b443fc88f70b0a150e2a18f688b0b3e4c2bac53b1f56112c21e8f7f1baa3e7a2a1c3ed1cb914ee1fa8e5c8a3b13fc27e804d077a0e82273d36d294a06cc3ae89fb1d09102674188a0872b2b045fe85d519ed0d963968ca286b30fd48bf42f39a823b5215ac9b50ae2102420c86010e6e57cc21a411d8c521682085c00d03a208b408e40b382460484013405f86ca042c02f80b302560bcc273957b002a0ad43b0932b0c4a01f44ec899906b20ace159872e86b312ccc4e8bf5196e0d6467542b580be02cc085932b06ca0ad409582f309ce55ec0d3801512b201f414e87650656462c4de8325057214744c4989d09662fd45c58a650152026c86c436580be02cc0958492856b042cabd9844821702cc297805f06ca010c0d380b30256005417993ef00fa139cabd818304ce14ec29c85bf045e170c4f885430216218425980a5056a0a845508325065e2afc53a952919b232a43e68ce6856b017c059812b05e6069c273853b0a7227c4abd801500fa0d940218267045e042c43084b30b7e170c2a18531284e059400793ef024a10343b0829308de300472a82fb0729042e2df85c30a8600543ae82b506565fe462e84b3081a37f45c28ccf14ca029466e8ca90216330a2a1c5012f7d14ee0d3805f05e60d940218267016604ac9f7812509ce55ec1d5828904ee14ec70b81870dc914ee0d3805f05e60d9402182670166) (ReplayFast.packedGroup 6 0x4e40248e711ede114407b83b9006a3dd2026c0db023e089c28b851507fe10447c583ba807b002c06d811f044e145c09c8049000200e47368f3b009a3cd4228803d1e8504e624e93470e4901360248e6d08a2013400580358abe13ec6c38227023e036c00584fd09ca12744ea80351b09013606d811f044e145c000800b078a057474d8f43009a13940b283f51e8d013606d811f044e145c1e2815d1d363d0c000800b2d860fd40268f46823f0004024811f07e639e208fc11f01b613fc09c82ad1f0a3e5c1e280f71e7e0ffc6bd42ad87e6000209cc0db00160fa4314800d0271047e1568457023e3e12156c11f009239da08fc04908a2112c73c40db8732000406d83ed1ead036e00083ed000210bc11380db055a139400584ff074e047c6bd43a7844e0ab4272800b0ac6012428b840d19fe351c2658132855b089c000800b09f613f41d383ed07ea3d942b187011b6e0ab46fa86891a8d0e9e00083ed01b7012406d8e6e844f089c00084f901322e1c03c8a85072e2a3a113c22709f22c9c1cb8b38844f01240b6800b044e012415687012b5a107a156c701133d089e20a82270092000427c83ed07ea3d9473e83ff093a3d1cbff8d8907723e32113c4fb09f236641cb8dbe81b711447ab40498092105402480db0732002c00083ed07ea3d94380954909ea089c156800d0ac63b1c76183a91ba5089e02484fb09f236fc02484f909f60e5c6cc4049800213fc27d801500be01241138a8d01322cca113c00b0366089c3219391036e27f433842278016036c024822709ca0e9c0db8670844f50cc02f95610962089c394936c836f1a2427340498092103406d800100160fb41fa83991eca139442487a68093103402f81b3002a036c000800b2a4e0124c2f936d0e4214640db83ed085f0fd47b2439980020fb41f98f5a823f0f140b28f5e81b7036c08f83e8844f13fc27e8b311b660d6c69e417b80be4c7a08fc00b0b7205ec2b1811f0c864e44a9384a9001a2e5c71294a4823f002c2dc811f02f7158c37d862b0bcd047e00580db02f6100408f82ad0b72158c11386f5001a2eaa156c4fd09f20e620bdc5b90ac611844a1411f8b72002c2b1840d081e601c2ce801d001a1d5c37a8ad10a8a141473240db801610bc21b840d02f6036c38085b9300d036e005842f080210dc28a89111c22047c15680da886f13f427c843707330e646c94437885e0ffc0058e111e8110be0058e11085a3d041d3442d882a10447c585170a2a0eee0278b9481b7000401c8f791e1e3e347d180db087a4f440ba43a789fe13f46d683971af90e6627e84f9072e36e208fc00b255a0e6408f800b1c2213fc27e83a725d235f21d3c00b1c2213ec27e84f908060ffc76c8d911b26129428b8a08823f002c95695bb073213ec27e811f29e20eec1d38d90823f047c00543e980020fd41f98f9a873305ec00583992b76191495683e9001e0044020842d0d1610bc33a86d90ea63bfc2de840107c510be00585630abe3e8c1e48e06885b1914a59948901fa158c7aa87ac87d3191439343bb89fe13ec27e92e91b61047e08f801101162ee43e3411f8c8a4ab49c88695023e0eec1ff8470877710541f193870b790e9e1ff8ed88733191495681cb1c22306c02082ad04524ba445142ad92b652242e58334849f1ae44ad93f30f3e005a0bdc3f5000104e62af85b902f61f5c35c81390dea1e7a08ec57900c10136380804c810f1e7c2d3404989f613f45a08099152900d6235981710c1001612b82e32b79000672284ff09fa13e40028e4b089600d471a83b9000227fc28d9809107500d672280051c96112c27e84f9009227fc41f87fd11ee386401a8e1327f2002a024ce45078a0f1c728811d1bb5001600a8e45006a384c0248e35000a0f1cbcf8dda800b012471a800d1c8a13ec27e824f1ca215341d3883b107e203441287fd010e38fc21e8399000a10a2043c0351c26002ca3986432a4e1194156849f1c760fac0438e571c46158c3808e250c5653ea1d3c00b006a384c72284fd09f2122c248843d0d3238fc32182ad0caa0fa471d424f809238d42bb95210015012672280351c2613fc27e83b9049e376c02083a710764b441d0804925f50e9e01a8e13049e376c0958e2f024e010472283b90736002c00684fd09f2122c248843d0d321a9471f8e5128e6190c07191f30abe529451f82ad0caa08dc04487da849f39141dc80351c26002c27e84f90066147440588070efe20fc3b7848b087a4fe471f8e19041e084c717892d1ca1036e31e80db085d089e005856303b718bc3eb417b8b7210dc7514175878a4dc201ec3c50a9a5f7cbeb4035806a392c27e84f91c8a113401e81751ca215341e2957f073105d672280351c96113438d84ff02ea05ec38984f903b6033408e8e35077236246bd8a83081a0fc49b98d8a83b7391401a8e4b089a03c427e84f91bb60f1c6c48cb91b090476aea8e3b07d6280c72b4035806a11447224035801600d46ed811d1c6a076c72b870102ca394407bc3bb01ed05962b186272d76013207bc16501ed076e1f58e3b09fe13ec27c8e45077235ec6c38d89093a129420697f72995047684084ff09f2047472b83eb1c76089c1ff857f1b5e3e2c28a842a823b391400584ff09fa13e4380804d1ca20f146bd8d851b12611428a840d003a2794702404d8c4e))) (q (ReplayFast.packedGroup 6 0x16c21b450b89fe005409a8435114913fe0218045026913f64e38cd889f704540638470855b07ec146832c84df0ab43e8826e881f007415143c98c52243a1dec12302520b0a199c0990136255a031c61326c62d42030c015054e018c030800d1c3e18bc380975f26fe09841998ebd077a1624590809915050ef63258b36866735645958d8d069a16243258d38854f18bc03080630e021b1c47380151c623af461d8b2b06c635e46ac40ff986a255a043c1a513062c5a030c6ff0df21e7c03040638dfe1be419980630aba021a031c2a7017a46e42f18b870df21c0437f857b1216145c07f868d2a26018a07fc5e30dfe1be44e987e3080a03fa031c063026d0a9e37f86f90e0233c4abd828b26ee0a9c2bd89d3004e4ddc05e95132b1e1194226840f0b120892199c3bd0dfe1be42ae879f001a1c041998f9d1c010ef638086c686671c0430c86c685b719c4b17803085b31c8439487312976266212dc2db05b200c205ed3090a8e02f475b9318817b02f480780cd261218bc12d841906664ddc1ff93188667151c983923d04c7245c732425b883e151c983923d213e48e41f6922d0832145c28a85b90fae10049d3840313fa4cc4c3186f92af655345eb8589068a34cc590834d1a9d05f603e89dc817b02f491d93090c52151c48b91bd00d205f44ed84fb22f2156c19987a925a2280c91283bd0c76096c1d1417da60e05f491e40bda61202f40bec2650b6102f6034802722f202f48de824925ea1ea49688773245a539c912826301aa54dc7a240bd8ee648b41e4804b03ce151c983923d1d6e0994124917902fa02f473244fb80d2238227ccd1b18ce4032273d89d19b10126203804881d703acb21437185720dc415e44978e8e125a01ac0351591138e1c6876686f3621c5ec84db17890dde17182e50061071e2f48a6d038d0dd61bc837506ee33e2265cb15029215f2258d4a725d227ecb5b897f131241aa117c2a3045e0a82126c66f1301056e29a815b0929071e5208a7f062e29c20adc69d0aa2534201bc4b109c6447c0ad8fcf209600dc31384cb21c6093488c83c7038e2b24817947c8997138c88f815b04ca009a01bd04b223a132c273854d2096138c88f815b1f9e12c42dc986309f2229c40087b31d9e438c1268213006d13e625884e3223e37547f944e789c618bc88f44e387ea412a258d04b07e6446a12dc0bd00e90936871825b049a447a0adc15b0c5e562482583f307da446c88c9115096216e4c318030849b093418690fe89970fb488a44b18ca62b24329911d0d8e3afa254c1e911421c6417a4033807200cc01f8fb0894b0204385415da8d2057429f44938dee1bf4215449184560a8a246cb7f26422e2221ac17f0a150c36186801504c25d7c4a6430d84c2611208bc4352b1a15c400d81172df20c32063c015001a045499c936d0266016c97880c68917315c2594489932e1252235cbf119b6174466b4461919a58aa22cc68b08af18ccab744558e9217aa229c6250855113e1e383c5207d11361e290a2888b3f1412c8fb0886f0154205442fa1d611648d0442992764442213c6f117fd104e0d98a0887d340b42c943bb882a180c27743b194862fec5ef81a3090e4eccb1542bf9d4219c213ec015146d08fe81a823f15560d4c5cc423f86be33ea0e5cc471845036e06d8a1d036905a62829332828709d411f40bb8c8a072c15d82bf022e050c00d80212b76069c50481690dfa1bdcad781a7026622cc13e82a10bfe02ea0e5c14728d619140e5849301c20ec4c6081a723ae022413a865117a90ec624992ad0db251ac322812905f20bec396827519ea1bf421588c30c4a0a821d6c6f502ba0f5c5d6415d8c7e158c33980818cd6020437a800d02ba176447883d682bb00543a980810dea0eb40ae800d16e637dca0c43ad81020034334866b0e62058c4628015053a00740e143ab801a21921d3c00f0032006c11b43a1809e61a20b1c2690b4622e2040c1d50102058c33641f784ce25a20b1d3f901020034334866b0ea607dc0b1801502060e8437b842b11723f821d0c1a7318200343a987091a8a38540b586d51fde218c14c416383ee0204006866b0e521cc4478946902c605840808103046e61ec0598dfe83ef0204006866b04ce069c080810303ee23c4a34823502c208da0fbc0810d7619a433581c281030e840d380150d6a0034334866b0ea602040fb97f910ca141c21583ab0dee099c9a5816c83ef02041d080150d6a1d4c00686690cd655ec45c8289085613dc37b816d254204ac1cf81f700ce0eb420d43a1923e069c35a800d0cd219ac3a985f505322194283842b09ee1bdc0b694c110c60e7e09188ee80030004433439980021e82156c0010f45089e000877083af30544724165834e27bc458415d89d2095208fc6f708550476081891881b7104c06d808524b22d741888b5881ef27cc0ff40db96ae2fbc2098317010a2faa026cfbb1dc61b0c89b404988de0ec201ed2730b5e346201ac9853139002e2af89110a8900260d894f880030004024804d007a002c0048e77088e5f5c07b88271f1220140eb83f51da604747c640098016013401e8001007213fc27d84fd087a0ee401a8429084e002428f88ed074100d6026803d0772002c21e8001007213fc27e8827105620143fe9575073d002e026803d0016036c08f82270a2e) (q (ReplayFast.packedGroup 6 0x5740a1896b09d654b47ea89b317b9050e338963509d6050a0aed4a7181a3f7a05bc1010206051c00f807b0016527c02f81a7064a0a4c6348231016e0ce444b8c1c8287468481b92890b6a477a05bc325001a10fc455812b068645ac2959669071a25d200fc07b0016051c0808103034e007c9989297046d02ce00a841a80f7002c0a381010206069c0e88d4b115a282436e89b0803f002c0a381010206069c00f92c704be0cfc2938c6905b20a5c989401f80160054150862f04ce002c0a381010206069c11882368017040408180b30016007c4eb81d10a7d007e05981a70202040c00f819903a2002c29f401f8016040c0d3800d11ea02dc26493310e42007c0f99312803f01ec05b882d0ce2002c00f814902c20eb405993e10202040c02f94a9252a33642608143179e06ec1be81650d3e608428c928a8287284421340b7869601ee00583ad01664f84080810300be069c00a800d31820a6415181d111de18042228755033237fc00c81490e161c0c0ae80811d4e16244b48bcf00b215240eb821480170eb403d8325016e002c0a38554801701ec1c681a7016e0cac1d680b3001637fcb4c8172801701ec19294a9071a069c05b9843065604ac1d681010206017c006818b03a22c5455d8143115607440c593e102d62f3c25d881d16c20a54a4980fd1c6e002c20b429597d2441205bc07b071a0c94195812b075a02cc9f08101020603c40d38671016e062c0e88b1515760a041b88bcf18d215145ad85a1052a18cc3f2429597da053c30d428183160a046848340816f01ec1958671071a0c941d680b327c2040402f81a7087e1cb46ff8149295202dca2084cb179e09ec14a854513b244c494193df01f502de0598dff034e1cb403d832b0ce204ac1d693e100be02dc5e782950a8a232c5ad40b7825602cc0818015001a2464033807b064a069c396843f029205141c6832b0202017c0b289d1220e14e42e1828d13b233a405b841c80f70eb405981010206069c00a800d05320a8c0e8839f087e1cb46ff83c900f625a40b282e10a6214a4a498bf71bc20d2a1e4c10102060a640e883ad01660f240408bb4879302cc0d3810102060a640e8872d06950eb61d680b30202040c2dd8164875b02cc0808103001a166c563838d07920eb43178abb03a20e7c21f8dff02ba1c744ef89f700ca10c451c43c98b362b1c25e882d064a31a41c6810106e204ac9f080f1034e279c1e4854516b6304c2d08619051a132c3f28c210c2118664f380b30202040c55d8ab503a210fc6ff80eb0885166e00a8a7a8a7f132414c44bd958e147455e812b105a02cc9f081010206017c14681d10b5210fc6ff859b0292419c29f8aa1176e12f445b431986323414188831f1a3d183602f8b86898f534426380bc8c0f18044fb45f986be0d744ab45ef83461df2039c0730c590bf60c482fc8b7f1a1c3f345b98e3e16fa12dc25b140d14de0c585b8811f16f4047418d83160632183c537060d050e044814285c3062c170454780f2151a2f6c249119117ae00689408097012c4b645e98eb244b2175c93d05d5179e9558e388bc71ccc8ab41c5838a2b322edc24912390d061a081988863062c21845d99f1e18321e7c4cd079d175673f896e8b7f1cac4bd44af8b7a12ba182c113060916e60bf89ce866b0cd4a4445b791f639aa2d8c7c515250b860bf8e4e85930b2417090e08b5f066ca3842c78062001c16382d28b4f0a24a8245a3aa26063a07fc5a301fd02761998a4d013a28ba2d1c333013a290a2d0c007295200c22cecbbb240e28f45568e0f111e2dd22c9cbbd072e2f222c4c277048a1b542154445a96a01e405d916084af111412b8d9c885b0ffc2164585817a114401b457d85c600da2bdc2e105be43c22bac9632f89159666c8d5906be2caa2adc55b0ac915c69e982668acb340466483151ae9156e6ec8cae8aaf06740d08a208557244415543078a4e14c40fa83068aab54c4956938e89b30344231c22b04cd039e06680e70c661d7420f424fa05e02f2073c633030e4a4c066807d001a01a4a06855500be3a1412780e7061e04ac194832b09b20af4c4e8e7481cf03340068633030e4a4c2aa8e85049e06cc978807d11d23e7436289730bc26224073818b0ca23ffa073c0cd0c66061c0d980e7001a4a4c742824f137e122c20c80cd1d0a06cc4df843500fa061c15e800d2526093c7ce805f281a4bc420583e52fee1474231914e8aab18cc84644d9a55e12cc02689a912e610e409689fa88c70b4c16b96f509b1002e311800a83d707ac47e802b02f64bea0f5c82f019a15540f58f0d0d8d07ae47e802b001a22ac42f812703d6155c08289bf029213042b241eb905a23f401580cd0ab615540f58633030e118c1508267045625142ab864083d700ac2aa88fd0d8e155c0828555105a23f4090802b03d60754939937705ae39ca2b2c03f0bf1156e066807d019a003447e802b115618bc082855b29d6107a2adc1211bfd155e04081048aab04ac47e45538a4e14cc34381c28a9718042fe85ff236a5a0a2a3c6010bfe57ca153c62f08310a2e33382490c5e0a2c15385ec8517199c124828b1d6e1da22a2d2172bb914fe4f4824b04ae422a264c0150991148e96a85c50bad147e3178e5a80531cc4014840a8a3b00543e4875f083d146e28c90f9234d146612c924e886f) (ReplayFast.packedGroup 6 0x314411b8c5b0126318c11a850f06b631644a78c18846f08dc14b8c62846f02140ab801514960ccc3ab82371892314462c8423036630e423b82b5218108de0d989fc81270054525819b189202146288c5b09a611d42868855112a024c0d88bfd11860e3c4168707061e0b24630409382ae091a042cc49010a316c11b8e590125096e0d48b3c8127021462d805f12ae2ff40798015046e06cc5258c610cb61f241928b6b04b600c498d809329220ccc729425b810a316c11b8bfd18c21f245b5865b002a017c525931f02564f8412d8c390d621214c20425b864a017c04997b30666248211bcc2b00be08da042cc4904b6255c2698295185622bc0428c61063e2ff2042c08518160c445fe429585a606c416f829518c10b7e5fe80f305a6134c4cd84830cb62154419845b05b310849b642d38cf21a543448c0b18c2266c2418855112a2ff418a82c98cb61aaa12dcc4904b62564163c91f31822ff4630830f064a3a04ab8425b98c6096c2688c4884b7318c12d8957052f0db45fe429593520cac063425b802a292c0d1825b061e22bc615832b064a318460594a11891096e0d3800b0e29091e61582378bf22ff211ac50909ea552408f423185a60b1c16f82c883e70c8c2c688cf07121c649b041e383c607ccabd84bb04622f1425f8215178508c60f181f32af612ec26784c517a608560a4948483e7078c02f837883c7078c5778aaf09c22f2a0f1d0ab03e613740f18bc483e742ac55981e389764ea20ebd3650c5a104a0e8c5070db21b2c2fe8ed082e706c41ab882d0db254c4461949328f64d4cb32416b81460a345aa40f58016251a075c05912d1025602f8cc700164bb40a481a7298e05b400a805f14fa055c0758d6302d61b9c04a809b02e61c04c3e80bb0102524c34d80f508520fd4223834682e7002c976805f1ac605ac00a8a7d01d6026c61484b30956193c2ac882104b505ae02f800b034e4fbc69440eb802a017c0d3800b25da4fbc6948d63028a0524a63818302da05ac07584ab0c9e61f42dc89b50a7214ac3468559313a0f5c4d0416b82da2bdc38080bb010205aca4983e482d73ab4166909507d642420b2c3ef1b5505866b5954c82bb4d6c7e083f52075050e352859282432334286411f80164bb208ec8af0976042e005816c81eb3ab406982cd01ea1e441b94103a1e20fac87341018e6a047a03dc72d1c4d019e005866c809f013c01882cf221d013e16682e7000d007e149860c803b2424005c00b009e0a4c00f801d0a39007e00a800d0202040c00f88ab0016013c149805f0835007e005804f050a002c0338267002a0034081810b11ea05240a28161003e013c03d8e612952002c149882d00ce017cb4e8fa1289a14e4c1094930f720474095838d0bce4634674411da52a13045628bdd16f6491400382ed23c5042e027843f0a3901ee005804f00ce007c0808103034e099c142810b24de01ec123410b8a6207ec19291d92ccd013e306804f00ce2574005404f809e002c00a805f0512107a05bc0e70b51013e0d3804f016e007c45e40b78b763732027c015009e017c3b5407b821627bc0898b14809f058408080670016040c0d3800d04ce042c02789f3162a22ec08989ee809f0054033800b0202069c0b0810304ce042c150801f00be003403d85fb046a170c45d8651009e02dc08e8b732925047629c95b904ce170c00a82a10a5214c4aa284bb276a047409081432a5a1f920a1c143180a59ea0a1c00d13520fa4aa14121824226a41a782f28243301407d411d861e0054882848d2a5a26ca05bc00d0202040c0b081a700ce002c133807b046a1a040cc88ab02161f4a03dc01500ce002c08081a702c2040c133810b0542007c68189bf087e063a033c103258e149c9fc9599002a007c502939d0016040402f800d00ce1c2c46c816100f610fc29288ab00ba26ac19d407b80164fe4acc80670e16058408192c7002a2364b2f8527003e28149ce8101034e630499b942f12a20e9c11b81ff16da48c468a818e80cf002c12f810327f2007c502939d0202069c00a800d00ce20b4363812b016e062c0e888ab05421d6c36083a100f502de9ce93f900ce1b1c091801f105a040c963852b087e37fc075814280cf040c963852b27f2007c08081a700ce02dc0909391023a26fc0a1411d825628140e8830512a20472090c0b700ce04ac08192c70a56007c08081a71e9e254408e81210206003442f891901d6016c236411d825656640c58237011648c205bc06702561472033c0b70a3a002c05b8285262e078c1498103002a040402f800d0246019c8ee811c80cf0404081805f002a00348ee80190246040c96385292b3210fc6ff806702920f4a05bc00b04be007c50281010206003405b81d102ba048c1968937073d0576005825f02064b1c293801f140a4e740d38137267204441da807a816f0054150818f0016097c08192c70a56149c9fc801f140a4e7408081a7065a46c49c8807b016e05840a1c44305e502de091800d052e10fc455804f076d01ee114803c803f002c02f8015028e01ec00f843f016e050cacc92a10542097c222957709d9050e05b8015001a04040818147003e10fc455807b00160a84317814304fe099a0a1c1d5002a02dc03d82a1001618bc2228671003e0cb400681010206051c21f88ab024604ac124805f034e))))) (q (q (q (ReplayFast.packedGroup 6 0x6c41878711114210243e78107021a1efc668949308e60d0410b82c3049901ee1958cd9008e00943298007051a0c94187801500f6029c356848514c9029e192801514ba0a3452881e90656336433e8047004a0a4c00381df0ec606c41878891113a4cfc3ee87c327fe536c17a821914c6299c0bc80690bfe09ac15f821d08e60d04b9c407b99b2194c036807b014e08643e088990d5219f407d40a780f6336432980a700da028c0f480fb11361e2c05f8ae300be17bc65640fb802a53f43548cab0cf20024bb394a480f73364329807b072e3112053c397014901ee388806d04321ef43e0933f1132228435684850149011e0128653051a0a4c192832b061e00540238cd916ae2fc45218bdf029e2fac4698591043219f43de87c1267e226445087110d51011e012804700f60a4c00381df0ec60cac0d880152396189448889bd2ca627f408a800913e25d9c236407b851a0c940d880151a564d4c20695f2808f00941958671002a0cac19282930562009400381df0362011c50d807b0322310203dc32b0526011c50d8015064a0ac4012800703be0a343b181b10612487c8e54047802a0cac19282930562009400381df001201f46958be9239500960128293000e077c192832b002a0b4c0128293000e077c1468763064a0cac0d8801500f60904053812525e201f402340a7848250aca7c80fb2cf600d4311906080f701ec0128293000e077c1468763065606c400a861f0c52029c098942b29f20bf401a80fb19b203fc4d98236814f0a4c192832b036200540b5407b804a0a4c00381df064a0cac0d88015035624cc0c194c702ea051403d989d04a20ac2012c293064a0cac0d88015004a029c0b5c12525e201f412840a7804a0cc402f8293000e077c146832506560054053862f179e4184206821d146e2dc455289651705029e14981df051a1d8c0d8989d052a029c31497bf1eee2f3c19c8e20814f06c414687630526077cc4e86db014e17b483080210c3e3422053c29303be06c402f82df0c5e0cfa012c05f0526001c0ef828d0ec60c9419581b1061e00544ab80a70502627415282950db625e4198820d11aa2d640b58b67033604fc012800916c908364b38c7d1292056458d820d1f910cc61958f82850333645ab8bf1029e234c2c893a327124f02053c05f0526001c0ef828d0ec60c9419581b1002a37cc452818b1f06189401a8cd916ae2fc40a780ff0b2241ea003c28d05261d8c192832b036200540078011002607e4003932b0256049412882810c5e0b4c02f840d0c4a59fc01a80a685a70ac45f4893e856333641c98b5685031d8c195828104ab188c12a428180260c94695801503620cac1498011051a003c0fc800702560494128932b01fa0a04b3f83b31bce0ac48e596530a422fa2158ccd917ea2d5c5f8814f090a16448ed4281802a10345f491cb06650946995828d0ec6176c128862f292a2f3a0e9cbcf129638c461f919103a6081c28d4251a65618bc023cbcf06fa441c12182812f7e00d466c869d0a35001e1468325001e07e400982930ec60cac3078015008e4b640f094912b224f84a47852b057a0d1c003825319b2004c0f0852b057a523c9f095912922003c0fc802b05a63ed41a78251056216448ff425184a20cc4af39054869f47ac128909485a72f7448d843905a5001e9f0949125b2001c1a785930cb60c9c5d9434fa9224f8411d948f2b223ed41739110868f004c0f0852b057a4b6400781f902e6001c2a2823b123610e41a38593130e312a1a3c65b18662d8cba38591236d001e11d800682e70d1c66c4047851a0c9400781f905261d8c1958015008e18bc1a7817319b22fd45f8814f11a612147fa434f979e0ef429897bf29264b6c425417386560a34192800f03f2011c005862f0246004c1498763036200547c186251a1205ccb298be9081a24c4b3f846f087e2cf48f94173936644140b989bc868f2d5c5f8814f11a616447fc43418c3e0cac00689bd01fa177a19fc763313a54c414a4237971228dc11b8b708667336446983b117e10c264e884410585029e07f8bdf029e2fac5f98b5720fa0fac05342ed851a1d8c19281b11be60bf40ba8be085d7544c9b28b9e85c3002c4ee42df86de2dbc21d42d3858e2e144608af6852b0a544f142c980160c22163cbc7072e2eea15ac04113f10a5e6ac836716550a5615c85471c4d08de051845482fb2fbc66c8bfb289e2fc20bac00b301503e62e18ecc8077002c00a817c80634cac14297cf265620b40d88285052214741c683250256001401883f50b6100c6002941700864e54018803b07ea434201dc005078a2f940ba87f925a20fd483f83f121ae00ec50590b2807714ac29393010746272422e83f921921a5cb4680f905d500c61fa90da800b08dc8d58295000a010497d805923d2080c095924a800b00141239290800b44ec11b91ab006200ec944817510021ecc00290dc852b091c29a90dd046e46ac01f928925220f140668e9b24b615b414a84c70d8e2a2404d9366852b28f4095809b227650f2123c633016d08dea06804325f601541e091e9046e505c6f3852921ba0fcc947869b0a6908de94884c70d8e492c1058592846b15e415082a304e615c20b6c0e100160412049c7a5001e432a042c015054602144ab805f18b6002c62482c7046a05b2042cc49010a) (ReplayFast.packedGroup 6 0xd1c9ea834f04260dbc03284b3009a0ab40fe800905fe529c1b8827b0706045c25089f307163ce2004c2ad03fa12cc9c497b304f6006c1b88cbf0d6e002412742ad8af218c4311837105fe1adc1564065868e0d3c109836f0c660d1c1a7821306de01940fec6bf277e0e348a5801509c608d415140658b0601740fe806511a21ddc1a3834f04260dbc259804d08560bbc24f85b90716005465c980d06520a8c2788235277d051e1ab824706de4f541ac93450eee0afc1948cd90b22163466b858300ba016446889cb09661ed4a108de7031a1d540a3435986ae4f5402c88d1048e272c08c83590c6a0dc6259804d127a10ac24f8b4a86b30d641b7c7c524ed0d6602c88d1096601344e583592a0a4e6c13c8533169612846f341198966046415f4359809a12ec19494a719b23c242c6842b0a2a0e346794357868e081c10287c524ee18cc05b834f8f8a37121a3c7c5085d080e1018ffc85e70bcc9f7919685f30be49a9434187be0f8429497d8867f0bc445b433b82e6386a199c25d069d051e567814706950c3621682288613228c85c42f18b16163c2c942ed84524dbc45a42dfa6f21a2c01694ee854f524c33889fd07bd0a8617b838b071a1b6a0d7c1af13260e4461496cf20ca06ba131d07307ea470a0f1c621080228e2067c0cf0a2e107a0ecc0150ed22f3431781d90aba098c99241d98ed200545e6862f08320ffc1fc8ecf061a03348e981e32142489c92091f122f640447a2880903b103360668bcd054e0b7c5e68769083e1a8c2a18d3b083e1a8c02c82a105a606cc9d48435133a038a16fc62f17990b6e4b8917e858b0b74162911085a7049c020812b001a34542018a12858701f445292f102a904164178104849f2544196824e857f1f1453742b1ae125022152c35920b90a762e784d528050a1e47584f681df078cb95402d853a091c00a800d1372157c676802d01de0934143429d8c664fd42af8ced030e0054143c41f066a3a12140c7612749095e3a486a9278a144211ec019047a303a0cec1a1033a28b212ac5f70e8e185a128c3f51f7108d62ae82350ac214a412894250032519a128c5610aba0f9a11ac5790db215742948ed10ef61c2ca9880510ac21aec11a8287019e587c798424d801a23cc2744237a6460cea077c5330a7214ac5618f76818733940618d3f105a0d246b140c3905a075459c8d6306be339204dc251105a026c59d823704aa3724061825101362cec00a8a910dae5d7c14281d30132029446f87b90146370c25d83fa8187094467382c7002a2a4404d8b3b0336370409f825501de3724190824d2ebe02642668285064a029468980a303d219f406187870f0a1f7c3cd82f1059a057a077c25501de094212ac09b1676372c1b68ce684a3026c59d8d6506be339a126c09b046e2cea08ec4d70cb9026e02f8dc3013604746b2424b854a08749e74237810a0da4673409b8136007c624409b8492005414e8269046e63040e9957b1b861d649968dc1097e0054548957b1b86068cc60830f0136247c00583251b92344c3a48511257a215442b8069301a20e43ef92b91b76537c23e95d729b61eeca18423799ce0dac6e54219801627b208ec11d042f0c3c033420d802a29e20fdc2670539074e0e98015104218bc6b881fb064a00540e98cf1104218bca088419246a0a7448a8b1d1bde421a0fdc01503a620844a641d38a5e61120d5c07b053105ce06586d9159d05ae475965e829f1b9c16d4145828a5bac2bc975f1cca0a8a0a2d75f001a0a8c15085dd0bca4b8437a8608821f019c0a2810f123e103a0a2c10f26fe1292087c7530c5e043c31980810d81043e04088d8820f124488540fb80f61f22077c32b2ebd022604480910815038e13c8a0901ed02fe0c5945080934c7c435810501c6012203dc62f008e002c14980150256001c0ef8763064a0cac03d80bf01de09549568bcf12ae0a340b98671279e03ec1a98c1081f737ac1ed835681df0a34192832b03f60bb458640bf808e002c149800703be06c403d8bcf12ae04ac1468763064a0cac19880ef017e1ddc36d82ed01f658e466c40fb9fca0db461e40bf8526001c0ef804703620054091807b179e0cc4077832b064a1d8c146812b017e00340b980fb0cee52a4070846926161b74a3d864d0bfe593450c40fba20a1f945af83cb178103be149800703be011c005801500f62f3c095828d0ec60c9419580fb02e603bca9894a9220a207c3f283c716bd03ee192828d008e002c98f81f881df05cc16f87e50c4a11a205fc5310a5214e40fd8a330cee05cc967905080f7011c00582930362048c003828d064a0ef44e885390b8619dc1a1818b10d5011e0238293000e077c3178bcf0c5e06c4192802500f6161c0238293000e077c146832b002a510405f81251266090412b83cb03a502fea4982c2814f043c077407b804a0c940d8801500f634ac087807d026101ee03d8293000e077c1958f83157d01ee02380250ca60a34192832b061e005466c807b170228dc5bd8b710cfa028cb598b89014e226c4b086ac814f005451b805f154a066c04b878b018501ee1958cd9008e0094329828d064a0c3c00a807b14c2329c636867d014607a405386a91122227499f87c304d6092c10b40a7864a01ec653828d18da07a41958cd90cfa00545308047004a0a4c00381df0ec6)) (q (ReplayFast.packedGroup 6 0x56e0ad806703d5056e19482152d9222bc25d815b0a1218bc00a821702ce5b643aa842b0dae2e720b3c7550c4a003408981a702ea4bc403e84eb02ce06349744217842a22bc25d815b0c5e51a20f5c2152d9222bc25d815b0c5e51a422c84bb0eaa142431796d908561b5c0f589cc842b0e1418784590369056e0ad8217002a1d444c6822082b70e148b780150ea208841b3815b063a2ba20adc509115e12ec10a815b115d08861108a8a842b08546e3424185123212112c1a1070a06d41c487f30f16017c1128d7b04d62c82112c1a1070a06d41c487f30f1608941208d7d04d62c8a120c1a107121fcc31784792992194c43f91611c9a1fac3c58241163e2c94a1b8b0084830684135834d1a610896595826b1b0108865df8221063a336a110c1a107121fcc3c582211b4a24146c74221881a017c6c1826b1659082e3179493204907ae24184c283cb068c156805f1aa906ee01689e48287050c4168143069e355a0a1c143165206ec1488d56837706ec0f2975f1b5107960a182ef1651050e6d381bb0136005402f8a871b42068c24181eb03ca63040a18da92942342a0f2c1e51b4107ae6d381431a160c6c16341438376050a0f2d6c91aad06ee0dd8b2919ae0c3c04d801500be069c5438da10346079441683251b4e342c32d8483294219f46d486ab1136610c42c87cb1b3507960dd8b2900be3684187809b120a355a0ddccd706be355c1c583531a6e0db46d481d32a6206ec0e3c645002a0c94695807d22d506ee66b835f1aae0da4042836d1b52074c1a98d372a6226e404d9803279e097c0dd91cb157e20b46d3824b090622da0ddc2c719ae0d7c6ab836d1b52074c1a98d372a6226e436c8369010a0a143ac8157013604ac98f8169105a26cc6d3824b312d02d600a81d30169058619d8ace82b7367c4c7415184ea08ac6514143834e002ca4c40c799ca2fd4b648293198501e661781fc80e701e431980c704921d7c0398113106e06d4995862f01d501ce31980730ebe254406340eb84820f1428d40cd890e118203cc24900f2033402c827325e2553a066c62f07822f3a063c28b019a010c07582490c5e01e497892bf03ca4bec2948e3d048a0a348b088f90c66031c9bb40eb834e002c12480790516033411092f127de56ca066c62f0375031e3178079135e06ea044c63300e700fc3ad84150c5e022485c83ff13524084066807900e601f41448293089255bc363936f25020b243458503018e51cc9fc816104cd031e4d48435197e0adc89784b524fe082c4db83bf2391022603c803f00fa112420a956f0a821b1cc4480891e0a019c07540738ebe01ca044c4372b2a1a64317860f086e3ecc9188c5f03d6464484d8211049e15ac2b7856d0b461c34a1391cd07ea41d2039c03f00f2112420a800d2ade6224063808902a2050c386840b048601cc4aa83ba82874e040ea814282a31b1cab7863f26de1d6c2df85410c5e4a0485c939313ea159c28f82b6818f55bcc44936f0eb616fc3638541007e01e422484150c5e003406384351ffe102c0a892810592056c0e383d9002e440406841c7aade1b1c31f85410865056e25a912f136e08944b190c31e3242b20a8d56f311200fc03c875b089210547ff840b02860d542c08968828713bc24e80eba6de1d6c2df86c7001a13bc301801709e9031e006800b008251cc06384372172171c0a89334818f0b4c20180ea807f00fc20687c90c5e18cc06381b300be0a040a18c5f0782142c2cc93f9082234b40e3931311b2056c65d41f784ce0a620a1c03f0c6601e420680c70286098c02f81b30c4a07dc0c58435050601046fd41f78f9200fc3198079018e050c13181b300fa4bc4006862f0ca23ffc0fb41c780f206d415181c684c706cc3e487610c5e016497d8581008206d421a8fff159628242d38a16828701e40d9840d0286016413f827325f607e450480410869050e20692d50c6600fc3e4814326f218bc72d82631c65050e3178e411f66396c0a142638c5e390406dc3c51f6500fe14081b3081a18bc01f8c5f0b321044918403f818e18cc9bb80db051201e414092f1081a1f243b0862f00d200fc13192311cb60f84251913e84c7164c5d88ba1120628f201fc0c726ee036c124862f0d324de4a828e5b054a5a7c131803f0fed036e063805f081a1f243b0860f01b60794153863326f21b249bb936f0d0e0e04281829921464264795907304d216aa153c1b30c5e0a9c91840db9a5a036a063c1b3081a6254abe857f018d0b861088fb281b74cac20687c90c5e3e0c1b885312b1e0b8406d85c510050b863e4932b081a01e403e836f25aa0a2c57282e115910dc603c92f1265618bc1f1880286df18bc918435992a24dda1abc00d0d010716a4981c4869f00541c28cd706be2ca40ea810f24e50a461af8cd684d70264a40424b9b4e0a445438d9b17760d5c6d4957b16521f24142834f099a0c3c64380a32906026c66b8d0b01e60d4c0f4815f1a6e1e743cc87df267e5b34125826a86af0bbc02f8b28869f04fc6cd87c903a6237c6d482ef86da335a166c32b0f910afe1b08cd484df0dec13742af89060292156c19b03422c3a151cab7013215d2127c54f0b2908b60e9802683fb0abc01b82e3059a45a20a3c43f01ba055208bd31f26d50196010801113ee08b4151401b89d602f2004c14706ae) (q (ReplayFast.packedGroup 6 0xf41fe94ee807b00cc31785a88067074c28e80330c5e32c2019c0df01ca074c0198003252a150c06f81d30d8e33640198cf1076e18bc01e8143198206d416981a100d25b3c3f787f30f7e1e2c99e8ccd2216079cc198b80807b074c0198cf1007a4ddc6ca82b51d1100f606f81d30d8e00cc67883b701ca0d544a881b3060e4f1c089805d00b204cc02083508067074c01380f701be09b40e986c701ca18bc124828504c200cc94a8cd9171606f40ee87b10ffe08b401e81b5170201848e9422d8d8e30241148d9525fe254405e952f202503de132822c81bf03dc06f8cf081ef19c40168cf103a661e43ae82aa81cb33c41dd83b101ca0af429981d3036603da1ddc3b101ca0ae4678862f076e32c40838a3881ef4e6c9b280f681cb038407281d3275a33c21dccdbd05ae43aa1dbc1d30f910ec667881d30762075c089803b02650ec60d98cf0875b3af47c38f4a866b18bc6fa4177a5f205dc32e42bb82c632c2143c2b91dfa0aea006c6690cd6003414383351c3a08a21d3c27b196108860d082208747406c4d643a1803605020e8d299168d05ae2a89284801b00340b54015802a0742032c01500c90e7e006868e833b00540ce42c3802a0b0a143c00d050d041e00a810683f700540fd4145802a0512087c015021d0e4e00a8556872300542ce409d802a0272043c015010d07c600681f081ff005407f422f802a08ba05dc01501750e3e00a8e9c870700547324381802a1de2041c01501050df600a8968830b00340c24379801a19fa1b9c0151de9008e00a802286e300547e1436f802a2e4a1b2c01514450d66006859e86ab00549784351801a284a1a7c01513050cee00688f086730034475432f802a5ac218fc0152cfd0c2e00688c682df00340b742f3801a1dd2177c01514c90b6e00a8a6a85b3005452f42d3802a2982164c01514690b1600a8a1e857f005451d42b7802a293a158c01514850ab600a8a44854f005452642a3802a296a148c01514ed0a0600a8a3c84ff00545294263802a2a5a127c015144d092e00a8a68848700545444241802a296211ac01514e5089600a8a9e844300545154217802a289210ac01514e1080e00a8a9a8377005454e41ad802a295a0bec01514fd042600a8a28820b005451840d9802a2a62063c015150101fe8c08213249101f648b802d0469015e7ed802d00ae405c1018fec80af47141584043971a2a941ad8b7c806306ec29d40299d1a0b1416d4025a2460ee41e291248007036402183c1002a56244d792fb00fa015c02a940d2656545c963825f0a4e14a4295807f1bce009402f800300523b04bca92651da24abcabc8f988053017c196802905021d8434d8625138612547d9853511b21a7465d402983a228e2001c02500be010c97d805500fe379c09692c70a564cac12f9517281a005403e92f1135e562406c8293065e0cac01886a30bd2000cb1a84b30aea2a8425b83b907ea495a012c04325f6015403f8de7258e14ac995825f2a2e503402b801500fa4bc44d7958901b20f04006802502fa0cbc192832b003e107401492af09d62a8425b402988e217c47498028804b010c97d807f025a4b1c29585290a4e545c995940d00ae005403e89af2b12036401280c72f2a499476892af05e5031e01292fb00aa04b4187824900ae005403e832d294e4abc27580c71eb20d94651877b232d01fe02192c70a56545ca0692fb00ae005403e89af2b1203641e08e910a16147433681b3035a01fc084810511b20c2a03fc51d086a006c15e807e835b4cac1e0801502fb074420e4109a81a00544d78358820b1b1c9bb8de9197646bc09783210b22131c2438ccb0dda4a1a06cc00b00860412003c0e72ffa119402d92fb03a60c3c2bb84672ba6282c2d4840d000e06b408480d90f6a62745e7817c835b16a431881410e7a3ddc09690e5046e06b419c8571035507ae022816c80eb005403a83a283a3097c69d4017801a1b5433580171de2035c20a419f863a0c7c2c9418d8ad217aa0a0c07b0659006e00a801b0282103407d8a771a9a03ec02f8b0f198206346a780f3079e354c422837e831b03ec0b3c05f1a31050600d862f002a059c0c6829314ee35540f28067065225dc0cf8d5b0eaa111499682891a42354c63f81410da212fc051849b07da19720cfc167031a0a4c0d3800b27de54020c6c01b031a307c0b38cc1033e0d44690419f9982307c31784452eed06360b3807b00cd059e0b3817580f61d7a0b3c01b1aaa2c3c0b392b910ae06344bb8174831b1a2c194845682eb45640cf416780362c3c00a8d5514ee02643ec80a318fe0a241bf415b8c5e074459b401b82ce005400d8a2506be298200dc15b081a1d8400d832902ce0e140ba818d044a1d2c2b2418d836612c49d4417582ce0e1468c415b82b633540ad816706be2c9a0b3c01b061e056c31780150652017c6d18cd5150a068498687f30fd6059c2ff81751b4a1d542228d351b121e046c9869508561b5c6cc84c505b212620bac05f057d059e02f84148037019c1c281670d3206d400d815b002a4c4c0c681e703424c343f6933f02ea2c9c10a8d7f27fe0d8c0f542158bfe0d9c6d286cb22cd05d6206817483d7090461b41678036056c22b811302ce368a0c6c11302ce2a1200dc3850d1606d434a8175081a006a0bac113082a059e0d9803f026d) (ReplayFast.packedGroup 6 0x2bfc16581c720e1012e02180c90246074c01d81b300be2cdc1bf8d1901860924a328757002e1b64a49817b0742037c7de8fb301d20d640b7934b0d2210ac8c883a70096341c8e383ed20e903a668c80170742074c1bf8b370ace099c1158cb081bf1a6c2eb80d7b01e0662064c1d300be0cc44dc80c3966e014468c40bf9d0a1d74bca825b30b902be7c18228808700ec0c7803d836600ec3168a392ae6017c05f875d0166010c4fe800d10d61b1c7ce8011007a102a021c1b3007655cc05f875d0166075c0858e85026e0444316805f1c8e13cc02182290aa607fcc018fdb177e2ab41ad8b9a808702fc3ae80430a7214ac01681f0808706cc01d862d00be02fc74284f31c8e55cc3ae81d7021604dc088895b27223e744748bf930063a3c0198043015e02a4b9040bf836600ec316803303ae55cc02f80bf0eae27f44358e470022030c24a8fbd24624644107851d121a1e4a061cc6b1d0e0f9205fc1b3007604dc088803303ae55cc05f87c90186584c633929e818700cc0a296030ab6173c18c40bf80be1f2468c40b7820e32c2059c2eb0aee15fc36440ad8f0e1e0c3ef933f0951029e00380668117022c6f3409fb06a588438c86ae810333041cb8cc280fb0024033403da5260f9200bc00d0ea6005c08780be802f003401e8e1b0daa1b4c0878915036620b44f8926506f225646588a3930be02dc03e910b2a9a1c34633811719110036016800d1d0a020400b80b2810333c400687530e1233c49b780c9002e17d44f083e706721d4c36c936f0652278c074808126d619ac17980d7013e029c06140818192005c00680810ea63a1467880ad02520cac19485f52db21c2406f86d90dae278403281210172051a090c017001a3a1405940dfa63e0f9c0fc40c98cd64b1c022801301870034061875301be0324384401781020034317946902ea056c006862f0ea61c2409086690cd60eac12680e90452005c1844121801a4ea2074c033001a5b6401680ad16e604ac019800d018620bc064cf81225e4a02056c033001a19a4335946903850036416800c814326e405b8134801b19a4335800d07560aea006c82d0cd61bdc3a9842b067616b4344868709d22dcc2f08701018619a404086e701920034050823301d2171411c98012efa05fc7ff84b922660d0c0b182010bb21b8447e81b30c920964056895705622f7c2d98bfa81430204065800d0cd61bdc3a9842b06762dcc380813502c6028401f822f04cd028637b8b73001a04d4034875308561a24064808115da12ec0618087160e11d40c48ae705b20264090400d8dee1d4c5b985e10102042c98f817f0686003437b875308561a2406480810bc22dcc085817f06862bb41ba80f10976049c4df80a1029606240438ae7194a0b64659810d027a089c3cc815e831308f4061414b810219ac37b8b7302c6049c4df87530bc2042c0bf834301961c0401f826704ea32c2064c66b0dee1d4c215868916e617840618081019217e41a4835f04662c1457a8311017a11dc59b40c98dee1d4c215868716e61784334866b0192052c0c4816303f9062637b8b7301021d4c2f0866b019208cc215868709d21c0498f8189001b1bdc3a9842b0d121a1c2748b730e02020459b800d05d9062609389bf02c63c5472d823e82ff05fc0c4818b026626fc9b240c98cd61bdc3a9842b06761a245b985e1018619a404080cb01d2088410e85c50472600406483691626072c9c7818902fe04cc01d936483970af400992bf0bb6009c23a829f007e2c5a064c95717c630c4156838f1806309461380a3021a04fc1cc826f108e3b5a061c66b01021d4c41682950566030c0648b1119de0da411981ca82c713fc96340c984d608cc2fc40c380660a543a997230cd219ac1d5809b02c6029418582b3105a0204061824f12022c4459781a104d61d3c1ae822d1672032418881a515f508b63c48510818720b4334866b02c60eac04d80a5061600cc159808106be0da44e08cef041a357411682ab018508b610688df045a3582159c295105a19a433580810ea62bac1778cc306c60d345fa8cb704660c2c1d5803319ba026c38484bb0566237c671822d92be08b2119c5e1085607b4119833a856733944be82ef02c60eac052809b05571e244974295905a0a54661808115d61b6475942958db220b4040826d99de09ae1a4835f160508f60408385072e2cda11dc1d3070508de7be82c8845b066c13541e583420792110c0110479082e36c889e837b194c11d418183020bf2002c0052085069619482de83070924830414989b22b3a0a2c4f90451042e0708a1481ef0b5433240bf99e24572055c2951abd016e3598f76809b3c240264047800e02dc00e40098c1a001e00592ed26d6002c00392ed0292060c0d3832903aa1d6c14a810b021e12ec023805f000618941878bd7056612ccc4e87e8800f02fc08584bb0016011c02f8cf1034e4bb4a6393ef030624cc0a4801d00d2000c02d8141312603dc0559323046e57d41f3989d028a001c004414597e225dc16992bd19a90026187800b1aee54a400492b08157069c7a993e5076a14cc05540f7b0fa56a49f2885a817f017c20a85ff0216002c9768183017e102c2e0820b2a91039631a8452810f0d3c0d28221010d01861db8cf080bb20b4658403d8c5e074c0a2403399e200cc06f862f03a6)))) (q (q (ReplayFast.packedGroup 6 0x38e0038af081bf001c65e40dd800e092a06dc007193d035e003820281a7001c0dd40cf800e06b2066c00719ed032e0038dce8187001c56e40b1800e3472053c007169d023e0038a388113001c6da4073800e1c042e5807300aa1394aa69347050602240fd408b800e32c2044c5cb0dfa00340e24073800e01cc5c3407b800e2562039c00d2926172c24986fd0dee141428b80df060657fa037cc6516a6089202ed5310eb20c944f14059800e017202ac007170d010617b8286807f159c9b48672807309e40c2402b85ae15ec8d5401b8256024200cc911038a005cbd7400782ea001c317863300364a7c01583a1002e14b468c4011808604d2003c02b00f600640088007019d004600886330526001c00c801707fe006c01f401980220ffc00d80af07410046015807b0022180496a801925d6170414480e50e420a0c05883e10316047c01c81411ef6032a01cd2d500f60044144860100324bac2e082830316047c3178b7302c1004603d801125aa18bc0fb40198a9600643b1838b051a16940c085bd011e035a00cc041065a006414c862f00aa1ad4343803902c1015600c8041065a1d6c2a58c531d5e4c3c1a5404180320a6417f81f5007205cc0724039a686069c071401980224b544ae4011882a00ac00883e30a524d2c1a086df00f600e48a5981d036627f406e8d18802300ac03d8039068218bc00880192a2a4e549638527082a0ecc003887f007f08a468c4039a82e14a41f1884f011500ae0c7801b8c5e183c03483550006029c02a8041005601cc01f803724620764152811725ba5764b4f803907ea48ac0908d2f0036175431a8502807f05d4015803f011201cc0538055001e000c1aa81b500b2030c6148ba9051218d4319806e818701a40618c2d055a0dbc06640c380d20a2431a863300de0dc415f80cd0b2501be317851f2bea05a403782e1232101be31795d920420844739405980d2029c015803f00e602240da806f033e3364191848700b21d44043851310ae4ae4144827d10d22d44551406f8056022401f819f19b20c8c5c4402b8c5e01bc24a86331f660f1405380550c5e01bc3198fb3000618d40208ead2322463c015841500f60c3cb95801b040e24e41d085ff025a01ec18780a70c5e065c4c283a305a241c2037c02b082a100c6f3807b014e015400780030c6a03e425788d101d500ae092807b014e0d543b0840d274a00ac14480c3082201dc96a83e109ca0d1403740c38c5e18cc7d98495078a00ac144807b014e0dfa015c6330c4a029c02a862f00065ba43b093a5081a0104015860f063e06ac6f382490822464424a8ead1f66030c00d950504ce14dc17181dd1c121ec4838879501a611449be40c38c5e036c24a40558c6605d402a40598b260e0446a846116d1015607d808925f6030c20a81270bfe3a2402a8059000604dc493954d01f2217c09c81b50aea39cc012851f05ba070209cc635105e4ddc00d8d09300504de97d80550006016407540fb8186105497d8055024e01640018de700f603ac07cd183124d03ae317826706f9030e97d805500b23a24001862f0ec200fc01d80fb03660c3c6f3862501d606ac07c8569031a099c6008729130a030c06881370466139a07cc03f01d606ac12492fb00aa379c2068761274a10443128003007618bc744826718021ad41d085751ce600940ac84ad092903ae001803b25f6015401f8de700b23a2441782890c0e03e407281390d6a0e8431780eb0aea07bc012413985124bec02a803f1bce0164417860701f203943b093a5036603ec001862f0ad204e4272815300dd04e697d80551bce016441782c32e86181419d839e826f000c744916500d221bc1b289bb0101049e2ff8436819f005c5674091b13a2b2406782fb024e4c8cb5b86e301ca0242093d89d1592033c19492e9127e00cc1bb96f509d6017c8cb805104d903560a88266819f2b24985832d002e0ddcb7a919703aa3502048c95927ae32c203ac06104922b1a029c261004d00e64898039012200cc918403980a60a2c01c905d2146153429e90732b7e2d7c2b781d90f521eac11d92d10eda48c42cb842d0c1e01d484c405380724174851854d0a864294067853d20e615bc91880d52b7e014ca9f40d58a864294124894b04d2174ca8e85ab2131033e2a180912461014e01c905d2a3a4b5484c83f900a621b42e990391015024606a809113ea09cc10f82492a8a4294067954d003618d437190f681ab4174a73909921460a2c01990a5019e183c00d863501aa2f3407483552bb2140a067c5c9179a2e1c284814300724174851854d29ce426406780bd024e04e484e83d108be10f42c687fa824f02f41d690a70d8e517201cc03920ed048672f9246822f091c074410f957605d414c403d99e218bc01e89f882170ba401b40e984a200cc80a40c984ce17d2025c03b0086012c06481d3091103260218123009600ec03b81d3036603740649281078e057206ece85061a078c28040c9861a5efc06f407783661c7c2e080df2749012e021803b009601ec19286a30eca28e403b81230366017c29180df080610042e083dd07b2037421f81ed02a901de195832500f603240e981b300be12547de8fb312722e2c93d83690d620a14074934b27f214ac29a8677059e1a7403b907081d301ec19581d31f662e2cb7491911bbe) (q (ReplayFast.packedGroup 6 0xf1455f406f812609240bf806f3182025c00589ed01ea000c1aa882f082a442ca0f824511ba14e4160886101b9025e0c4806f8b263e0c04982492ebe025c05a806f0411025e2c98f8300ea024c12480030baa14f4037c0970ba201ba066c055000203340b340fd849200d403d40df80ea024c01a914c805700ac8bf810b249503361b58020816b01d40498ffb10a5024e04980df0169024e066824900f60edc066824900f64f841e187c92922024c1298021037a0ccc0de82e72091038e13c935281bf0924139810e819b33c406f8bcf049201ec066877700064c5a06fd7eb019b033412484150e1a043a06ec231004102d612480b4819b033412481df019a0114124807b0006088c71540cd849227d405ac0b5179d03261bb96f481532b24010408186da008203ec001004201f41b6818a80fb01a419882cd0002008403685930ce258f4604402180fa026c02a80c901020b3466c807d199e162c0108001170a01b402f8aeb0152018a03ec055019202043e480dd00aa032404082cd00fa58bc0008033019a19c466c8021064a3e0c0908991252231b4142815a81bb01f402a80c901020b3466c8485019a162c7c18ee880fb01f402a80c901020b3466c80cd0e8e0084000816715e6066c06e93ed18e20a1407f815328e1033602a805f00aa03240408765274a015406480810f9201540718001019a032404081b90eca0c941ad80df09e655dcc01814d0a465d3c79440c980aa03240008b8d019201f41b38aa481bb01540008b8c8193032402a8001019a017c1b380e28193008402a8001006606841c280c919b20484097930d11061fbc0ae87bf00da086c02f81cd0292022a064c021019223fc3f8887d00aa000402f801506ce173cb7d8ae881930154000831700be069400a836715c5008602a8021059a000402f8364804303f402a81010102008413e8081025e336406e858d01fa015400082db01921bac441410189761a8a07ec27d19b203742c680fd19b2037402a800105b6173c3e4830f0c2621ec43c889511121ba439f865705dd03f60408cd900aa000416d807d07260bbcb1780c98102037402a800105b61d040f9827c815f4dbc01688e88157026408e40a1802e46bc0ea87ae80a3517c154402180be0e4a009c01300420d5c0218132809b4ab480484688003012c0004035905a3e0a00cc0331d5a125429a91911bf23eca000c001002e4ea427285170eae023c30580b91312006409a94f90262044c08080171f061d5c9d48517130a12cc01a8139009d00d604d803319b23384667858b08fe0c340b5401980024ea428b84e50eae023c4c480b90c16005c0198003048e006446c803509664db466c8ce10136333c2c5847f2c0d00661238003002e01cc0924001a75200cc3ab80190e0a1b4c028957b0002005c28b8003285653e4098848b022601347c1830d253d013604d801701410066abd93a90002005c27285170eae01cc37b949301fa00642b385f3037e48441ac8645000604c49b580af02264e3c0a1804d01430dcc064404d806601340508b49092902860798eac809b050c66c8ae919a2334c24b8cb48003005c9d4803309ca145c3ab957b01560284123870500a253e409886cd009a044c00040ab802e4ea401984e50eae02ac96d807302965df4092c033027e04920a5d3a9002e1d5c01980ab25b6524c37b83590a56139428b814b13e23d020a5d3a90066005c3ab80ab25b601cc09281a90926119409fd133132a3ab2092c09b1d5a46447d982e3104502ae00b803301fa236405594a50752023a055d3a900661d5c00b80fd0e0a1b3402884e50a2e55ec02680012906022a000c09b014a17dc1bd80ab313a3364654902715d60bbc6708ce30e8e066c051810d027e0002088c591030103460c882f8807f097c01f40c5934a44ca01bd435006e16149fb4097814e025c06b40b78336031203bc24900f500960b3814b0b22058a00ac025002a023c032c12506561d740d2805f00ca03440ac81070e1a01dc281406586aa20bc1958e850eba069402f84050eee6224203842b1bce129c05b8154802b009419581d303663a140d2805f02ce0614025808f026204440ac807b00ca506c00a814880cb182c114870d2f66140403295d8830b045405f8cb8804b004402f882f13ba1d740d9882f030a02cc001805f02ce039c9bb8e730aea009416e82db01322bca0c7c477073906160db81150309059e0c5818702ce36920c6c2690115062e0a18bbf03160c3c192832b1a1e36ac707867d0b1a58d4354818d1122349c645418d99b6061c6d2805f165a0a141b48c3c8317061c3e48da483131d9424741878a1201520c2d3270a750606178816882ff092408740c997362ab41a98b80800f001c064417b800e11ea05bc007016d028600380a08287001c0a14015800e00520bac007067d0196003806482e7001c0ce409b800e026a083c007020d05be00381fa82d3001c1634165800e530a0b1c00702c90216003808482c3001c1c8415f800e481a0aec0070f1d056e003846a82b3001c4f04153800e0e520a5c0071615051e0038f028153001c0544145800e22da0a0c0070e7104f6003927a8273001c5504137800e0722093c0070d61008e00380228243001c5c5411f800e061a08bc007138903ee0038b0881f3001cb9a40eb800e5cb2072c0071db5) (ReplayFast.packedGroup 6 0x1a4008803d262e16346788c750cfa0084051835318f660fca988653005a01cc2a888e28147055c05c4011800a033c0368142800b0014008409faebe0c3c157809e80231a64045810f0022007c0a1827f190a474456a40058042028c34c805f000a030c05280f30096053a002c0010066008405186590d32173c3388004814700040518166817b43bc87d82051fad02e664e836d15b502d610390f4816300848e5844b21da01cc08140ad8042627498580c881535d7c0568223000602c4a13882d161a02a2058c1b1241502b698b8305021e007c2b940a7803e2b6a051c08b059a009204ec08b013a2de4166802516e9027604580a5059205a43a680bf1546134c01080f3046e05da04dc3b90179022618e802080c703ac12f8b190505014641680248087012c02a402580420144008805500be00047c18cbb008600941b6811680a30144008805500be000465d405180aa017c028811700020204012405180aa520c01080110b26015402f800100a2027414280a300c6035c04c80a680c7026c04480628147223413140518022164c02a805f0002025c028809b014602240318285054e255c0b285ae80c7090456f80631941028e1318dd11686066c2e794708137085457e8d1f00c701b403140898bee0c4c08683a503d21a0c3f0840910fa4b1411240518022164c04b80d7010a032c05880b9050a0c4c08680ad01b5004602a80011f0602d400880510086008407280f92915014602a8011016a017c7c180970112026c4ab82850086017c0108321000201440518ad908fe0332051c0210cb2017c01083212e660eba028cae1168a17dc028409b81121d1c00880b500aa00047c1809b00da066c9f680c1050a008404083210086028c64c40c1813602240368011016a01547c1809700420c8404080c50087010c02580c1197103160008c5501470aa444d878b16a1010e02189f88137015404b809b0002020415b409b81121d1c00880b500aa000414280810546026c06c932910ee349c4a98234813717dc010832100a1022602a8011016a00047c1808917962f743388485250d0226010836d016a017c000809712ae0b1455c828500422a8c12a8659014621ec09d8271112a2ac40f3988b154e19f418a915a8023015402f8001013600446038ab88023026c02a80110046022c04480c506c20082062c0230646017c00081051256121459f409b80460d7c010408980461d2c05a805f000205a40b983230712337c3f787f303ce22543c580c5070e031c04d8088818f008c08380fa818b0c8c000809b01a50046011874b016a015402f8001002205a40b9806d06460e2406987ef112a026e0b8809a8023008c02a8011061e0314034805f0002012c65c80c720ca3b9c0828109019b19ec0c940c788fe03641b38108818b01a401181b300be0004036892b08fe012ca7c8bd106ce2ac2008c06900220152060c003036204ac0108abf038e0ddc8b640bf803e043a05cc06d018102562c68e670e32095a037c4832b6a266a032c0030199008e02a80230002019403780950b1e01b4063820d01723e0c0be84851dd102e6032800100de008c04a806d018e0834034875d011606cc0258011011e173c65c942b03a6182c06240958002059c02f8081161d01be011806500de163c00081670b9e0a443a0809503ca4d046a68077183e161c6a784db00be2c3c04c8b5128da0d6c3c2878b18fe348440a8889110208ac1fb8615079a1c5c55481950de501be032800101720a440b3806300dd02e60328001072e02e405f80631ad102fe1cb820c81730e5c02f8b10812b04dc032800100be02541488167161e018e2e78062812b025405c89f903a604dc7c18fb311ae023a05ccd6d00be04dc7c18397219a2c4404c820c812b00ec02581371f0640cc0d994f91ad901be02f8b0e80cb026c1cb8142807b0c840104023804602e45d7402382d22e840118699026e019403785c9007a2e9c02f8aab174a1d1c32b84df29fa224c44c888910fa534c379403d80de074c01e406f80ca05a40118699026e3e0c2e7805f06e24362032cba902d2008c34c81371742121c15f902b0d4d008e0c38065174e164c5d481a5171e1a0c0868e85097600045d782bf012a2aac0b4806f16ba02fc02580990b9e0cdc1ad8b990456041c01181e7079a0fdc40b88190fbe1e3417a811b16a102fe5d082bf02d22e8c0c7925280cb164c34481151352617c06e8ba9000206cc0d284fb00424c2c5d081b7017e0614001882f00ca574cc3e8d7681bb03745d08481174903762c989a90736617c34482bf02d203744188833103621543cb97a517462ea4b5580010eba06cc74284fb167a0194a7c40dd8b26617c2108187012a2ea45558001175e008480f8ba4819b0f9c045409780de033405a80dd0d323e0c04b40dd80de1a647c180750006146a05cc00100a902d634c8110812f01d46f5825d089e3c1a037c24900f620b4124806f00f5024e94a802080df01d407e809700de000c010851b06d204f2037c06f071a0e2c07e80cd00ea092404993e1292207840ef810f06020084293800f064e0ecc9a480b91309024e07e80930b26417c06f40978b26025c03780fd019a0924192800b004227b405a9491148e0c9a05ac06f064a025c07e80750305025e03780fd019a000c4178325001600844f682b92396))) (q (ReplayFast.packedGroup 6 0x5ec0588138801b0044195818b137a002c0018021001a0db409e40119a32005c68c80010016022c03d812b025a000c010830f065a009c0488065002219140a88fdf09d5004610587b68017002c00c80108017004401080290026007400b809700160c9400f89ed148e5244093804e805300440108013003a025c00b800b003e005409380bb157d007600980110042062c1b5801f0432023200ad65f00ba6272009c05500220084000818b059a050c192809709fa0db44ab8217155a2be414287cd0009004600e80070022048c09480130b6e08a40228048802700ac0088129067a346400993f9008a07ac723808b065a236401c401380220c3c0a1804b010e004c045832d004e13ac7a9918900e64392008c021061e00a400a802502b20ca40118033285608a404180108067001c47d96c9014100560008025002a00be1b08022805300a4010402b802e3462014c29b06fe1edc9b594790115009e00381412339004e04b802880231ddc0a3400f802e0522006c007234e1bb48d44007801e074c003800d039a0184029808b012633c4000856303b6074c19a808f00622aa2007c021001e001c0e68011005a4a52008c00f001a004c01380f5039a099c008822b050a08fa009c021001e001c01b80130055003e010800f00860102007c043001e26e4040400f8042003c03d882d00dd003e0e696e9001a3ebc003824925361ec43ff800f0596472c0178e9700650106003989f001e26e410992188027083c0094037801a084410980e88067001c17191108057003416b80e880270b2c902400f800e003417182cb1f99001e009802b1f06001c416807b001e00cc0e683e6800f004c0198021005a073401b837700e2001a01bc00d039a0b9402b402b80263e0c00780130056005c41680471bd100ae416807b004200b400681cd015e4d9402d94ad1d69004e007800d039a004c124807500ee009c1c5838d064a178c13b8bce8027003c0068013004200dc03d838b071a0104026802b255a11a413d894880570084171837701c600aa026c0410026074c00681cd05ee1092020c013006e01ec01081d3001a0c944168025009a010400594a912ae54c490e404d80f60c941c5864522d501060e680ad287900de0108013001e00341428023006e4d140208ec903aa005c1af836104522cb201bc013001e00dc01081d3001a0734171894900561914028402b801a07340154037801e0a14009800d003a00dc19680171bd100de0078285039a004c0e982f70652009401b8645009a014609480d4809b003400e800f26d619c4a3c823e806f00840e9800f00a2462493e83f530d9004e0068027001e07341428013006600dc23195ba806f0084011800d039a1b1c0cf80e9006e0b9403f403780ce4d9411f94791bd100a65f481ae801f0734008803703a6022c007802d009a01c40b7400f8022022c007864513160044045838b001e03440068130801f00a4008808b071a0e2c0e68037001e00840e9800d009a252400593170bc62ab4b2f836d177d01360e68325015900de006808b006e013402c8f77262e19da026c011006e022c150838d021e0924010804d004a0144322898a80a300344a4943c809b60e40264037804200dc0168376806f004404582a1021e0924010800d039a00a4171943d005702f410983d480530144045400f804203b417b828f00520324070816d001e0742014d4b3002e567a008c51d0115003601d806b001a004c03d801100330cac012401380420b5c2be400d80760924010806b00d2004c0968169048e00340128281003200a400f8285038e2ab40b0921923a200040ba4029861e0024077800122dd00660358025039a091c0108019287a04641ff808e801b0734019801302b20cac0048029001a0522014c01300420cac04a4013839a23f41248033004201ac21a8fff048e5ba494d87b10ffe022402a80010366004c504802b1a5600a4012815e805700840e682d70056026c01b83f5089902261238021039a1b1cc3c805503661d749bc801312220af40fe406f804a0042035c03b004201bc2be806b0112008a037c06f00d601ec04581cd105e0274194809904560ae204ec02100d604ac0e6809100d601bc417807b011607340e995a91a2251e4338409980f6074c133406f80420264016806b00f6022c09581d3039a0f9c17182cb00dd0266095806b012b0734048406b80d207340d88021039e1474095832506560cc40128143012a071c0358abe812b1474095808186ee0082039c08b07ce01ea037c0b5243101ae2c681270486343400f8285027a02dc002403d850a0012008c09716bd001604e808b000a004402c810f003e020456f4011800a00f400880591942000464d403d800a090400b82a28023001404580112ebe0084195803d017e2b7a01ec00501b61d3426b809902ee03cc0524011800a022c4168ca0800b004401e858d00e60a740d1800500d61d1c034808b021e007c04f8ae10132135c05591f528064fec0bb81790e32173442a80f10fbe088c63b831b28fe025403780f6813f022c01e80110b1a01cc0d1809e80e71a64039403d8d3200f4039c02504fd00f6045803d00e6029c08740738022163400280690116000402f8ae10b9e184c98b887b15a6225433e831b22b6008201ec03d00420004002806d06da322a01ec08b000a) (q (ReplayFast.packedGroup 4 0x74c004800f005a3ddc1238011000e001432c85cf0019004600581b900be0c94008916b00fa2f02009c51d0015000e00180848023000c4ab400f80064b62005c00300f5001e00182b6800b0a9c001c0050a3a003c01280071f06000c00280f500160994011801100025a7c09e81451d5204e2008c023001e00940038f830006001407a800b02ce21441b38297166a00fc09e9858801f005c416800f02ce00bc010400f800e20b401180170006001407a800b01d237a4036832e8017001c001800501ea0084007802500165d7c01e80190f260c844e3400f802e20b4011831d1bd1001e003882d001e00440038021000a03d400b829a8023001c00280550eba06cc01880b3002a039c008400f8042001c416818d105e0014057803b086a004c03c4007804a3e0c01080050a3a019c0da8023001e0d7c09e400583a60024016803500420014001801a800b074c0048035031a001c9ce942b0009001e0e980091f060ca401a8047004200b408f8017189e001c33b8bc1078e0a6a003c017008e001c8cb401984d202a2002c0630009001e0038346802b001c7394013a95a0012008c0072bd1003e003917c801b001c8d5400b833e008a004c00b00060034012832b02b20024007400d8012001c005812b025a000c01080110656003400a81c7157e) (ReplayFast.packedGroup 0 0x25c00580210006015400082cd0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37187 : (runProg 6 (evenMask 217) (s37187,get4 s37187 0) p37187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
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
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h34 h38 h70 h76 h84 h88 h90 h94 h100 h102 h104 h106 h108
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s37187 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,Z6790,(R u1 Z3 1)⟩,⟨Z969,(R Z4672 u106 106),Z7488,Z969⟩,⟨(R u104 Z2006 104),Z5340,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2841 127),Z6018,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3831,(R Z6934 u70 70),(R u1 Z199 1)⟩,⟨Z1171,Z4858,(R Z7844 u108 108),Z1171⟩,⟨Z2253,(R Z5457 u106 106),Z2253,Z2253⟩,⟨(R u63 Z3036 63),Z6166,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4161 u106 106),Z7080,(R u76 Z486 76)⟩,⟨Z1377,(R Z5128 u100 100),Z1377,Z1377⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5605,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3220,Z6426,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z743 79),(R Z4400 u90 90),Z7237,(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5225 u84 84) u90 90) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),(R Z5766 u100 100),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3375,Z6672,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3684,Z6855,(R u65 Z28 65)⟩,⟨Z1037,(R Z4754 u90 90),Z7631,Z1037⟩,⟨Z2083,Z5365,Z2083,Z2083⟩,⟨(R u104 Z2891 104),(R Z6042 u70 70),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z300,Z3868,(R Z6978 u70 70),Z300⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5057 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2328,Z5508,Z2328,Z2328⟩,⟨Z3087,Z6204,Z3087,Z3087⟩⟩,⟨⟨(R u76 Z593 76),(R Z4224 u84 84),Z7117,(R u76 Z593 76)⟩,⟨Z1409,(R (R Z5150 u100 100) u106 106),Z1409,Z1409⟩,⟨(R u49 Z2514 49),(R Z5653 u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3249 127),(R Z6474 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4458,(R Z7286 u108 108),(R u15 Z766 15)⟩,⟨(R Z1787 u33 33),(R (R Z5258 u84 84) u100 100),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R Z2694 u100 100),(R Z5783 u100 100),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3462,Z6702,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3730,Z6882,(R u65 Z63 65)⟩,⟨Z1071,(R Z4782 u84 84),Z7682,Z1071⟩,⟨Z2140,Z5393,Z2140,Z2140⟩,⟨(R u113 Z2943 113),(R Z6080 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z3994 u90 90),(R (R Z7022 u70 70) u108 108),(R (R Z376 u24 24) u40 40)⟩,⟨Z1287,Z5076,Z1287,Z1287⟩,⟨Z2351,(R (R Z5532 u90 90) u100 100),Z2351,Z2351⟩,⟨(R Z3118 u108 108),Z6242,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4282,Z7169,(R u15 Z634 15)⟩,⟨(R Z1495 u94 94),Z5178,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2538 113),(R Z5692 u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3266 63),Z6590,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4525 u106 106),Z7340,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1827,(R (R Z5292 u84 84) u106 106),Z1827,Z1827⟩,⟨(R u113 Z2743 113),(R Z5844 u106 106),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3512,(R Z6727 u70 70),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R Z6909 u70 70),(R u65 Z128 65)⟩,⟨(R u88 Z1106 88),(R (R Z4816 u90 90) u100 100),(R Z7808 u108 108),(R u88 Z1106 88)⟩,⟨Z2212,Z5415,Z2212,Z2212⟩,⟨Z2988,Z6102,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z440 65),Z4044,Z7040,(R u65 Z440 65)⟩,⟨Z1304,Z5101,Z1304,Z1304⟩,⟨(R u38 Z2368 38),(R (R Z5566 u90 90) u106 106),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3165 127),Z6292,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z704,Z4318,Z7198,Z704⟩,⟨(R u30 Z1513 30),(R Z5200 u84 84),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u113 Z2571 113),(R Z5733 u106 106),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3298 127),Z6620,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4580 u100 100),Z7392,(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1919 u102 102),Z5315,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2792,Z5964,Z2792,Z2792⟩,⟨Z3577,Z6752,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3649,Z6815,(R u1 Z9 1)⟩,⟨Z978,Z4684,Z7577,Z978⟩,⟨(R u104 Z2013 104),Z5348,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2850 127),Z6024,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,(R Z6942 u70 70),(R u65 Z232 65)⟩,⟨(R u88 Z1212 88),(R Z4866 u100 100),(R Z7848 u108 108),(R u88 Z1212 88)⟩,⟨Z2263,(R Z5471 u100 100),Z2263,Z2263⟩,⟨(R u127 Z3050 127),Z6174,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4174,Z7099,(R u15 Z524 15)⟩,⟨Z1390,Z5135,Z1390,Z1390⟩,⟨Z2454,(R Z5613 u100 100),Z2454,Z2454⟩,⟨(R Z3227 u94 94),Z6434,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4410 u90 90),Z7263,(R u79 Z747 79)⟩,⟨(R Z1631 u24 24),(R (R Z5231 u84 84) u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2662,(R (R Z5770 u100 100) u106 106),Z2662,Z2662⟩,⟨Z3395,(R Z6679 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3701,Z6861,(R u65 Z34 65)⟩,⟨Z1048,Z4762,Z7657,Z1048⟩,⟨(R Z2105 u33 33),Z5369,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u88 Z2898 88),(R Z6051 u70 70),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z328 79),Z3880,(R Z7001 u70 70),(R u79 Z328 79)⟩,⟨Z1238,(R Z5061 u84 84),Z1238,Z1238⟩,⟨Z2338,(R (R Z5514 u90 90) u106 106),Z2338,Z2338⟩,⟨Z3093,(R Z6214 u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u76 Z603 76),(R Z4240 u84 84),Z7150,(R u76 Z603 76)⟩,⟨(R u76 Z1430 76),(R Z5154 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2526 113),Z5659,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3253 127),Z6488,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4482,Z7291,(R u79 Z786 79)⟩,⟨Z1808,(R Z5264 u84 84),Z1808,Z1808⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z5787 u100 100),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3488,Z6707,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3738,(R Z6888 u70 70),Z88⟩,⟨Z1076,(R Z4792 u106 106),Z7686,Z1076⟩,⟨Z2146,(R Z5400 u106 106),Z2146,Z2146⟩,⟨(R u113 Z2953 113),(R Z6086 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 Z385 88),Z4004,(R Z7026 u70 70),(R u88 Z385 88)⟩,⟨Z1292,Z5082,Z1292,Z1292⟩,⟨Z2355,(R Z5539 u90 90),Z2355,Z2355⟩,⟨(R Z3122 u108 108),Z6248,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4292,Z7173,(R u79 Z648 79)⟩,⟨(R u30 Z1501 30),Z5186,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u49 Z2542 49),Z5706,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3270 63),Z6596,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4534,Z7366,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u34 Z1834 34),(R (R Z5296 u84 84) u106 106),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2753,(R Z5850 u106 106),Z2753,Z2753⟩,⟨Z3521,Z6731,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3774,(R Z6914 u70 70),Z141⟩,⟨Z1129,(R Z4823 u90 90),Z7812,Z1129⟩,⟨Z2235,(R Z5419 u90 90),Z2235,Z2235⟩,⟨Z2992,Z6120,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z449 65),(R Z4124 u84 84),Z7047,(R u65 Z449 65)⟩,⟨Z1308,(R (R Z5105 u90 90) u100 100),Z1308,Z1308⟩,⟨Z2384,(R (R Z5570 u90 90) u106 106),Z2384,Z2384⟩,⟨(R u30 Z3184 30),Z6316,(R u30 Z3184 30),(R u30 Z3184 30)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4342 u106 106),Z7215,(R Z720 u94 94)⟩,⟨(R u30 Z1517 30),(R Z5204 u84 84),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R Z2593 u98 98),(R Z5737 u106 106),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3317,Z6627,Z3317,Z3317⟩⟩,⟨⟨Z922,(R Z4624 u106 106),Z7397,Z922⟩,⟨(R u38 (R u34 Z1929 34) 38),Z5323,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨Z2801,Z5978,Z2801,Z2801⟩,⟨Z3602,Z6761,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,Z6825,(R u65 Z20 65)⟩,⟨Z985,Z4698,(R Z7607 u108 108),Z985⟩,⟨(R u104 Z2066 104),(R Z5353 u100 100),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2880 u40 40),(R Z6030 u70 70),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3858,(R Z6963 u70 70),(R u65 Z239 65)⟩,⟨(R u88 Z1222 88),(R Z4886 u106 106),Z7852,(R u88 Z1222 88)⟩,⟨(R Z2267 u12 12),(R Z5490 u106 106),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u127 Z3061 127),Z6184,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4190 u84 84),Z7105,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1395,(R Z5141 u106 106),Z1395,Z1395⟩,⟨(R Z2478 u40 40),(R Z5632 u106 106),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3234 63),Z6444,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4422,Z7270,(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5237 u84 84) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2667,(R Z5774 u100 100),Z2667,Z2667⟩,⟨Z3415,(R Z6686 u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,(R Z6874 u108 108),(R u1 Z38 1)⟩,⟨Z1057,Z4767,Z7665,Z1057⟩,⟨Z2128,(R Z5374 u100 100),Z2128,Z2128⟩,⟨(R u88 Z2903 88),(R Z6056 u70 70),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z340 79),Z3886,(R Z7007 u70 70),(R u79 Z340 79)⟩,⟨Z1259,(R Z5067 u84 84),Z1259,Z1259⟩,⟨Z2342,(R Z5520 u90 90),Z2342,Z2342⟩,⟨Z3097,Z6219,Z3097,Z3097⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4254,Z7160,(R (R u76 Z613 76) u108 108)⟩,⟨(R u30 Z1452 30),Z5166,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u113 Z2530 113),(R Z5664 u100 100),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3257 127),Z6570,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4498,Z7305,(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1813 u100 100),(R (R Z5269 u84 84) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2707 49),Z5823,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3495,(R Z6714 u70 70),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3758,(R (R Z6896 u70 70) u108 108),(R u1 Z103 1)⟩,⟨(R u30 Z1084 30),(R Z4799 u90 90),(R Z7788 u108 108),(R u30 Z1084 30)⟩,⟨(R u34 Z2151 34),Z5405,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2961,(R Z6091 u70 70),Z2961,Z2961⟩⟩,⟨⟨Z406,Z4020,(R (R Z7030 u70 70) u108 108),Z406⟩,⟨Z1296,(R Z5088 u90 90),Z1296,Z1296⟩,⟨Z2360,(R (R Z5545 u90 90) u100 100),Z2360,Z2360⟩,⟨(R u63 Z3140 63),(R Z6274 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4300,Z7184,(R u79 Z659 79)⟩,⟨(R u30 Z1505 30),Z5191,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u49 Z2546 49),(R Z5711 u100 100),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3274 63),Z6607,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z878,Z4550,(R Z7383 u108 108),Z878⟩,⟨(R u38 Z1874 38),(R Z5302 u84 84),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2768,Z5862,Z2768,Z2768⟩,⟨Z3540,Z6739,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3800,(R Z6919 u70 70),(R Z163 u12 12)⟩,⟨(R Z1154 u24 24),Z4836,(R Z7833 u108 108),(R Z1154 u24 24)⟩,⟨(R Z2240 u108 108),(R Z5430 u90 90),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6147,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z459,(R Z4134 u90 90),Z7051,Z459⟩,⟨Z1363,(R Z5112 u90 90),Z1363,Z1363⟩,⟨(R Z2397 u106 106),(R Z5577 u90 90),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u30 Z3197 30),Z6344,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u15 Z727 15),Z4366,Z7223,(R u15 Z727 15)⟩,⟨(R u30 Z1522 30),(R (R Z5208 u84 84) u90 90),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u49 Z2610 49),Z5748,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3325,(R Z6656 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z941,(R Z4650 u106 106),Z7430,Z941⟩,⟨(R u38 (R u34 Z1941 34) 38),(R (R Z5330 u90 90) u100 100),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R Z2805 u102 102),Z5995,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3617,Z6766,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3679,Z6848,(R u65 Z24 65)⟩,⟨(R Z995 u24 24),Z4726,(R Z7625 u108 108),(R Z995 u24 24)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z5360,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6035 u70 70),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u38 Z262 38),Z3862,(R Z6973 u70 70),(R u38 Z262 38)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z4893,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2318,Z5498,Z2318,Z2318⟩,⟨Z3071,Z6198,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z551 79),(R Z4206 u84 84),(R Z7113 u108 108),(R u79 Z551 79)⟩,⟨Z1401,Z5145,Z1401,Z1401⟩,⟨(R Z2503 u108 108),Z5641,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3241 63),Z6460,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4448,Z7282,(R u79 Z757 79)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5247 u84 84),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2671,(R Z5779 u100 100),Z2671,Z2671⟩,⟨Z3451,Z6694,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3719,Z6878,(R u34 (R u1 Z42 1) 34)⟩,⟨Z1064,(R Z4771 u84 84),(R Z7678 u108 108),Z1064⟩,⟨(R Z2134 u106 106),(R Z5379 u100 100),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2920 49),(R Z6070 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z3982 u84 84),(R Z7012 u70 70),(R u79 Z346 79)⟩,⟨(R Z1282 u90 90),(R Z5072 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2347,(R Z5526 u90 90),Z2347,Z2347⟩,⟨Z3108,Z6230,Z3108,Z3108⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4266,(R Z7164 u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1491,(R Z5174 u106 106),Z1491,Z1491⟩,⟨(R u113 Z2534 113),(R Z5670 u100 100),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3261 127),(R Z6582 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4510,Z7330,(R u79 Z794 79)⟩,⟨(R u34 Z1820 34),(R (R Z5273 u84 84) u100 100),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2732 113),(R Z5839 u106 106),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3501,(R Z6719 u70 70),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R Z6901 u70 70),(R u65 Z117 65)⟩,⟨(R u30 Z1094 30),Z4811,Z7795,(R u30 Z1094 30)⟩,⟨(R u34 Z2156 34),Z5409,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2978,(R Z6096 u70 70),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z424 1),Z4036,(R Z7034 u70 70),(R u1 Z424 1)⟩,⟨(R u30 Z1300 30),Z5096,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2364,(R (R Z5549 u90 90) u100 100),Z2364,Z2364⟩,⟨(R u127 Z3154 127),Z6286,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u30 Z688 30),Z4308,Z7190,(R u30 Z688 30)⟩,⟨(R u30 Z1509 30),(R Z5195 u84 84),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u49 Z2550 49),(R Z5715 u100 100),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3294 127),Z6614,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z887,(R Z4568 u100 100),(R Z7388 u108 108),Z887⟩,⟨Z1911,(R Z5309 u84 84),Z1911,Z1911⟩,⟨Z2781,Z5886,Z2781,Z2781⟩,⟨Z3559,Z6747,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3827,(R (R Z6927 u70 70) u108 108),(R u76 Z172 76)⟩,⟨(R u88 Z1161 88),(R Z4852 u106 106),Z7839,(R u88 Z1161 88)⟩,⟨Z2245,(R Z5447 u106 106),Z2245,Z2245⟩,⟨Z3018,Z6155,Z3018,Z3018⟩⟩,⟨⟨(R Z482 u12 12),Z4144,(R Z7063 u108 108),(R Z482 u12 12)⟩,⟨Z1370,(R Z5117 u100 100),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5587,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3211,Z6404,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4384 u90 90) u100 100),(R Z7233 u108 108),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5218 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),Z5752,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3351,Z6667,Z3351,Z3351⟩⟩,⟨⟨(R Z964 u84 84),(R Z4660 u106 106),(R Z7479 u108 108),(R Z964 u84 84)⟩,⟨Z1977,(R Z5335 u90 90),Z1977,Z1977⟩,⟨(R u63 Z2826 63),Z6006,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3632,Z6776,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,Z6791,(R u1 Z4 1)⟩,⟨Z972,Z4676,(R Z7573 u108 108),Z972⟩,⟨(R u104 Z2007 104),Z5341,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2846 127),Z6019,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3832,(R Z6937 u70 70),(R u1 Z200 1)⟩,⟨Z1181,(R (R Z4861 u100 100) u106 106),(R Z7845 u108 108),Z1181⟩,⟨Z2254,(R (R Z5466 u100 100) u106 106),Z2254,Z2254⟩,⟨(R u63 Z3037 63),Z6168,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4162 u106 106),Z7081,(R u76 Z496 76)⟩,⟨Z1387,(R Z5131 u106 106),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5606,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3224,Z6428,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z744 79),(R Z4404 u90 90),Z7257,(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5227 u84 84) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),(R Z5767 u100 100),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3392,(R Z6674 u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3686,Z6857,(R u65 Z29 65)⟩,⟨Z1038,Z4757,Z7632,Z1038⟩,⟨Z2084,(R Z5366 u106 106),Z2084,Z2084⟩,⟨(R u88 Z2892 88),(R Z6043 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z308 15),Z3873,(R Z6979 u70 70),(R u15 Z308 15)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R Z5058 u84 84),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2329,(R Z5509 u90 90),Z2329,Z2329⟩,⟨Z3088,Z6210,Z3088,Z3088⟩⟩,⟨⟨(R u76 Z594 76),(R Z4232 u84 84),(R Z7140 u108 108),(R u76 Z594 76)⟩,⟨Z1412,(R Z5151 u100 100),Z1412,Z1412⟩,⟨(R u49 Z2518 49),(R Z5656 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3250 127),Z6482,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4466,Z7287,(R u15 Z767 15)⟩,⟨(R Z1788 u33 33),(R Z5260 u84 84),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R Z2695 u84 84),(R Z5784 u100 100),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3463,Z6703,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3732,Z6883,(R u65 Z64 65)⟩,⟨Z1072,(R Z4785 u90 90),Z7683,Z1072⟩,⟨(R u34 Z2141 34),(R Z5397 u106 106),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u113 Z2946 113),(R (R Z6082 u70 70) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z3996 u90 90),(R Z7023 u70 70),(R (R Z377 u24 24) u40 40)⟩,⟨(R u30 Z1289 30),Z5077,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2352,(R (R Z5535 u90 90) u106 106),Z2352,Z2352⟩,⟨Z3119,Z6243,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z645 79),Z4284,Z7170,(R u79 Z645 79)⟩,⟨(R Z1496 u94 94),Z5181,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2539 113),Z5698,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3267 63),Z6591,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4526 u106 106),Z7341,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1828,(R (R Z5293 u84 84) u106 106),Z1828,Z1828⟩,⟨(R u113 Z2744 113),(R Z5847 u106 106),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3515,(R Z6728 u70 70),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3769,(R Z6911 u70 70),(R u65 Z129 65)⟩,⟨Z1109,(R Z4818 u90 90),(R Z7809 u108 108),Z1109⟩,⟨Z2214,Z5416,Z2214,Z2214⟩,⟨Z2989,Z6103,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z441 65),Z4046,Z7041,(R u65 Z441 65)⟩,⟨(R u30 Z1305 30),(R Z5102 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2371,(R (R Z5567 u90 90) u106 106),Z2371,Z2371⟩,⟨(R u127 Z3166 127),Z6298,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z710,Z4320,Z7199,Z710⟩,⟨(R u30 Z1514 30),(R (R Z5201 u84 84) u106 106),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u113 Z2572 113),(R Z5734 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3299 127),Z6622,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4584 u100 100),Z7394,(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1920 u102 102),Z5316,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2794,Z5966,Z2794,Z2794⟩,⟨Z3578,Z6755,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,Z6817,(R u1 Z12 1)⟩,⟨Z979,Z4688,(R Z7600 u108 108),Z979⟩,⟨Z2029,Z5349,Z2029,Z2029⟩,⟨(R u127 Z2852 127),Z6026,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3848,(R Z6943 u70 70),(R u65 Z233 65)⟩,⟨(R u88 Z1216 88),(R Z4867 u100 100),Z7849,(R u88 Z1216 88)⟩,⟨(R Z2264 u12 12),(R Z5472 u100 100),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 Z3051 127),Z6175,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4178,Z7101,(R u15 Z529 15)⟩,⟨Z1392,Z5136,Z1392,Z1392⟩,⟨(R Z2475 u40 40),(R Z5614 u100 100),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R Z3228 u94 94),Z6438,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4412 u90 90),Z7264,(R u79 Z748 79)⟩,⟨(R u88 Z1649 88),(R (R Z5232 u84 84) u90 90),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2664,(R (R Z5771 u100 100) u106 106),Z2664,Z2664⟩,⟨Z3397,(R Z6682 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z35,Z3703,(R Z6869 u108 108),Z35⟩,⟨Z1051,Z4764,Z7658,Z1051⟩,⟨(R Z2107 u33 33),Z5370,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u104 Z2899 104),(R Z6052 u70 70),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z331 79),Z3881,(R (R Z7004 u70 70) u108 108),(R u79 Z331 79)⟩,⟨Z1248,(R Z5062 u84 84),Z1248,Z1248⟩,⟨Z2339,(R Z5515 u90 90),Z2339,Z2339⟩,⟨Z3094,(R Z6215 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z605 76),(R Z4242 u84 84),Z7151,(R u76 Z605 76)⟩,⟨(R u76 Z1439 76),(R Z5155 u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2527 113),Z5660,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3254 127),Z6490,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4486 u106 106),Z7292,(R u79 Z787 79)⟩,⟨Z1809,(R Z5265 u84 84),Z1809,Z1809⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z5788 u100 100),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3489,Z6711,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R Z6889 u70 70),(R u1 Z91 1)⟩,⟨(R u30 Z1081 30),Z4796,Z7687,(R u30 Z1081 30)⟩,⟨(R u34 Z2147 34),(R Z5401 u106 106),(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R u113 Z2955 113),(R Z6087 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4006,(R (R Z7027 u70 70) u108 108),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u30 Z1293 30),Z5084,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u38 Z2356 38),(R Z5541 u90 90),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3123 u108 108),Z6260,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4294,Z7175,(R u79 Z656 79)⟩,⟨(R u30 Z1502 30),Z5188,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u49 Z2543 49),Z5707,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3271 63),Z6598,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4538,Z7367,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1838,(R (R Z5297 u84 84) u106 106),Z1838,Z1838⟩,⟨(R u38 Z2756 38),(R Z5851 u106 106),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3524,Z6732,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z153,Z3793,(R Z6915 u70 70),Z153⟩,⟨(R Z1150 u24 24),(R Z4825 u90 90),Z7813,(R Z1150 u24 24)⟩,⟨(R Z2236 u108 108),(R Z5420 u90 90),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3002,Z6124,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z450 65),Z4126,(R Z7048 u108 108),(R u65 Z450 65)⟩,⟨Z1341,(R (R Z5108 u90 90) u106 106),Z1341,Z1341⟩,⟨Z2390,(R (R Z5571 u90 90) u106 106),Z2390,Z2390⟩,⟨Z3194,(R Z6330 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4344 u106 106),Z7218,(R (R Z721 u70 70) u94 94)⟩,⟨(R u30 Z1518 30),(R Z5205 u84 84),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2594,Z5739,Z2594,Z2594⟩,⟨Z3318,Z6628,Z3318,Z3318⟩⟩,⟨⟨Z934,Z4638,Z7421,Z934⟩,⟨(R u38 (R u34 Z1930 34) 38),(R Z5327 u90 90),(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R Z2802 u102 102),Z5980,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3613,Z6762,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,Z6826,(R u65 Z21 65)⟩,⟨Z986,Z4700,Z7611,Z986⟩,⟨(R u104 Z2076 104),(R Z5356 u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6031 u70 70),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z244 u70 70),Z3859,(R Z6968 u70 70),(R Z244 u70 70)⟩,⟨(R u88 Z1223 88),(R Z4888 u106 106),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2295,(R Z5491 u106 106),Z2295,Z2295⟩,⟨(R u127 Z3062 127),Z6186,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4192 u84 84),Z7106,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1396,Z5142,Z1396,Z1396⟩,⟨(R Z2479 u40 40),(R Z5635 u106 106),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3235 63),Z6446,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4426,Z7271,(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5240 u84 84) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2668,(R Z5775 u100 100),Z2668,Z2668⟩,⟨Z3417,(R Z6687 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3710,(R Z6875 u108 108),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1058,(R Z4768 u84 84),(R Z7673 u108 108),Z1058⟩,⟨(R Z2130 u106 106),(R (R Z5375 u100 100) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6066 u70 70),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3934 u100 100),(R Z7008 u70 70),(R u79 Z341 79)⟩,⟨Z1260,(R Z5069 u84 84),Z1260,Z1260⟩,⟨Z2343,(R Z5521 u90 90),Z2343,Z2343⟩,⟨Z3099,Z6222,Z3099,Z3099⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4258 u90 90),Z7161,(R (R u76 Z614 76) u108 108)⟩,⟨(R u30 Z1455 30),Z5167,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u113 Z2531 113),(R (R Z5665 u100 100) u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3258 127),Z6571,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4500,Z7306,(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1814 u100 100),(R (R (R Z5270 u84 84) u100 100) u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2719 49),Z5827,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3496,(R Z6715 u70 70),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R Z6898 u70 70),(R u1 Z104 1)⟩,⟨(R u30 Z1085 30),(R Z4803 u100 100),(R Z7789 u108 108),(R u30 Z1085 30)⟩,⟨Z2152,Z5406,Z2152,Z2152⟩,⟨Z2965,(R Z6092 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z414 1),(R Z4024 u106 106),(R Z7031 u70 70),(R u1 Z414 1)⟩,⟨Z1297,Z5089,Z1297,Z1297⟩,⟨Z2361,(R (R Z5546 u90 90) u100 100),Z2361,Z2361⟩,⟨(R u127 Z3151 127),(R Z6275 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4302,Z7185,(R u79 Z660 79)⟩,⟨(R u30 Z1506 30),Z5192,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z5712 u100 100),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u127 Z3291 127),Z6608,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z879,(R Z4560 u100 100),Z7384,Z879⟩,⟨(R u38 Z1879 38),(R Z5303 u84 84),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u38 Z2769 38),Z5865,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3542,Z6742,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z164,Z3813,(R Z6920 u70 70),Z164⟩,⟨(R u88 Z1156 88),Z4837,(R Z7834 u108 108),(R u88 Z1156 88)⟩,⟨Z2241,(R Z5436 u106 106),Z2241,Z2241⟩,⟨(R (R Z3015 u90 90) u106 106),Z6148,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z478,(R Z4136 u90 90),Z7052,Z478⟩,⟨Z1364,(R Z5114 u90 90),Z1364,Z1364⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5581 u90 90),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3198,Z6347,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z728 15),(R Z4370 u90 90),Z7224,(R u15 Z728 15)⟩,⟨(R u30 Z1526 30),(R Z5211 u84 84),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u113 Z2621 113),Z5749,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3326,Z6662,Z3326,Z3326⟩⟩,⟨⟨Z960,(R Z4652 u106 106),Z7432,Z960⟩,⟨(R u38 (R u34 Z1942 34) 38),(R Z5332 u90 90),(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨Z2806,Z5996,Z2806,Z2806⟩,⟨Z3618,Z6767,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R Z6851 u108 108),(R u65 Z25 65)⟩,⟨(R Z996 u24 24),Z4728,(R Z7626 u108 108),(R Z996 u24 24)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5361,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2886,(R Z6036 u70 70),Z2886,Z2886⟩⟩,⟨⟨(R u38 Z263 38),Z3863,(R Z6974 u70 70),(R u38 Z263 38)⟩,⟨(R u88 (R Z1230 u84 84) 88),Z4901,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2319,Z5504,Z2319,Z2319⟩,⟨Z3079,Z6200,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z555 79),(R Z4210 u84 84),Z7114,(R u79 Z555 79)⟩,⟨Z1403,Z5146,Z1403,Z1403⟩,⟨(R u49 Z2509 49),Z5648,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3244 63),Z6462,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4450,(R Z7283 u108 108),(R u15 Z760 15)⟩,⟨Z1765,(R (R Z5248 u84 84) u100 100),Z1765,Z1765⟩,⟨Z2673,(R Z5780 u100 100),Z2673,Z2673⟩,⟨Z3452,Z6695,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3725,Z6879,(R u1 Z43 1)⟩,⟨Z1065,(R Z4773 u84 84),(R Z7679 u108 108),Z1065⟩,⟨Z2135,(R Z5380 u100 100),Z2135,Z2135⟩,⟨(R u49 Z2921 49),(R Z6071 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z349,(R Z3984 u84 84),(R Z7013 u70 70),Z349⟩,⟨(R Z1283 u90 90),Z5073,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2348,(R Z5528 u90 90),Z2348,Z2348⟩,⟨Z3110,Z6231,Z3110,Z3110⟩⟩,⟨⟨Z618,Z4270,(R Z7165 u108 108),Z618⟩,⟨Z1492,(R Z5175 u106 106),Z1492,Z1492⟩,⟨(R u113 Z2535 113),(R Z5671 u100 100),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3262 127),(R Z6583 u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z811,(R Z4514 u100 100),Z7331,Z811⟩,⟨(R u34 Z1821 34),(R (R Z5274 u84 84) u100 100),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2733 113),(R Z5840 u106 106),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3505,(R Z6722 u70 70),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R Z6902 u70 70),(R u65 Z118 65)⟩,⟨Z1095,Z4812,Z7796,Z1095⟩,⟨Z2159,Z5412,Z2159,Z2159⟩,⟨Z2981,(R Z6098 u70 70),Z2981,Z2981⟩⟩,⟨⟨(R u1 Z426 1),Z4038,(R Z7035 u70 70),(R u1 Z426 1)⟩,⟨(R u30 Z1301 30),Z5098,(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨(R u38 Z2365 38),(R (R Z5550 u90 90) u100 100),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3162 127),Z6288,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u30 Z690 30),Z4310,Z7193,(R u30 Z690 30)⟩,⟨(R u30 Z1510 30),(R Z5196 u84 84),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z5716 u100 100),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨(R u127 Z3295 127),Z6615,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z888,(R Z4572 u100 100),(R Z7389 u108 108),Z888⟩,⟨Z1912,(R Z5311 u84 84),Z1912,Z1912⟩,⟨Z2783,(R Z5955 u70 70),Z2783,Z2783⟩,⟨Z3560,Z6748,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3828,(R Z6929 u70 70),(R u76 Z178 76)⟩,⟨(R u88 Z1162 88),Z4853,Z7841,(R u88 Z1162 88)⟩,⟨Z2247,Z5450,Z2247,Z2247⟩,⟨(R u63 Z3024 63),Z6158,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4146,Z7065,(R Z483 u12 12)⟩,⟨Z1371,(R Z5120 u106 106),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5597,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3214,Z6414,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z739 15),(R Z4392 u90 90),Z7234,(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5222 u84 84) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z5761 u100 100) u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3352,Z6668,Z3352,Z3352⟩⟩,⟨⟨(R Z965 u84 84),(R Z4662 u106 106),(R Z7480 u108 108),(R Z965 u84 84)⟩,⟨(R Z2001 u40 40),(R Z5336 u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2834 127),Z6008,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3633,Z6777,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,Z6809,(R u1 Z5 1)⟩,⟨Z973,Z4678,Z7575,Z973⟩,⟨(R u104 Z2009 104),(R Z5342 u100 100),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2847 127),Z6022,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3842,(R Z6940 u70 70),(R u1 Z201 1)⟩,⟨(R u88 Z1210 88),(R Z4864 u100 100),(R Z7846 u108 108),(R u88 Z1210 88)⟩,⟨Z2256,(R Z5469 u100 100),Z2256,Z2256⟩,⟨(R u127 Z3045 127),Z6170,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4164 u106 106),Z7095,(R (R Z510 u90 90) u106 106)⟩,⟨Z1388,Z5132,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5607,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3225 u94 94),(R Z6430 u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4406 u90 90),(R Z7260 u108 108),(R u79 Z745 79)⟩,⟨Z1606,(R (R (R Z5228 u84 84) u90 90) u106 106),Z1606,Z1606⟩,⟨Z2645,(R (R Z5768 u100 100) u106 106),Z2645,Z2645⟩,⟨Z3393,(R Z6675 u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3697,(R Z6858 u108 108),(R u65 Z31 65)⟩,⟨Z1044,(R Z4758 u100 100),(R Z7655 u108 108),Z1044⟩,⟨Z2096,Z5367,Z2096,Z2096⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6044 u70 70),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z309 15),Z3874,(R Z6980 u70 70),(R u15 Z309 15)⟩,⟨Z1235,(R (R Z5059 u84 84) u90 90),Z1235,Z1235⟩,⟨Z2330,(R Z5510 u90 90),Z2330,Z2330⟩,⟨Z3091,Z6211,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z599 76),(R Z4234 u84 84),Z7142,(R u76 Z599 76)⟩,⟨(R u76 Z1426 76),(R Z5152 u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z5657,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 Z3251 127),Z6483,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4470,Z7289,(R u15 Z768 15)⟩,⟨(R Z1789 u33 33),(R (R Z5261 u84 84) u106 106),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z5785 u100 100),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3464,Z6704,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,(R Z6884 u70 70),(R u65 Z69 65)⟩,⟨Z1074,Z4788,Z7684,Z1074⟩,⟨(R u34 Z2144 34),(R Z5398 u106 106),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u113 Z2947 113),(R (R Z6083 u70 70) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3998,(R Z7024 u70 70),(R (R Z378 u24 24) u40 40)⟩,⟨Z1290,(R Z5078 u100 100),Z1290,Z1290⟩,⟨(R u38 Z2353 38),(R Z5536 u90 90),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3120 u108 108),Z6244,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4286 u106 106),Z7171,(R u79 Z646 79)⟩,⟨(R Z1497 u94 94),Z5182,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2540 113),Z5701,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3268 63),Z6594,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4528 u106 106),Z7342,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u34 Z1832 34),(R (R Z5294 u84 84) u106 106),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u113 Z2745 113),(R Z5848 u106 106),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3517,(R Z6729 u70 70),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3771,(R (R Z6912 u70 70) u108 108),(R u65 Z130 65)⟩,⟨(R u88 Z1115 88),(R (R Z4819 u90 90) u106 106),(R Z7810 u108 108),(R u88 Z1115 88)⟩,⟨Z2229,Z5417,Z2229,Z2229⟩,⟨Z2990,Z6104,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z446 65),Z4048,Z7044,(R u65 Z446 65)⟩,⟨(R u30 Z1306 30),(R Z5103 u90 90),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2377,(R (R Z5568 u90 90) u106 106),Z2377,Z2377⟩,⟨Z3175,Z6302,Z3175,Z3175⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4322,Z7200,(R (R Z718 u70 70) u94 94)⟩,⟨(R u30 Z1515 30),(R Z5202 u84 84),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u113 Z2574 113),(R Z5735 u106 106),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3300 127),Z6623,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z915 u90 90),(R Z4586 u100 100),Z7395,(R Z915 u90 90)⟩,⟨(R Z1922 u102 102),(R Z5317 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2797,Z5968,Z2797,Z2797⟩,⟨Z3579,(R Z6759 u108 108),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3661,Z6820,(R (R u1 Z18 1) u33 33)⟩,⟨Z980,Z4692,Z7602,Z980⟩,⟨(R u104 Z2064 104),Z5350,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2855,Z6027,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z237 65),Z3849,(R Z6944 u70 70),(R u65 Z237 65)⟩,⟨(R u88 Z1217 88),Z4878,Z7850,(R u88 Z1217 88)⟩,⟨(R Z2265 u12 12),(R Z5481 u106 106),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u127 Z3056 127),Z6176,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4182,(R Z7102 u108 108),(R u15 Z531 15)⟩,⟨Z1393,Z5137,Z1393,Z1393⟩,⟨(R Z2476 u40 40),(R Z5615 u100 100),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R Z3229 u94 94),Z6442,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4418 u90 90),Z7266,(R u79 Z749 79)⟩,⟨(R u88 Z1650 88),(R (R Z5234 u84 84) u90 90),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2665,(R (R Z5772 u100 100) u106 106),Z2665,Z2665⟩,⟨Z3399,(R Z6683 u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3704,Z6870,(R u1 Z36 1)⟩,⟨Z1052,Z4765,(R Z7662 u108 108),Z1052⟩,⟨(R Z2108 u33 33),Z5371,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u88 Z2900 88),(R Z6054 u70 70),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z334 79),Z3882,(R Z7005 u70 70),(R u79 Z334 79)⟩,⟨Z1256,(R (R Z5063 u84 84) u100 100),Z1256,Z1256⟩,⟨Z2340,(R Z5517 u90 90),Z2340,Z2340⟩,⟨Z3095,(R Z6216 u108 108),Z3095,Z3095⟩⟩,⟨⟨(R u76 Z608 76),(R Z4246 u84 84),(R Z7158 u108 108),(R u76 Z608 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5156 u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2528 113),Z5661,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3255 127),Z6491,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4488 u106 106),Z7294,(R u79 Z788 79)⟩,⟨Z1810,(R Z5266 u84 84),Z1810,Z1810⟩,⟨Z2700,(R Z5817 u106 106),Z2700,Z2700⟩,⟨Z3491,Z6712,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3749,(R Z6893 u70 70),(R u1 Z92 1)⟩,⟨Z1082,Z4797,Z7774,Z1082⟩,⟨Z2149,(R Z5402 u106 106),Z2149,Z2149⟩,⟨(R u113 Z2956 113),(R Z6088 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4012 u100 100),(R (R Z7028 u70 70) u108 108),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u30 Z1294 30),Z5086,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u38 Z2357 38),(R (R Z5543 u90 90) u100 100),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3124,Z6270,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z657 79),Z4296,Z7176,(R u79 Z657 79)⟩,⟨(R u30 Z1503 30),Z5189,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z5709 u100 100),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u63 Z3272 63),Z6599,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z864,Z4542,Z7368,Z864⟩,⟨Z1871,(R Z5299 u84 84),Z1871,Z1871⟩,⟨(R u38 Z2765 38),Z5858,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3536,Z6735,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z160,Z3794,(R Z6916 u70 70),Z160⟩,⟨(R Z1151 u24 24),Z4827,Z7815,(R Z1151 u24 24)⟩,⟨(R Z2237 u108 108),(R (R Z5421 u90 90) u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3012 u106 106),Z6135,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z452 65),Z4128,Z7049,(R u65 Z452 65)⟩,⟨Z1343,(R Z5109 u90 90),Z1343,Z1343⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5573 u90 90),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u30 Z3195 30),(R Z6331 u108 108),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4358,Z7221,(R (R Z722 u70 70) u94 94)⟩,⟨(R u30 Z1519 30),(R Z5206 u84 84),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u49 Z2597 49),Z5741,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3320,(R Z6654 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z935,Z4640,Z7422,Z935⟩,⟨(R u38 (R u34 Z1931 34) 38),(R Z5328 u90 90),(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R Z2803 u102 102),Z5982,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3614,Z6763,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,Z6827,(R u65 Z22 65)⟩,⟨Z990,Z4704,(R Z7623 u108 108),Z990⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z5358,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6032 u70 70),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u38 Z260 38),Z3860,(R Z6969 u70 70),(R u38 Z260 38)⟩,⟨(R u88 Z1224 88),Z4889,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2300,(R Z5492 u106 106),Z2300,Z2300⟩,⟨(R u127 Z3063 127),Z6187,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4194 u84 84),Z7110,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1398,Z5143,Z1398,Z1398⟩,⟨(R u104 Z2494 104),(R Z5636 u106 106),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3237 63),Z6448,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4432 u100 100),(R Z7278 u108 108),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5243 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2669,(R Z5777 u100 100),Z2669,Z2669⟩,⟨Z3418,(R Z6688 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R Z6876 u108 108),(R u1 Z40 1)⟩,⟨Z1059,(R Z4769 u84 84),Z7674,Z1059⟩,⟨(R Z2131 u106 106),(R Z5376 u100 100),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6067 u70 70),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z343 79),Z3978,(R Z7010 u70 70),(R u79 Z343 79)⟩,⟨Z1274,(R Z5070 u84 84),Z1274,Z1274⟩,⟨Z2344,(R (R Z5522 u90 90) u100 100),Z2344,Z2344⟩,⟨Z3101,Z6226,Z3101,Z3101⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4260 u90 90),Z7162,(R (R u76 Z615 76) u108 108)⟩,⟨(R u30 Z1456 30),(R Z5172 u106 106),(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨(R u113 Z2532 113),(R Z5668 u100 100),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3259 127),Z6579,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4502,(R Z7327 u108 108),(R u79 Z792 79)⟩,⟨(R Z1815 u100 100),(R (R Z5271 u84 84) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2727 113),Z5836,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3498,(R Z6716 u70 70),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R Z6899 u70 70),(R u65 Z115 65)⟩,⟨Z1086,(R Z4806 u106 106),(R Z7790 u108 108),Z1086⟩,⟨(R u34 Z2153 34),Z5407,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2968,(R Z6094 u70 70),Z2968,Z2968⟩⟩,⟨⟨(R u1 Z415 1),Z4028,(R Z7032 u70 70),(R u1 Z415 1)⟩,⟨Z1298,(R Z5092 u100 100),Z1298,Z1298⟩,⟨(R u38 Z2362 38),(R (R Z5547 u90 90) u100 100),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3152 127),(R Z6276 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z669,Z4304,Z7186,Z669⟩,⟨(R u30 Z1507 30),(R Z5193 u84 84),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u49 Z2548 49),(R Z5713 u100 100),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3292 127),(R Z6610 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z885,(R (R Z4562 u100 100) u106 106),Z7385,Z885⟩,⟨Z1886,(R Z5307 u84 84),Z1886,Z1886⟩,⟨(R u38 Z2773 38),Z5869,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3553,(R Z6743 u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3823,(R Z6923 u70 70),(R Z165 u12 12)⟩,⟨(R u88 Z1158 88),(R Z4842 u106 106),(R Z7835 u108 108),(R u88 Z1158 88)⟩,⟨Z2243,Z5439,Z2243,Z2243⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6150 u108 108),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R Z480 u12 12),Z4138,Z7055,(R Z480 u12 12)⟩,⟨Z1366,Z5115,Z1366,Z1366⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5583 u90 90),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3208,Z6348,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z730 15),(R Z4374 u90 90),Z7225,(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5212 u84 84) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2622 113),Z5750,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3335,Z6663,Z3335,Z3335⟩⟩,⟨⟨Z961,(R Z4656 u106 106),Z7458,Z961⟩,⟨(R u38 (R u34 Z1943 34) 38),(R (R Z5333 u90 90) u106 106),(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R u63 Z2814 63),Z5998,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3619,(R Z6774 u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3682,Z6853,(R u65 Z26 65)⟩,⟨Z1023,Z4732,Z7629,Z1023⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5362,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u104 Z2888 104),(R Z6038 u70 70),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u38 Z267 38),Z3864,(R Z6976 u70 70),(R u38 Z267 38)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z4902,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2326,Z5505,Z2326,Z2326⟩,⟨Z3085,Z6202,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4214 u84 84) u100 100),Z7115,(R u79 Z556 79)⟩,⟨Z1405,Z5147,Z1405,Z1405⟩,⟨(R u49 Z2510 49),Z5650,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3247 63),Z6463,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4454,(R Z7284 u108 108),(R u15 Z761 15)⟩,⟨Z1770,(R (R Z5251 u84 84) u106 106),Z1770,Z1770⟩,⟨Z2678,(R Z5781 u100 100),Z2678,Z2678⟩,⟨Z3454,Z6696,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3726,Z6880,(R u34 (R u1 Z44 1) 34)⟩,⟨Z1069,(R (R Z4774 u84 84) u100 100),(R Z7680 u108 108),Z1069⟩,⟨(R u34 Z2138 34),(R Z5381 u100 100),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u49 Z2932 49),(R Z6078 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,Z3986,(R Z7014 u70 70),Z353⟩,⟨(R Z1285 u90 90),(R Z5074 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2349,(R Z5529 u90 90),Z2349,Z2349⟩,⟨Z3112,Z6232,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z621 15),(R Z4274 u100 100),(R Z7166 u108 108),(R u15 Z621 15)⟩,⟨Z1493,(R Z5176 u106 106),Z1493,Z1493⟩,⟨(R u113 Z2536 113),Z5681,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3263 127),(R Z6584 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4516 u100 100),(R Z7338 u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u34 Z1822 34),(R (R Z5275 u84 84) u100 100),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2738 113),(R Z5841 u106 106),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3508,(R Z6723 u70 70),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R Z6905 u70 70),(R u65 Z126 65)⟩,⟨(R u30 Z1096 30),(R Z4813 u90 90),Z7806,(R u30 Z1096 30)⟩,⟨Z2189,Z5413,Z2189,Z2189⟩,⟨Z2984,(R Z6099 u70 70),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z434 65),Z4040,(R Z7036 u70 70),(R u65 Z434 65)⟩,⟨Z1302,Z5099,Z1302,Z1302⟩,⟨(R u38 Z2366 38),(R (R Z5559 u90 90) u106 106),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3163 127),Z6290,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u30 Z691 30),Z4312,Z7196,(R u30 Z691 30)⟩,⟨(R u30 Z1511 30),(R Z5197 u84 84),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u113 Z2568 113),(R Z5725 u106 106),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3296 127),Z6616,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z889,(R Z4574 u100 100),(R Z7390 u108 108),Z889⟩,⟨Z1913,(R Z5312 u84 84),Z1913,Z1913⟩,⟨Z2788,(R Z5956 u70 70),Z2788,Z2788⟩,⟨Z3572,Z6749,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3829,(R Z6930 u70 70),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 Z1165 88),Z4855,Z7842,(R u88 Z1165 88)⟩,⟨Z2248,Z5453,Z2248,Z2248⟩,⟨(R u63 Z3025 63),Z6163,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z484,(R Z4152 u100 100),Z7067,Z484⟩,⟨Z1375,Z5125,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5598 u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3215,Z6416,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4393 u90 90) u106 106),Z7235,(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5223 u84 84) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2633 113),(R Z5762 u100 100),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3357,Z6670,Z3357,Z3357⟩⟩,⟨⟨(R Z966 u84 84),(R Z4664 u106 106),(R Z7481 u108 108),(R Z966 u84 84)⟩,⟨(R Z2002 u40 40),(R Z5337 u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2837 127),(R Z6012 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3637,Z6778,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3647,(R Z6813 u108 108),(R u1 Z8 1)⟩,⟨Z974,Z4680,Z7576,Z974⟩,⟨(R u104 Z2010 104),(R Z5345 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2849 127),Z6023,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3843,(R (R Z6941 u70 70) u108 108),(R u1 Z213 1)⟩,⟨(R u88 Z1211 88),(R Z4865 u100 100),(R Z7847 u108 108),(R u88 Z1211 88)⟩,⟨Z2259,(R Z5470 u100 100),Z2259,Z2259⟩,⟨(R u127 Z3049 127),Z6172,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z512,Z4168,Z7098,Z512⟩,⟨Z1389,Z5134,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5610 u100 100) u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3226 u94 94),(R Z6432 u108 108),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4408 u90 90),Z7262,(R u79 Z746 79)⟩,⟨(R u30 Z1622 30),(R (R Z5229 u84 84) u90 90),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2647,(R (R Z5769 u100 100) u106 106),Z2647,Z2647⟩,⟨Z3394,(R Z6678 u108 108),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3699,Z6860,(R u65 Z32 65)⟩,⟨Z1046,(R Z4761 u106 106),Z7656,Z1046⟩,⟨(R Z2104 u33 33),Z5368,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u104 Z2897 104),(R Z6050 u70 70),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3875,(R Z6981 u70 70),(R u15 Z320 15)⟩,⟨Z1236,(R Z5060 u84 84),Z1236,Z1236⟩,⟨Z2331,(R (R Z5511 u90 90) u100 100),Z2331,Z2331⟩,⟨Z3092,Z6212,Z3092,Z3092⟩⟩,⟨⟨(R u76 Z602 76),(R Z4238 u84 84),Z7144,(R u76 Z602 76)⟩,⟨Z1427,(R Z5153 u100 100),Z1427,Z1427⟩,⟨(R u113 Z2525 113),Z5658,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3252 127),Z6486,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4476 u100 100),Z7290,(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1791 u33 33),(R Z5262 u84 84),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z5786 u100 100),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3465,Z6706,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3735,(R Z6885 u70 70),(R (R Z87 u70 70) u98 98)⟩,⟨Z1075,(R Z4789 u100 100),Z7685,Z1075⟩,⟨(R u34 Z2145 34),(R Z5399 u106 106),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u113 Z2952 113),(R (R Z6084 u70 70) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4002,(R Z7025 u70 70),(R (R Z379 u24 24) u40 40)⟩,⟨Z1291,(R Z5081 u106 106),Z1291,Z1291⟩,⟨Z2354,(R Z5538 u90 90),Z2354,Z2354⟩,⟨(R Z3121 u108 108),Z6246,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4288 u106 106),Z7172,(R u79 Z647 79)⟩,⟨Z1499,Z5183,Z1499,Z1499⟩,⟨Z2541,Z5704,Z2541,Z2541⟩,⟨(R u63 Z3269 63),Z6595,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4530,Z7362,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u34 Z1833 34),(R (R Z5295 u84 84) u106 106),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2750,(R Z5849 u106 106),Z2750,Z2750⟩,⟨Z3519,(R Z6730 u70 70),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z139,Z3773,(R Z6913 u70 70),Z139⟩,⟨(R (R Z1127 u70 70) u94 94),(R Z4820 u90 90),(R Z7811 u108 108),(R (R Z1127 u70 70) u94 94)⟩,⟨Z2230,(R Z5418 u90 90),Z2230,Z2230⟩,⟨Z2991,Z6106,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z447 65),(R Z4122 u84 84),Z7045,(R u65 Z447 65)⟩,⟨(R u30 Z1307 30),(R Z5104 u90 90),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2378,(R (R Z5569 u90 90) u106 106),Z2378,Z2378⟩,⟨Z3177,Z6314,Z3177,Z3177⟩⟩,⟨⟨(R Z719 u70 70),Z4326,Z7201,(R Z719 u70 70)⟩,⟨(R u30 Z1516 30),(R Z5203 u84 84),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u113 Z2576 113),(R Z5736 u106 106),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3316,Z6624,Z3316,Z3316⟩⟩,⟨⟨Z917,(R Z4588 u100 100),Z7396,Z917⟩,⟨Z1923,(R Z5320 u106 106),Z1923,Z1923⟩,⟨(R Z2800 u102 102),Z5970,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3601,Z6760,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R Z6824 u108 108),(R u65 Z19 65)⟩,⟨Z984,Z4696,Z7604,Z984⟩,⟨(R u104 Z2065 104),Z5352,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2859,Z6028,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z238 65),Z3854,(R Z6945 u70 70),(R u65 Z238 65)⟩,⟨(R u88 Z1218 88),(R Z4885 u106 106),Z7851,(R u88 Z1218 88)⟩,⟨(R Z2266 u12 12),(R Z5488 u106 106),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3057 127),Z6182,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4186,Z7104,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1394,(R Z5138 u100 100),Z1394,Z1394⟩,⟨Z2477,(R Z5616 u100 100),Z2477,Z2477⟩,⟨(R u63 Z3233 63),Z6443,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4420 u90 90),(R Z7267 u108 108),(R u79 Z750 79)⟩,⟨(R Z1655 u94 94),(R Z5236 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2666,(R (R Z5773 u100 100) u106 106),Z2666,Z2666⟩,⟨Z3412,(R Z6684 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3706,Z6873,(R u1 Z37 1)⟩,⟨Z1053,Z4766,Z7663,Z1053⟩,⟨(R Z2109 u33 33),Z5372,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6055 u70 70),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z335 79),Z3885,(R Z7006 u70 70),(R u79 Z335 79)⟩,⟨Z1257,(R (R Z5066 u84 84) u106 106),Z1257,Z1257⟩,⟨Z2341,(R Z5518 u90 90),Z2341,Z2341⟩,⟨Z3096,Z6218,Z3096,Z3096⟩⟩,⟨⟨(R u76 Z612 76),(R Z4250 u84 84),Z7159,(R u76 Z612 76)⟩,⟨Z1447,(R Z5165 u106 106),Z1447,Z1447⟩,⟨(R u113 Z2529 113),Z5662,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3256 127),Z6492,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4492,Z7304,(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1812 u100 100),(R Z5267 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2706 49),(R Z5819 u106 106),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3493,(R Z6713 u70 70),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R Z6895 u70 70),(R u1 Z101 1)⟩,⟨Z1083,Z4798,Z7775,Z1083⟩,⟨(R u34 Z2150 34),Z5404,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u113 Z2958 113),(R Z6090 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4018,(R (R Z7029 u70 70) u108 108),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u30 Z1295 30),Z5087,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R u38 Z2359 38),(R (R (R Z5544 u90 90) u100 100) u106 106),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3127 63),Z6272,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4298,(R Z7183 u108 108),(R u79 Z658 79)⟩,⟨(R u30 Z1504 30),Z5190,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u49 Z2545 49),(R (R Z5710 u100 100) u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3273 63),Z6600,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z875,Z4546,Z7371,Z875⟩,⟨(R u38 Z1873 38),(R Z5301 u84 84),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2767 38),Z5860,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3539,Z6736,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3799,(R Z6917 u70 70),(R Z162 u12 12)⟩,⟨(R Z1153 u24 24),Z4832,Z7817,(R Z1153 u24 24)⟩,⟨(R Z2238 u108 108),(R (R Z5424 u90 90) u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3013 u90 90),Z6139,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z455,Z4130,Z7050,Z455⟩,⟨Z1362,(R Z5111 u90 90),Z1362,Z1362⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5576 u90 90),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u30 Z3196 30),Z6338,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4362,(R Z7222 u108 108),(R (R Z723 u70 70) u94 94)⟩,⟨(R u30 Z1520 30),(R Z5207 u84 84),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u49 Z2598 49),Z5742,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3324,(R Z6655 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z940,(R Z4649 u106 106),(R Z7429 u108 108),Z940⟩,⟨(R u38 Z1934 38),(R Z5329 u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2804 u102 102),Z5994,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3616,Z6764,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3674,Z6828,(R u65 Z23 65)⟩,⟨(R Z992 u24 24),Z4716,(R Z7624 u108 108),(R Z992 u24 24)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z5359,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6034 u70 70),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z261,Z3861,(R Z6970 u70 70),Z261⟩,⟨(R u88 Z1228 88),Z4892,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2316,(R Z5493 u106 106),Z2316,Z2316⟩,⟨Z3068,Z6188,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4198 u84 84) u90 90),Z7112,(R u79 Z550 79)⟩,⟨Z1399,Z5144,Z1399,Z1399⟩,⟨(R u104 Z2495 104),Z5640,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3238 63),Z6458,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4444 u106 106),Z7279,(R u79 Z754 79)⟩,⟨(R u38 (R u34 Z1723 34) 38),(R Z5245 u84 84),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨Z2670,(R Z5778 u100 100),Z2670,Z2670⟩,⟨Z3420,Z6691,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R Z6877 u108 108),(R u1 Z41 1)⟩,⟨Z1063,(R (R Z4770 u84 84) u90 90),Z7677,Z1063⟩,⟨(R Z2133 u106 106),(R Z5378 u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2912,(R Z6068 u70 70),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),Z3980,(R (R Z7011 u70 70) u108 108),(R u79 Z344 79)⟩,⟨Z1280,(R Z5071 u84 84),Z1280,Z1280⟩,⟨Z2345,(R (R Z5525 u90 90) u106 106),Z2345,Z2345⟩,⟨Z3106,Z6228,Z3106,Z3106⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4262,(R Z7163 u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1490,(R Z5173 u106 106),Z1490,Z1490⟩,⟨(R u113 Z2533 113),(R Z5669 u100 100),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3260 127),Z6580,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4506,Z7329,(R u79 Z793 79)⟩,⟨Z1817,(R (R Z5272 u84 84) u100 100),Z1817,Z1817⟩,⟨(R u113 Z2731 113),(R Z5838 u106 106),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3500,(R Z6718 u70 70),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R Z6900 u70 70),(R u65 Z116 65)⟩,⟨(R u30 Z1093 30),Z4810,Z7794,(R u30 Z1093 30)⟩,⟨(R u34 Z2154 34),Z5408,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2977,(R Z6095 u70 70),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z421 1),Z4032,(R Z7033 u70 70),(R u1 Z421 1)⟩,⟨(R u30 Z1299 30),(R Z5095 u106 106),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u38 Z2363 38),(R (R Z5548 u90 90) u100 100),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3153 127),Z6282,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z671,Z4306,Z7187,Z671⟩,⟨(R u30 Z1508 30),(R (R Z5194 u84 84) u90 90),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z5714 u100 100),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u127 Z3293 127),(R Z6611 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z886,(R (R Z4564 u100 100) u106 106),Z7387,Z886⟩,⟨(R Z1897 u33 33),(R Z5308 u84 84),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2775,Z5872,Z2775,Z2775⟩,⟨Z3557,Z6745,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3826,(R Z6924 u70 70),(R Z167 u12 12)⟩,⟨(R u88 Z1159 88),(R Z4849 u100 100),(R Z7836 u108 108),(R u88 Z1159 88)⟩,⟨Z2244,Z5442,Z2244,Z2244⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6151 u108 108),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R Z481 u12 12),Z4142,Z7062,(R Z481 u12 12)⟩,⟨Z1369,Z5116,Z1369,Z1369⟩,⟨Z2401,(R Z5585 u90 90),Z2401,Z2401⟩,⟨Z3209,Z6402,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z732 15),(R Z4378 u90 90),Z7226,(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5215 u84 84) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),Z5751,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3341,Z6666,Z3341,Z3341⟩⟩,⟨⟨Z962,(R Z4658 u106 106),Z7459,Z962⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5334 u90 90),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u63 Z2815 63),Z6000,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3620,Z6775,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3683,Z6854,(R u65 Z27 65)⟩,⟨Z1025,(R Z4751 u84 84),Z7630,Z1025⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z5363 u100 100),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u88 Z2889 88),(R Z6040 u70 70),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z268,Z3866,(R (R Z6977 u70 70) u108 108),Z268⟩,⟨(R u88 Z1232 88),Z4903,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2327,Z5506,Z2327,Z2327⟩,⟨Z3086,Z6203,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4216 u84 84) u100 100),Z7116,(R u79 Z557 79)⟩,⟨Z1407,(R Z5149 u100 100),Z1407,Z1407⟩,⟨(R u49 Z2511 49),Z5652,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3248 127),Z6470,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4456,(R Z7285 u108 108),(R u15 Z762 15)⟩,⟨(R Z1786 u33 33),(R Z5257 u84 84),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2684,(R Z5782 u100 100),Z2684,Z2684⟩,⟨Z3460,Z6699,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3729,Z6881,(R u34 (R u1 Z45 1) 34)⟩,⟨Z1070,(R (R Z4777 u84 84) u106 106),(R Z7681 u108 108),Z1070⟩,⟨Z2139,(R Z5390 u106 106),Z2139,Z2139⟩,⟨(R u113 Z2940 113),(R Z6079 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3988,(R Z7015 u70 70),(R Z374 u24 24)⟩,⟨(R Z1286 u90 90),Z5075,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u38 Z2350 38),(R Z5531 u90 90),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3115,Z6234,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z622 15),(R Z4276 u100 100),Z7167,(R u15 Z622 15)⟩,⟨(R Z1494 u94 94),(R Z5177 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2537 113),(R Z5689 u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3265 63),Z6587,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4522,Z7339,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1826,(R (R Z5276 u84 84) u100 100),Z1826,Z1826⟩,⟨(R u113 Z2739 113),(R Z5843 u106 106),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3510,(R (R Z6726 u70 70) u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R Z6908 u70 70),(R u65 Z127 65)⟩,⟨(R u88 Z1103 88),(R Z4815 u90 90),Z7807,(R u88 Z1103 88)⟩,⟨Z2191,Z5414,Z2191,Z2191⟩,⟨Z2986,(R Z6100 u70 70),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z437 65),Z4042,Z7037,(R u65 Z437 65)⟩,⟨Z1303,Z5100,Z1303,Z1303⟩,⟨Z2367,(R Z5561 u90 90),Z2367,Z2367⟩,⟨(R u127 Z3164 127),Z6291,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z693,(R Z4314 u90 90),(R Z7197 u108 108),Z693⟩,⟨(R u30 Z1512 30),(R (R Z5198 u84 84) u100 100),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u113 Z2569 113),(R Z5732 u106 106),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3297 127),Z6619,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4576 u100 100),(R Z7391 u108 108),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1918 u102 102),(R Z5313 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2790,Z5962,Z2790,Z2790⟩,⟨Z3575,Z6751,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z194,Z3830,(R Z6931 u70 70),Z194⟩,⟨Z1167,Z4857,(R Z7843 u108 108),Z1167⟩,⟨Z2250,(R Z5454 u100 100),Z2250,Z2250⟩,⟨(R u63 Z3031 63),Z6164,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z485 u12 12),Z4158,Z7070,(R Z485 u12 12)⟩,⟨Z1376,Z5127,Z1376,Z1376⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5601 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3217,Z6420,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4396 u90 90) u106 106),Z7236,(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5224 u84 84) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),(R Z5764 u100 100),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3359,Z6671,Z3359,Z3359⟩⟩,⟨⟨(R Z967 u84 84),(R Z4668 u106 106),Z7486,(R Z967 u84 84)⟩,⟨(R u104 Z2004 104),(R Z5339 u90 90),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2840 127),Z6014,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3639,Z6784,Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37187 ok37187)
